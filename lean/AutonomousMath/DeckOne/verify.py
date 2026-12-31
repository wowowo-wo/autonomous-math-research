"""Build the paper's library from source and replay each module with Lean 4.36.0."""
from concurrent.futures import FIRST_COMPLETED, ThreadPoolExecutor, wait
from graphlib import TopologicalSorter
from pathlib import Path
import os
import re
import shutil
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parent
LIB = "DeckOne"
MODULES = """
Basic Bias Book Box BoxDense BoxSparse BoxWeight Budget Build BuildCode BuildGraph BuildStar
Charged Chart Count Cover Deviation Disclose Entropy Extract Extremum Far FarCut FarDegree
Leading Loss Main Matrix MatrixDef MatrixMove MatrixTransfer Mode Penalty Sharp Sparse
Stable State Structure Tail Thin Tilt TiltWeight Uniform Upper Weighted
""".split()
EXPORTS = """
bias Book.sym Book.orientations Book.degree_sum Book.balance Book.W_const Book.W_add
Book.W_mul Book.W_d Book.W_d' Book.W_balance Book.dense Book.cover Book.rotate Book.side
Book.T_add Book.triple Book.book rich_triangle Box.square_cancel Box.square Box.dense_middle
Box.dense_small choices_dense Box.padded Box.factorial_cost Box.padded_pow Box.row_pow
Box.padded_scale Box.excess_cost Box.sparse_cost Box.sparse_small choices_sparse Box.sum_wt
Box.wt_step Box.wt_left Box.wt_right Box.wt_max Box.mode Box.middle Box.weighted
Box.choices_mono Safe.restrict Safe.limit Safe.exchange Safe.remove Safe.extend_safe
extend_drop Build.representatives Build.common_deck buildLower Build.cross_extend
Build.recover Build.parent_right Build.port_inj Build.card_code Build.code_inj
Build.card_vert Build.idx_inj Build.degree_aux Build.degree Build.pathInd Build.connected
Build.independent Build.star_adj Build.fits_star Disclosure.saving Disclosure.capped charged
Chart.unpack Chart.compare chartData chartCard choices_le Sparse.restrict Valid.terminal
partition_size add_branch Valid.tally count Valid.cover covering cell_deviation
cover_deviation Disclosure.record Disclosure.residual disclose ideal_eq ideal_bracket
Box.raise_weight Box.extract_small extract witness distinct upper_dense Far.rect_lower
Far.rect_true far_alternative Far.cross_iff Far.mem_cross Far.cross_subset Far.cross_upper
Far.product_bound Far.cut Far.Cut.pairs Far.mem_nbr Far.handshake Far.degree_bound
Far.high_size Far.graph_subset Far.chart_bound target_estimate finite_entropy relative_error
uniform_entropy choose_blocks lower_overhead overhead_le_loss dense_loss sparse_loss
choose_floor Margins.excess_lt Margins.unequal Margins.maximum Margins.decode
Margins.num_margins balanced_lower Margins.mem_rows Margins.rows_card Margins.mem_col
Margins.total Margins.undo Margins.move_rows Margins.move_col_i Margins.move_col_j
Margins.move_col_else Margins.move_margin Margins.move_overlap Margins.mem_marked
Margins.card_marked Margins.swap_slice Margins.switch_inj Margins.switch_maps
Margins.slice_le Margins.partition Margins.transfer Box.first_moment Box.markov mode_entropy
thin_weight pad_weight dim_weight small_sets cell_capacity thin_penalty upper_sparse
family_upper extremal uniform sparse_count mem_internal internal_subset Book.twice_common
Book.internal_sum Book.few_triangles Book.average_bound Book.neighborhood_cut stable_sixth
stable Valid.restrict Valid.negative Valid.high Valid.low Valid.pivot list_cover list_tail
thin_choices agree_cell cell_size thin_size Tilt.tally Tilt.transfer tilted Tilt.gain
Tilt.paid Tilt.lower Tilt.ratio Tilt.upper Tilt.mass Tilt.total loss_power base_positive
squeeze_lower squeeze_upper edge_limit links_size links_bound growth_limit list_count
list_degree list_unrestricted weighted_tail degree_tail
""".split()
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


def module_file(name):
    return Path(*name.split(".")).with_suffix(".lean")


def main():
    binary = shutil.which(sys.argv[1] if len(sys.argv) > 1 else "lean")
    if not binary:
        raise SystemExit("Supply the path to Lean 4.36.0")
    lean = Path(binary).absolute()
    checker = lean.with_name("leanchecker" + lean.suffix)
    packages = Path(os.environ.get("RESEARCH_PACKAGES", ROOT / ".lake/packages")).resolve()
    paths = [str(p) for p in sorted(packages.glob("*/.lake/build/lib/lean")) if p.is_dir()]
    if not (packages / "mathlib/.lake/build/lib/lean/Mathlib").is_dir():
        raise SystemExit("Prepare the pinned Mathlib with lake exe cache get")
    expected = {LIB + "." + name for name in MODULES}
    found = {p.stem for p in ROOT.glob("*.lean")}
    found.update(".".join(p.relative_to(ROOT).with_suffix("").parts)
                 for p in (ROOT / LIB).rglob("*.lean"))
    if expected != found:
        raise SystemExit(f"Review the module inventory: {expected ^ found}")
    declarations = [LIB + "." + name for name in EXPORTS]
    workers = int(os.environ.get("PROOF_JOBS", "2"))
    graph = TopologicalSorter()
    with tempfile.TemporaryDirectory() as temp:
        out = Path(temp)
        (out / LIB).mkdir()
        shutil.copyfile(ROOT / "lean-toolchain", out / "lean-toolchain")
        env = dict(os.environ, LEAN_PATH=os.pathsep.join([temp] + paths), LEAN_NUM_THREADS="2")

        def run(*command):
            result = subprocess.run(command, cwd=out, env=env, stdout=subprocess.PIPE,
                                    stderr=subprocess.STDOUT, encoding="utf-8")
            if result.returncode or "warning:" in result.stdout or "sorryAx" in result.stdout:
                raise RuntimeError(f"{command[-1]} failed ({result.returncode})\n{result.stdout}")
            return result.stdout

        version = run(lean, "--version")
        if "version 4.36.0," not in version:
            raise SystemExit(version)
        print(version.strip(), flush=True)
        for name in sorted(expected):
            path = module_file(name)
            source = (ROOT / path).read_text(encoding="utf-8")
            if re.search(r"\b(sorry|admit|axiom|native_decide|unsafe)\b", source):
                raise SystemExit(f"Review proof markers in {path}")
            deps = re.findall(r"^import (" + LIB + r"\.\w+)", source, re.MULTILINE)
            if set(deps) - expected:
                raise SystemExit(f"Missing dependency in {name}")
            graph.add(name, *deps)
            shutil.copyfile(ROOT / path, out / path)
        graph.prepare()

        def build(name):
            path = module_file(name)
            run(lean, "-j2", "-o", path.with_suffix(".olean"), path)

        def replay(name):
            if f"replaying {name}" not in run(checker, "-v", name).splitlines():
                raise RuntimeError(f"No kernel replay for {name}")
            return name

        with ThreadPoolExecutor(max_workers=workers) as pool:
            pending = {}
            while graph.is_active():
                for name in graph.get_ready():
                    pending[pool.submit(build, name)] = name
                done, _ = wait(pending, return_when=FIRST_COMPLETED)
                for job in done:
                    job.result()
                    name = pending.pop(job)
                    graph.done(name)
                    print("Compiled " + name, file=sys.stderr, flush=True)
            audit = out / "Audit.lean"
            audit.write_text(f"import {LIB}.Main\n" +
                             "".join(f"#print axioms {d}\n" for d in declarations),
                             encoding="utf-8")
            log = run(lean, "-j2", audit.name)
            pattern = r"'(.+?)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)"
            reports = {}
            for decl, raw in re.findall(pattern, log):
                extra = {a.strip() for a in raw.split(",") if a.strip()} - ALLOWED
                if extra:
                    raise SystemExit(f"{decl} uses {extra}")
                reports[decl] = raw
            if set(reports) != set(declarations):
                raise SystemExit(f"Check reports: {set(reports) ^ set(declarations)}")
            print(log, end="", flush=True)
            for name in pool.map(replay, sorted(expected)):
                print("Replayed " + name, flush=True)
        print(len(expected), "modules with kernel replay,", len(reports), "axiom reports PASS")


if __name__ == "__main__":
    main()
