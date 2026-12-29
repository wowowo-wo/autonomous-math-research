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
LIB = "MeanTree"
MODULES = """
Average Basic Bounds Cap Clip ClipSample Draw Encoding Fit FitDrop FitExpand FitSums Greedy
Hierarchy Linear Main Match Metric MetricCore MetricCuts Over Partition Radius Replace
Sample Selection Sharp SharpCycle SharpFit SharpLevels SharpLinear SharpMetric SharpQuartet
SharpSteps Variation Zero
""".split()
EXPORTS = """
av_eq av_le av_nn av_add av_mul av_const av_flip av_exists push mass_law cond_prob
disintegrate mixture defect_nn fit_sqrt ultrametric rooted four_point fit_cells hyp_bounds
choose_size clip_fit sampled_diag sampled_similar table_similar zero_repeated sampled_hyp
law_prob marginal_one marginal_two marginal_three fit_hierarchy prescribed fit_bound fit
Merge.le_kept Merge.kept_at Merge.kept_away Merge.error_expand Merge.budget Merge.flat
Merge.expanded Merge.expand_fix Merge.expand_copy Merge.expand_pair Merge.agree
Merge.avg_insert Merge.avg_zero Merge.gap_swap Merge.gap_nn Merge.gap_max
Merge.triples_insert Merge.through_insert Merge.row_insert Merge.error_insert
Merge.both_swap Merge.both_nn Merge.triples_nn Greedy.radii_bound node_self node_other
node_below node_eq node_symm node_mem node_insert nodes_size node_bound represented
linear_ultra linear_heights linear_tree Greedy.peak_nn Greedy.peak_le Greedy.charge_nn
Greedy.pair_bound BoundedMetric.complement_similar BoundedMetric.product_similar
BoundedMetric.product_dom tree_attachment make_positive ultrametric_fit restore_root
tree_fit_at tree_fit gap_eq prod_defect triMean.add triMean.cycle cyclic_defect
triangle_average quartet_average loss_mono best_root quad_bound IsUltrametric.four clip_diag
clip_dom clip_similar clip_ultra clip_error fit_heights mem_ancestors mem_stem
Represents.edge_nn Represents.parent Represents.depth Represents.common
Represents.separating TreePseudo.product_ultra TreePseudo.cuts over_pair single_cell
over_cost partition Greedy.row_nn Greedy.row_le Greedy.row_swap Greedy.row_triangle
Greedy.choose_radii draw_flip table_mean mixed_row replace_cost Greedy.mean_radius via_table
mean_cost chosen Examples.uniform_prob Examples.uniform_loss Examples.uniform_hyp
Examples.matching_similar Examples.matching_hyp Examples.matching_zero
Examples.matching_lower Examples.matching_sharp Examples.card_cycles Examples.Adj.symm
Examples.Adj.ne Examples.opp_ne Examples.opp_not_adj Examples.opp_adj Examples.Adj.opp
Examples.cycle_metric Examples.twin_metric Examples.twin_ultra Examples.wedge_sum
Examples.cycle_U Examples.twin_loss Examples.cycle_lower Examples.few_of_cells
Examples.stairs_similar Examples.stairs_ultra Examples.stairs_hyp Examples.stairs_lower
Examples.stairs_lower_symm Examples.triple_metric Examples.triple_gap Examples.triple_lower
Examples.fixed_root_sharp Examples.cycle_A Examples.cycle_sharp Examples.quartet_count
Examples.few_of_hierarchy Examples.stairs_upper Examples.stairs_sharp variation_le zero_fit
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
            pattern = r"'([^']+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)"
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
