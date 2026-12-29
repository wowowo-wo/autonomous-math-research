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
LIB = "IntervalLink"
MODULES = """
Basic Bounds Budgets Components Cost CutAcross CutBalanced CutBound CutBridge CutContract
CutGrid CutPack CutPrefix CutStep Force Interleaving Level Lower Main Mass MassBase
MassCount MassGrid MassGrowth Move Obstruction Presentation Quotients Repeat Rows RowsLower
RowsUpper Scale Shifts ShiftsScale Tally Ultra UltraExact Words
""".split()
EXPORTS = """
exact_lower ultra_lower above_two Linear.linear_exact Linear.linear_small
Linear.linear_ultra Linear.linear_upper Linear.frame_mono Linear.quotient_budget_iff
Linear.seg_le Linear.points_eq Linear.active Linear.trivial_at_zero Linear.cost_iff
Word.Diff.zero Word.Diff.flip Word.Diff.add Word.Fits.flip Word.Fits.add Word.Fits.eq
Word.hasCost Word.cost_le Word.cost_spec Word.cost_flip Word.dist_metric Cut.across
Cut.divide Cut.pow_depth Cut.balanced Cut.depth_le Cut.window_le large_stretch Cut.bridges
Cut.contract Cut.charge Cut.grid_pos Cut.grid_succ Cut.ceil_pow Cut.sum_budget
Cut.le_capacity Cut.capacity_le Cut.antitone_capacity Cut.pack_bound Cut.nearest
Cut.prefix_step Cut.restrict_color Cut.advance Word.isolated Word.tail_diff Word.tail_rise
Word.cost_step Word.rho_metric Word.rise_edge Word.move_forced Linear.Frame.mem
Linear.lift_correct Linear.lift_sends Linear.lift_rel Linear.lift_retract Word.short_level
Word.short_norm Word.exclude_low Word.one_forward parameters hits_at_two lower_at_two
Mass.grid_bound Mass.ceiling small_stretch Mass.Stable.restrict Mass.mem_near Mass.near_mono
Mass.size_one Mass.size_top Mass.log_size_mono Mass.mass_pos Mass.score_mono
Mass.score_lower Mass.score_upper Mass.span_of_le Mass.mem_layer Mass.layer_bound
Mass.Required.lower Mass.retained_sub Mass.grid_range Mass.grid_serves Mass.span_swap
Mass.span_left Mass.span_right Mass.prior_self Mass.prior_sub Mass.prior_other
Mass.paid_of_cut Serves.hits Wall.forced Forced.wall Linear.generated_mono Linear.substitute
Linear.sandwich_of_presented Linear.presented_of_sandwich Linear.presentation_iff
Linear.Levels.project_eq Linear.Levels.project_zero Linear.Levels.project_surj
Linear.ShiftMap.onClasses_project Linear.Filtration.transition_project
Linear.Filtration.transition_id Linear.Filtration.transition_comp
Linear.QuotientShift.representatives_project Linear.QuotientShift.descend_representatives
Linear.shiftMap_iff_quotient Linear.ShiftMap.composite_iff Linear.interleaved_iff_quotient
Serves.mono Repeat.ix_block Repeat.point_block Repeat.block_lt Repeat.project
Repeat.project_between Repeat.copied_metric Repeat.block_point Repeat.forced_block
Repeat.bound Linear.generator_mem Linear.generated_le Linear.read_row Linear.vanish
Linear.rank_bound Linear.forced_block Linear.budget_hits Serves.interval Linear.mem_row
Linear.graph_rows Linear.graph_budget Word.base_pos Word.price_pos Word.extra_lt
Word.extra_gap Word.short_price Word.short_cap Word.letter_prefix Word.key_step Word.step_lt
Word.early_zero Word.late_zero shifts shifts_size Word.card Word.tally_oriented Word.tally
bit_ultra bit_metric bit_forced bit_count hits_ultra forced_of_interior card_orderedEdges_le
Forced.mem_hits complete span_metric span_forced hits_exact exact_upper Word.ext
Word.code_inj Word.lt_iff Word.letter_le Word.between Word.translate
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
