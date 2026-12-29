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
LIB = "ComponentCosts"
MODULES = """
Amplify Arithmetic Attainment BallCost BallLower BallTree BallUpper Basic Broadcast
BudgetEquations Circuit Classification Clones ClosedBalls ClosedLevels Columns CommonRate
Commutator Compile Components Consequences Costs Decision Decoding Diagram Dichotomy EdgeRank
Edges Encode Equations Exact Factor Frame FrameLabels FreeComponents Gap Generators Geometry
Incidence Input Interleaving LocalDichotomy LocalGrades Lower Main MetricBudget Minrank Point
Polynomial Presentation Quotients RankFormula Rates RatesMetric RationalBudget Realization
Rectangles Reindex Resolution Retime Shift Slots Spaces Spans Spectrum StarMetric Subadditive
Tables Timed Transfer Triple Ultra Universal Upper Variation Vertex TestSystems Center Corner
Comparison UniversalComparison TablesUltra TransferUltra Width CornerRep GermMatrix Embedding
""".split()
EXPORTS = """
blockFit_iff blockFit_add noExact shiftWitness amplify transfer spectrum realization nonattainment
linearize broadcast_iff broadcast_realization Budget.entries_comp Budget.factors_iff
Budget.equations_iff budget_normal_form Slots.slots_iff Slots.factors_range Slots.factors_sum
Slots.certificate_iff equation_normal_form Slots.unsigned Slots.encode_iff subspace_normal_form
Slots.affordable_iff_generators Slots.columns Slots.edge_normal_form
Observations.metric_normal_form Observations.timed_iff Observations.labels_basis
Observations.kernel_labels Observations.kernel_zero Observations.lift_correct
Observations.lift_sends Observations.lift_rel Observations.lift_retract
Observations.sandwich_of_presented Observations.presented_of_sandwich
Observations.presentation_iff Observations.ShiftMap.onClasses_project
Observations.QuotientShift.descend_representatives Observations.shiftMap_iff_quotient
Observations.interleaved_iff_quotient Observations.quotient_budget_iff
Observations.component_budget Observations.component_normal_form Gadget.Test Gadget.obs_closed
Gadget.spectrum_three Gadget.starMetric Gadget.gadget_sizes Gadget.test_iff_timed Gadget.lower
Gadget.upper Observations.Input.to_code Observations.Input.budget_add
Observations.Input.mem_feasibleSizes Gadget.three Gadget.exact_cost Gadget.from_code
Observations.code_gap Observations.universal_budget Observations.metric_realization
ExactCost.variation ExactCost.space_rank ExactCost.space_le_iff ExactCost.uniform_cost
ExactCost.scales_closed ExactCost.closed_levels Gadget.retime Gadget.strong Gadget.compare
Gadget.ultraMetric Observations.Input.closedRanges Observations.replace_lengths
Observations.ultra_code Observations.ultra_gap Observations.ultra_budget
Observations.ultra_realization Observations.rigidity Observations.prescribed
Observations.scale_dichotomy Observations.all_metrics Observations.no_obstruction_Icc
Observations.aspect_ratio Observations.aspect_prescribed Observations.two_distances
Observations.separated_scales Observations.Input.budget_iff_test Observations.Input.budget_exists
Observations.Input.budget_mono Observations.Input.cost_le Gadget.Test.add
Observations.Input.cost_add Observations.Input.cost_limit Observations.Input.rate_le
Observations.Input.mem_attaining_iff Observations.budget_equations Observations.commutator_iff
Observations.matrix_budget Observations.gap_eq Observations.matrix_cost
Observations.characteristic_cost Observations.integer_cost Observations.field_independence_iff
Observations.rate_of_gap Observations.attaining_iff_budget Observations.realize_attainment
Observations.profile_iff Observations.freeComponents Observations.freeComponents_single
Observations.pushComponents_single Observations.componentFiltration
Observations.freeComponents_natural Observations.full_lower Observations.ball_tree
Observations.tree_upper Observations.ball_cost Observations.resolved_uniform
Observations.resolved_cost Observations.resolved_cut Observations.resolved_balls
Observations.cut_uniform Observations.balls_cost ExactCost.local_levels
Observations.local_rigidity Observations.bounded_resolved Observations.resolved_localCondition
Observations.local_dichotomy Observations.local_matrix_cost Observations.local_profile_iff
Observations.edge_equations Observations.rational_budget Observations.common_rate_iff
Systems.standard_units Systems.scalar_of_commuting Systems.transfer_matrices
Systems.transfer_iff_scalar Observations.compare_of_transfer Observations.comparison_iff
Observations.equality_iff Observations.universal_comparison Observations.local_field_test
Observations.local_common_rate_iff Systems.hom_of_finite Systems.hom_of_transfer
Systems.transfer_of_hom Systems.transfer_finite_iff Systems.transfer_of_germ
Systems.transfer_ultrapower_iff Observations.ultrapower_criterion Systems.width_dvd
Systems.restrict_corner Systems.extend_corner Observations.embedding_criterion
Observations.finite_embedding_criterion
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
