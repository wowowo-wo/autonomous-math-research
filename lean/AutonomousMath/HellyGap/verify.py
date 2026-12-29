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
LIB = "HellyGap"
MODULES = """
Boxes Coordinates Cycle Exceptional ExceptionalBounds ExceptionalCenter ExceptionalCount
ExceptionalDegree ExceptionalDoubleLog ExceptionalMajority ExceptionalMetric
ExceptionalPacking ExceptionalRadius ExceptionalRatio ExceptionalUnit ExceptionalWeights
ExceptionalZero Graph GraphMetric Infinite Levels Main Many ManyBudget ManyLower ManyMetric
ManyOrder ManyScale ManyUpper OrderLog Planar PlanarEstimates PlanarGrid PlanarLog Power
ScaledSize Size SubDistance SubGap Subdivision WitnessBounds
""".split()
EXPORTS = """
enclosing_family enclosing_ball distance_le distance_self distance_comm distance_triangle
distance_zero step_distance step_comm nil_valid flat_neighbor lateral_step ascend_step
Cycle.dist_sorted Cycle.order Cycle.connected Cycle.bipartite Cycle.degree_two
Cycle.neighbor_bound Cycle.dist_le_half Cycle.antipode Cycle.diam Cycle.radius Cycle.gaps
Cycle.grid_injective Cycle.grid_edge split_distance pairwise_intersection_iff
AllRadii.oneException OneException.equalRadius ExceptionalAt.triple triple_two_errors
least_error reduce_to_equal one_exception one_exception_pairwise hellyGap_le
exceptionalGap_le equalGap_le dist_lt_order hellyGap_spec exceptionalGap_spec equalGap_spec
helly_gap_bounds tripleGap_le AllRadii.triples OneException.triples separate_errors
tripleGap_spec equal_gap_le_iff triple_gap_le_iff four_gaps helly_gap_half_diameter
helly_gap_log helly_gap_size helly_gap_order_pred helly_gap_size_cutoff halfDiameter_spec
eccentricity_spec center_iff_exception center_criterion_bound Majority.small_count
count_bound local_error ball_card_bound helly_gap_degree Majority.anchored_constraints
Majority.finite_constraints double_log_cover double_log_order Majority.combine
Majority.small_two Majority.Small.grow Majority.small_dyadic RealRadii.triple
RealRadii.finite RealRadii.arbitrary packed_cover helly_gap_packed helly_gap_double_log
coveringRadius_spec radius_bounds equal_iff_radius_bound equal_gap_formula
radius_criterion_of_exception radius_criterion_converse comparable_exception
exceptional_ratio triple_ratio ratioError_le radius_ratio dyadic_upper doublings_spec
helly_gap_diameter helly_gap_order EqualRadius.together unit_exception
Majority.weighted_of_small Majority.amplify unit_triple equal_zero helly_gap_zero_iff
equal_radius equalRadius_one equal_radius_pairwise large_exception not_equalRadius_zero
anchored_triple triple_bounds triple_obstruction not_allRadii unbounded_gap grid_injective
grid_edge distance_lower shortest_walk connected graph_dist InfiniteTriangle.connected
InfiniteTriangle.dist InfiniteTriangle.isometric InfiniteTriangle.larger
InfiniteTriangle.equal InfiniteTriangle.obstruction InfiniteTriangle.no_gap_bound
edgeLevel_succ edgeLevel_lower top_lower top_odd marks_mono marks_doubled marks_double_bound
marks_even marks_top marks_lipschitz rise_mono rise_lipschitz rise_step rise_even
rise_double_bound rise_top rise_zero rise_low Many.few_log Many.larger Many.gaps
Many.pow_mono Many.pow_pos Many.φ_mono Many.φ_le Many.φ_add Many.φ_sub Many.A_mono
Many.A_zero Many.A_compare Many.baseline Many.full_budget Many.order_le Many.discounted
Many.hard Many.Near.symm Many.Near.trans Many.walk_of_moves Many.connected Many.dist_le
Many.near_of_dist Many.square_gap Many.lower_order Many.bounded_size_fails Many.square_tests
Many.bounded_size Many.small_exception Many.square_order Many.few Many.all_radii
Many.smaller Many.equal order_comparison order_upper_log order_lower_log Planar.upper
Planar.large Planar.lower Planar.triangle_grid Planar.cycle_grid Planar.triangle_triple
Planar.subdivide_diam Planar.subdivide_triple Planar.subdivide_equal Planar.UnitEdge.symm
Planar.InGrid.mono Planar.InGrid.order Planar.InGrid.bipartite Planar.InGrid.degree
Planar.InGrid.subdivide Planar.logarithm Planar.upper_log Planar.lower_log power_connected
power_dist power_equal power_exception power_three power_all of_power_all power_gap
Subdivision.size Many.size_square Many.large_order order_examples order_upper bipartite
neighbor_bound degree_le_four vertex_bound obstruction_size bounded_degree_gap graph_diam
graph_small_exception graph_equalGap graph_hellyGap_ge graph_hellyGap_gt
Subdivision.distance Subdivision.dense Subdivision.rounding Subdivision.project_pair
Subdivision.recover Subdivision.equal Subdivision.triples Subdivision.full
Subdivision.to_original Subdivision.estimates Subdivision.order Subdivision.segment
Subdivision.first Subdivision.last Subdivision.arc Subdivision.stretch_walk
Subdivision.near_old Subdivision.connected three_of_fin square_lower budget_order
log_log_space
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
