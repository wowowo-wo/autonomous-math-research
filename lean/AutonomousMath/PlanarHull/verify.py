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
LIB = "PlanarHull"
MODULES = """
ApproxSquare BallLimit Basic Box Cells Cone ConeCoordinates ConeError ConeNet ConeSpace
Coordinates Correspondence Entropy Example Family Finite Grid Hull HullCone HullInjective
HullTransfer LocalHull LocalInjective Main Minimal Packing Plane Profiles Realization Rows
Separable Series Signed SquareFit Strip Subdivision Terminals UnitGraph Universal Window
""".split()
EXPORTS = """
approx_square_bound approx_square Compare.feasible Compare.diameter_packing
Compare.Packed.maximal Compare.maximal Ramp.signed Band.separated_L Band.separated_R
Band.separated_LR Band.labels_cover Band.gain real_cells dist_le_twice cells
Coordinates.rotate_dist Coordinates.image_isometry Coordinates.image_onto cone_plane
Coordinates.Located.limit Coordinates.origin Coordinates.located Coordinates.realize
rescaled_distance cone_net cone_plane_net gridMetric ultra_limit Representative.dist_limit
cone_distance supGap.max supGap.le supGap.metric contains_box cubes Compare.full
Compare.upper Compare.lower Compare.inhabited Compare.metric Compare.diameter
Compare.base_cells Compare.ball_entropy example_grid offset fiber lift Metric.nonneg
Band.box contains_finite rise horizontal shortest Walk.upper steps_comm steps_triangle
Walk.man_le dist_comm dist_self dist_triangle dist_ge grid_positive dist_zero_iff potential
vertical Hull.nn Hull.lip hull_bound eval_le hullDist_le hull_anchor vertex_dist hullMetric
Isometric.distance Isometric.anchor Isometric.isometry Compare.Packed.cone
hull_cone_injective hull_cone Hull.directed Hull.coincide Hull.rigid Hull.extend
Hull.intersection Hull.essential Hull.injective Hull.embed Hull.isometryExtension
ConeData.embed Series.universal_injective local_nonempty LocalHull.nn LocalHull.lip
LocalHull.upper local_eval localDist_le local_diameter localMetric local_entropy
local_injective local_anchor local_vertex_dist local_rigid inf_sum minimal tighten
Packing.valid Packing.finish Packing.detect Packing.discrete Packing.distinct Band.packing
Schedule.upper Schedule.at_bin Schedule.arithmetic Schedule.sparse plane Profile.under
Profile.above Profile.slope Profile.bound Profile.sample Band.realize_signed Band.realize
Rows.above Rows.below Rows.mono Rows.exact_rank Rows.advance Rows.vertical_rank Rows.count
Rows.global separable Series.pos Series.large Series.eventually Series.valid Series.maps
Series.normalized Series.upper Series.lower Packing.at_end Packing.signed_valid
Packing.signed_detect Band.signed SquareFit.interval SquareFit.met SquareFit.hyp
SquareFit.estimate SquareFit.convergence Rows.column Subdivision.adj_symm Subdivision.adj_ne
Subdivision.Path.rev Subdivision.Path.zero Subdivision.expand Subdivision.connected
Subdivision.shortest Subdivision.Path.upper Subdivision.metric Subdivision.zero_iff
Subdivision.near Subdivision.old_length Subdivision.iso Subdivision.Path.one
Subdivision.adj_iff Subdivision.within Band.left Band.right Band.cross Band.match_eq
Subdivision.original Subdivision.finite_spaces Subdivision.boxes
Subdivision.separable_spaces Subdivision.unit_graph Series.universal Series.all_separable
window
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
