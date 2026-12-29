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
LIB = "CompletionSets"
MODULES = """
Approximate Basic Center CenterExamples CenterPath CenterWidth Correspondence Entry
EntryLower Envelope Geodesic Greatest Implications Infinite InfiniteArcs InfiniteTree Lift
Main Necessity NecessityDecompose NecessityLine NecessityMatching NecessityTest Pattern
PatternCycle PatternDistance PatternLine PatternLineData PatternLineForce PatternLinePlace
PatternSegments PatternSplit PatternTriangle PatternUniform PatternUniformDistance
PatternWalk Projection Reading SharpProjection Shortcut Transfer
""".split()
EXPORTS = """
approximate_weights scaled_test Within.rev Sharp.nonneg Center.Test.left
Center.Test.symmetry Center.Test.right Center.Test.clipped_tri Center.Test.in_box
Center.Test.constrained Center.Test.extremes Center.Test.radius_le Center.Width.test
Center.Width.optimal Center.Test.width Sharp.centers Sharp.minimax Sharp.constrained_minimax
Sharp.path_radius Center.Example.flat Center.Example.sharp Center.Example.wide
Center.sharp_width Center.bounds Center.of_bounds Center.Walk.edge Center.Walk.append
Center.Walk.reverse Center.Walk.nonneg Center.Walk.bound Center.test Center.le_free
Center.le_of_test Center.greatest Center.Test.lower Center.Test.direct Center.Test.above
Center.Test.swap Center.Test.tri Center.Test.center Center.criterion Center.Walk.shorten
Center.ExactWidth.lower Center.Width.finite Sharp.exactWidth Sharp.width_bounds
Pseudo.pullback descend matched_endpoints matched correspondence_iff Pattern.floor_bound
Pattern.floor_le Pattern.floor_nonneg Pattern.edge_floor Pattern.reading_iff
Pattern.lower_satisfies Pattern.prescribe Pattern.sharp_readings Pattern.lowered_le
Pattern.lowered_eq Pattern.lowered_strict Sharp.symm Sharp.diag Sharp.mixed Sharp.mixed_left
Sharp.outer blend_zero blend_one Strict.blend_strict Fits.blend_fits Sharp.blend_sharp
geodesic Pattern.Line.response Pattern.stable_iff weights weights_finite Pattern.budget
Pattern.uniform Pattern.condition_number infinite_error uniform_of_endpoint
Obstruction.small_allowance Obstruction.decreasing Obstruction.arcs Obstruction.zero_box
Obstruction.max_strict Obstruction.branch_nn Obstruction.branch_tri Obstruction.tree_pseudo
Obstruction.star_metric Obstruction.tree_metric Pass.charge Pass.inside Pass.close
Pass.greatest Pass.separated Pass.finite star_of_approx star_of_endpoint
Necessity.allowance_swap Necessity.allowance_move Necessity.allowance_unique
Necessity.allowance_nonneg Necessity.allowance_le Necessity.center Necessity.decompose
Necessity.line_floor Necessity.line_strict Necessity.line_eq Necessity.line_ceiling
Necessity.Order.matching Necessity.Order.values Necessity.Order.witness
Necessity.Order.close Necessity.box_diag Necessity.box_eq Necessity.box_free
Necessity.box_symm Necessity.box_pos Necessity.box_nn Necessity.box_strict
Necessity.fits_box Necessity.box_top Necessity.floor_witness Necessity.box_sharp
Necessity.box_within Necessity.weaken Necessity.Order.obstruction Necessity.triangle
Necessity.balance Pattern.Criterion.trace Pattern.Shorter.close Pattern.cycle
Pattern.Distance.lower Pattern.Distance.upper Pattern.Distance.pseudo
Pattern.Distance.strict Pattern.Distance.satisfies Pattern.Distance.within
Pattern.Distance.transfer Pattern.Distance.greatest Pattern.sufficient_of_safe
Pattern.cycle_safe Pattern.sufficient Pattern.necessary Pattern.Line.close_equal
Pattern.Line.close_symm Pattern.Line.satisfies Pattern.Line.transfer Pattern.Line.long_ge
Pattern.Line.adjacent Pattern.Line.exact_ok Pattern.Line.walk_length Pattern.Line.path_bound
Pattern.Line.extend_inside Pattern.Line.extend_strict Pattern.Line.place
Pattern.Route.sequence Pattern.Shorter.split Pattern.Shorter.primitive
Pattern.signed_triangle Pattern.signed_diag Pattern.Arc.old Pattern.Route.old
Pattern.Arc.fresh Pattern.Route.fresh Pattern.Criterion.paths Pattern.criterion_uniform
Pattern.chordless.card Pattern.path_max_exists Pattern.maxPath_spec
Pattern.criterion_maxPath Pattern.Distance.strict_floor Pattern.sufficient_floor
Pattern.sufficient_uniform Pattern.Arc.ne Pattern.Arc.flip Pattern.Arc.tag Pattern.Arc.last
Pattern.Arc.single Pattern.Route.append Pattern.Route.reverse Pattern.Route.zero
Pattern.Route.rotate room.pass room.of_fit projection room_iff project_le project_stability
Nearest.exists_of_room Nearest.radius_le nearest_stability Pattern.below
Pattern.ceiling_path Pattern.ceiling_symm Pattern.ceiling_fit Example.pair_matching
Example.pair_sharp Example.equilateral_strict Example.realized Example.sharp_two le_via
Charge.floor Charge.direct Charge.step Charge.edge Charge.swap Charge.tail Charge.tri
Charge.pseudo transferred transfer_star endpoint_of_star excess_iff hausdorff_iff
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
