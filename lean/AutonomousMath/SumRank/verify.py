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
LIB = "SumRank"
MODULES = """
Addition Alternate Basic Best Bonus Endpoint Extraction Extremal Finite Homogeneous Hull
Levels LevelsBase LevelsMinor LevelsSquare LevelsUnion Line LineDirect LineSplit Main
Maximum Nonattainment Pairs Potentials Product Ramsey Separated Stairs Swap Threshold
Tournament TournamentBits TournamentCorner TournamentCount TournamentOrder TournamentSharp
""".split()
EXPORTS = """
pairs Swaps.increasing combine Swaps.pull Swaps.product assignment_sum rank_sum skip
pair_score alternating best descent inversion monge Bonus.extra Bonus.base Bonus.rad_pos
Bonus.lower Bonus.upper Bonus.metric Bonus.finite_balls Bonus.unbounded Bonus.positions
Bonus.tail_bound Bonus.obstruction extraction Hull.bounded Hull.achieved Hull.estimate
Hull.sup_norm Hull.isometry finite_sum_iff sum_inf line_errors triples quadruples
Hull.almost Hull.lists Hull.same_errors exponential_square Levels.Metric.nn Levels.diag
Levels.symm Levels.within Levels.upper Levels.lower Levels.base_metric Levels.base_bound
Levels.base_rank Gap.restrict Gap.flip Gap.block Gap.distinct_columns Levels.finite_balls
Levels.unbounded Levels.paired Levels.other Levels.square Levels.example_of_orientation
Levels.rad_pos Levels.dist_bound Levels.dist_nn Levels.metric Levels.rank_bound
Levels.dist_rank Line.necessary JL.lists_left JL.lists_right line_unbounded line_iff
lists_iff Lists.assignment JL.pullback JL.swap Line.direct Lists.jl Lists.line Line.split
lists_max max_errors max_errors_left max_errors_right maximum finite_max_iff Bonus.open_ray
Bonus.closed_ray Swaps.bound Swaps.larger Bound.test Bound.swaps zero_test loss_symm
Minor.pull normalize_loss normalize_turn normalize_minor UniformTurns.restrict flat_case
product_bound jl_bound finite_iff exact_iff ramsey ramsey2 ramsey3 ramsey4 stretch separated
stairs interlace principal exchange Gap.swap swaps_subset approximate zero_iff
same_threshold swap_product expensive add_swap additive pull_errors Tournament.values
Tournament.diag Tournament.pair Tournament.full Tournament.small tournament_all tournament
Tournament.avoid_pattern Tournament.enough Tournament.avoid_corner tournament_corner
Tournament.opposite Tournament.ordered Tournament.positions Tournament.count
Tournament.avoid Gap.sink Gap.triangular corner_round corner_floor tournament_sharp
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
