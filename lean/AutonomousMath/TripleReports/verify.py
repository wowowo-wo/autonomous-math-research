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
LIB = "TripleReports"
MODULES = """
Anchors Basic Calibration Cap Comparison Envelope Examples ExamplesBase ExamplesFull
ExamplesTable Factors FactorsPenalty Five Lip Local LowerLip Main ModLower Modulus Omit
OmitBase OmitPair PairCount Recovery Reports SparseClip Step UpperLip
""".split()
EXPORTS = """
Anchors.slot_count Anchors.compare Anchors.decode Anchors.sparse_recovery Sharp.exact_lower
exact_clip_optimum square_test exact_cost_increases long_anti component_size_le Big.mono
Big.of_reachable le_cap clip_le clip_le_cap_left clip_le_cap_right clip_symm cap_nonneg
clip_nonneg clip_self long_clip_adj big_clip cap_clip clip_idem cap_pos clip_pos clip_left
clip_right clip_triangle shrunk_adj shrunk_cap shrunk_small full_comparison report_step
cap_comparison clip_comparison metric_sup IsMetric.divide metric_exists Sharp.necessary
common_metric Sharp.estimate Sharp.sufficient Sharp.simultaneous_iff Examples.unchanged
Examples.clipped Examples.before Examples.Report.sorted Examples.Report.same
Examples.Report.ab Examples.Report.bc Examples.Report.ca Examples.good Examples.Good.ab
Examples.Good.bc Examples.Certified.symm_pair Examples.Certified.all Examples.Certified.left
Examples.Certified.right Examples.Certified.agree Examples.near_mul Examples.elementary
Examples.full_certified Examples.full Examples.height_bounds Examples.clip_certified
Examples.clip_bounds one_le_fullFactor one_le_clipFactor one_le_optimum one_le_optimum_full
one_le_optimum_clip optimum_mul_self Feasible.optimum_le feasible_optimum_full
fullFactor_mono clipFactor_mono fullFactor_mul clipFactor_mul feasible_clip
not_feasible_optimum_clip penalty_at one_le_penalty penalty_growth feasible_penalty_full
feasible_penalty_clip_five feasible_penalty_clip_three feasible_penalty_clip
feasible_penalty_full_iff feasible_penalty_clip_iff penalty_le_of_le_mul
Feasible.penalty_of_growth Feasible.full_exponent_le Feasible.clip_exponent_le five
connected_five_set long_restrict Big.of_restrict cap_restrict_le clip_restrict_le
clip_restrict_eq clip_local_max ReportsNear.split_at OptimalLip.simultaneous_penalty
Sharp.stable_nonneg Sharp.penalty_necessary Sharp.full_lip_lower Sharp.clip_lip_lower
Sharp.modulus_lower Sharp.full_modulus_lower Sharp.clip_modulus_lower full_growth
clip_growth modulus_one_le Growth.at_le Growth.mono_mod Growth.submul Growth.charge_at
Growth.charge_le Growth.feasible Growth.charge_growth Sharp.best_modulus Omit.common
Omit.product_lower Omit.lower Omit.every_triple Omit.base Omit.star Omit.extremizers
PairCount.invisible PairCount.covers_every_pair PairCount.count PairCount.lower clip_metric
full_sharp clipped_sharp Sharp.at_radius full_optimum clip_optimum simultaneous_full
simultaneous_clip simultaneous_clip_lower no_simultaneous_optimum_clip full_lipschitz
clip_lipschitz table_near table_pos Near.symm Near.trans ReportsNear.symm ReportsNear.trans
intermediate common_report cap_bound clip_bound optimum_eq Anchors.sparse_clip Step.forced
Step.matching of_reachable not_cover_four Step.large Fits.transport Estimate.compare
Sharp.stable_decoder Sharp.optimal_lip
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
