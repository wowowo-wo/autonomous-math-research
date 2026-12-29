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
LIB = "Multicoloring"
MODULES = """
ArithmeticCircuit ArithmeticColors ArithmeticExtremes ArithmeticGraph ArithmeticLower
ArithmeticPath ArithmeticPowers ArithmeticProfile ArithmeticRanks ArithmeticThreshold
ArithmeticUpper Basic ExamplePeriods KneserData KneserProduct KneserProfile KneserRank
KneserRealize KneserRegular KneserRigidity KneserVertex KneserWeights MagicClique
MagicExtraction MagicPartition MagicSquare Main Minrank Palette PaletteDifference
PaletteWalk ProductMinima Rates Six Stretch StretchRank WireContract WireOrder WireProfile
WireProjective Wiring
""".split()
EXPORTS = """
blockFit_iff fractional_of_unit_gap Kneser.Palette.block Kneser.Palette.ortho
Kneser.palette_walk Kneser.palette_walk_with_union Kneser.palette_block
Kneser.palette_of_mem Kneser.weights_equal Kneser.weights_mem Kneser.block_size
Kneser.extend_avoiding Kneser.subset_extend Kneser.productDesign
Kneser.Design.Resolution.decompose Kneser.Design.Resolution.independent
Kneser.Design.Resolution.atom_rank Kneser.Design.rank_weights Kneser.Stretch.symm
Kneser.Stretch.irrefl Kneser.Stretch.nonisolated Kneser.Stretch.order
Kneser.Stretch.liftPalette Kneser.Stretch.short Kneser.Stretch.extra
Kneser.Stretch.clique_bound Kneser.Stretch.lower Kneser.Stretch.contract
Kneser.block_of_ortho Kneser.profile_of_bounds Kneser.Profile.rate Kneser.Profile.sizes
Kneser.exact_iff Kneser.common_profile Kneser.positive_generators Kneser.realize
Kneser.wire_palette Kneser.regular_profile Kneser.realize_regular Kneser.cancel
Kneser.Profile.nonzero Kneser.classification Arithmetic.Color.card_q
Arithmetic.Color.opposite Arithmetic.Color.triangle Arithmetic.Color.compare
Arithmetic.Color.add Arithmetic.Feasible.round Arithmetic.circuit
Arithmetic.Variable.sizes Arithmetic.Variable.force Arithmetic.Variable.compare
Arithmetic.Variable.sum_le Arithmetic.Variable.le_sum Arithmetic.Data.symm
Arithmetic.Data.irrefl Arithmetic.Data.nonisolated Arithmetic.Data.lower_bound
Arithmetic.Data.lower Arithmetic.Data.order Arithmetic.Data.upper Arithmetic.Data.profile
Arithmetic.realization Arithmetic.chain_order Arithmetic.chain_exact
Arithmetic.exponential Arithmetic.threshold_order Arithmetic.threshold_exact
Arithmetic.threshold_round Arithmetic.tail_atoms Arithmetic.threshold_atom_count
Arithmetic.Path.chain_path Arithmetic.threshold_path Arithmetic.exponential_period
Arithmetic.exponential_atoms Arithmetic.repeats_iff Arithmetic.periods
Arithmetic.transient Kneser.product_lower Kneser.product_minima Kneser.six_not_twenty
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
