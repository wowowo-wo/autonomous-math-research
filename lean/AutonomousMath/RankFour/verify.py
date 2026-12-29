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
LIB = "RankFour"
MODULES = """
Basic Collections CommonSigns CycleAssembly CycleData CycleExtraction CycleGlue CycleGraph
CycleProfile CycleRank CycleWitness Dyadic DyadicBound DyadicSharp Exact FieldTail
FiniteModel FiniteReduction FixedGraph FourCycle JointSigns MagicBasis MagicClique
MagicExtraction MagicOrthogonal MagicPartition MagicSquare MagicTwo MagicUpper Main
Minrank OrbitClass OrbitLower OrbitSum OrbitSystem OrbitWitness PackedAction
ProjectiveLower ProjectiveUpper Rates RegularProfiles RegularSigns SignedCompile
SignedDyadic SignedExterior SignedGates SignedPerm SignedProducts SignedRank SignedShift
SignedSum SignedSystem SignedWords SimultaneousRank TenData TenGraph TenSimultaneous
TenSystem UnitaryWords VisibleFlips VisibleProfile VisibleWord WireContract WireLift
WireOrder WireProfile WireProjective Wiring
""".split()
EXPORTS = """
blockFit_iff fractional_of_unit_gap FourCycle.product_eq_one FourCycle.fits_of_involution
FourCycle.product_of_rows Magic.Square.antiAD Magic.Square.antiBC Magic.Square.graph
Magic.ArrayFit.square Magic.ArrayFit.graph Magic.extraction Magic.upper
Magic.orthogonal_upper Magic.lower_two CycleGraph.Data.symm CycleGraph.Data.irrefl
CycleGraph.Data.card_vertices CycleGraph.Data.cell_fits CycleGraph.Data.extract
CycleGraph.Data.witness CycleGraph.Data.glue_fit CycleGraph.Data.assemble
CycleGraph.Data.lower_bound CycleGraph.Data.independent_bound
CycleGraph.Data.independence_four CycleGraph.Data.fit_with_spare CycleGraph.Data.at_four
CycleGraph.Data.profile CycleGraph.Data.lower_of_two CycleGraph.Data.not_four_of_two
CycleGraph.Data.projective_lower CycleGraph.Data.projective_extract
CycleGraph.Data.projective_upper Ten.correct Ten.lower Ten.upper Ten.card_vertices
Ten.nonattainment Ten.inverse_linear Ten.all_fields Ten.projective_nonattainment
Signed.shiftWitness_in Signed.shiftWitness Signed.exact_iff Signed.amplify_in
Signed.amplify Signed.finite_products Signed.Gates.extract Signed.Gates.extend
Signed.compile_words Signed.compile_subgroup Signed.compile Signed.rank_profile
Signed.realization Signed.unitary_iff Signed.projective_profile Signed.simultaneous
Signed.projective_four Visible.finite_reduction Visible.finite_model
Visible.specialize_signs Visible.finite_signs Signed.disjoint_pairs Signed.packed_action
Visible.flips Visible.necessary Visible.sufficient Visible.detected Visible.any_detects
Visible.all_of_group Visible.transfer Signed.Solvable.choose Signed.UnitarySolvable.choose
Signed.Solvable.add Signed.UnitarySolvable.add Signed.odd_choose_tail Signed.dyadic_gcd
Signed.dyadic_tail Signed.Solvable.dyadic_tail Signed.UnitarySolvable.dyadic_tail
Signed.uniform_dyadic_tail Signed.odd_choose_bound Signed.uniform_dyadic_bound
Signed.make_pairs Signed.Pairs.sign Signed.Pairs.rep_mem Signed.SomeField.finite
Signed.FiniteSigns.common Signed.Simultaneous.some_iff Signed.Simultaneous.common_iff
Signed.Simultaneous.existence Signed.common_dyadic Signed.mem_joint Signed.joint_congr
Signed.joint_sum Signed.orbit_sum Signed.orbit_witness Signed.orbit_lower
Signed.Orbit.check_words Signed.Orbit.lower Signed.Orbit.generators Signed.Orbit.upper
Signed.Orbit.uniform Signed.Orbit.closed Signed.Orbit.least Signed.necessary
Signed.unitary_necessary Signed.classification Signed.regular_realization
Signed.twice_prime_generators Signed.twice_prime_sharp Signed.regular_sharp
Signed.SomeField.least_order Signed.Simultaneous.finite_field_bound
Signed.Simultaneous.finite_field_tail Wiring.symm Wiring.irrefl Wiring.degree_le
Wiring.regular Wiring.exists_regular Wiring.contract Wiring.block_contract
Wiring.block_lift Wiring.ortho_contract Wiring.ortho_lift Wiring.preserves
Wiring.regular_transfer Wiring.simultaneous_regular Ten.independence Ten.fixed_graph
Signed.Simultaneous.collection Signed.universal_collection
Signed.Simultaneous.collection_tail Signed.Simultaneous.six_twenty Signed.finite_maximum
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
