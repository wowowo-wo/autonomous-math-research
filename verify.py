"""Check archives, independent computations and isolated formal proofs."""
from pathlib import Path
import argparse
import hashlib
import subprocess
import sys

root = Path(__file__).resolve().parent
projects = {
    "001": ("001-lights-out", "LightsOut", ["basis.py", "counter.py"]),
    "002": ("002-spider-cooling", "SpiderCooling",
            ["tests/books.py", "tests/ranks.py", "tests/check.py"]),
    "003": ("003-markov", "MarkovTest", ["check.py"]),
    "004": ("004-planar", "PlanarLocal", ["check.py"]),
    "005": ("005-tetrahedron", "Tetrahedron", ["check.py"]),
    "006": ("006-patrol", "Patrol", ["check.py"]),
    "007": ("007-reversible-patrol", "ReversiblePatrol", ["check.py"]),
    "008": ("008-cooling", "Cooling", ["check.py"]),
    "009": ("009-hexagonal", "Hexagonal", ["check.py"]),
    "010": ("010-rule57", "Rule57", ["check.py"]),
    "011": ("011-grid-triangles", "GridTriangles", ["check.py"]),
    "012": ("012-strands", "Strands", ["check.py"]),
    "013": ("013-minesweeper", "Minesweeper", ["check.py"]),
    "014": ("014-timed-gates", "TimedGates", ["check.py"]),
    "015": ("015-row-column-mines", "RowColumnMines", ["check.py"]),
    "016": ("016-flow-transport", "FlowTransport", ["check.py"]),
    "017": ("017-multicoloring", "Multicoloring", ["check.py"]),
    "018": ("018-rank-four", "RankFour", ["check.py"]),
    "019": ("019-dimension-growth", "DimensionGrowth", ["check.py"]),
    "020": ("020-component-costs", "ComponentCosts", ["check.py"]),
    "021": ("021-helly-gap", "HellyGap", ["check.py"]),
    "022": ("022-triple-reports", "TripleReports", ["check.py"]),
    "023": ("023-component-search", "HubLabels", ["check.py"]),
    "024": ("024-customizable-hubs", "Hierarchy", ["check.py"]),
    "025": ("025-planar-fitting", "PlaneFit", ["check.py"]),
    "026": ("026-merge-ranks", "MergeRanks", ["check.py"]),
    "027": ("027-interval-linkage", "IntervalLink", ["check.py"]),
    "028": ("028-shift-graphs", "ShiftGraphs", ["check.py"]),
    "029": ("029-adaptive-reconstruction", "Recover", ["check.py"]),
    "030": ("030-average-hyperbolicity", "MeanTree", ["check.py"]),
    "031": ("031-steiner-forests", "LevelTrees", ["check.py"]),
    "032": ("032-metric-completions", "CompletionSets", ["check.py"]),
    "033": ("033-tropical-rank", "SumRank", ["check.py"]),
    "034": ("034-equivariant-quasiflats", "Quasiflats", ["check.py"]),
    "035": ("035-clone-weights", "RobustWeights", ["check.py"]),
    "036": ("036-four-balls", "FourBalls", ["check.py"]),
    "037": ("037-grid-hulls", "PlanarHull", ["check.py"]),
    "038": ("038-rooted-ball-counts", "RootedBallCounts", ["check.py"]),
    "039": ("039-vertex-neighborhoods", "DeckOne", ["check.py"]),
    "040": ("040-product-barycenters", "ProductBarycenters", ["check.py"]),
    "041": ("041-isometric-matchings", "OrbitRadius", ["check.py", "spheres.py"]),
    "042": ("042-finite-exactness", "Exactness", ["examples.py"]),
    "043": ("043-linear-rips", "Rips", ["test_pivot.py", "test_filtration.py"]),
    "044": ("044-nonbacktracking-windows", "Entropic", ["test_entropy.py", "test_window.py", "test_tails.py"]),
    "045": ("045-lipschitz-dimension", "Light", ["check_fans.py"]),
    "046": ("046-straight-tracking", "Bic", ["check.py"]),
}
parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("result", nargs="?", choices=projects)
parser.add_argument("--lean", default="lean", help="Lean 4.36.0 for 001–002 and 006–046")
parser.add_argument("--lean433", default="lean", help="Lean 4.33.1 for results 003 to 005")
parser.add_argument("--packages", type=Path, help="external Lake packages directory for Lean 4.33.1")
mode = parser.add_mutually_exclusive_group()
mode.add_argument("--quick", action="store_true", help="check file hashes only")
mode.add_argument("--tests", action="store_true", help="check hashes and Python tests")
args = parser.parse_args()
python = [sys.executable, "-B", "-X", "utf8"]


def command_path(value):
    return str(Path(value).resolve()) if Path(value).is_file() else value


for key in [args.result] if args.result else projects:
    slug, library, tests = projects[key]
    proof = root / "lean/AutonomousMath" / library
    computation = root / "computational" / slug
    manifest = root / "preprints" / slug / "SHA256SUMS"
    rows = manifest.read_text(encoding="utf8").splitlines()
    if not rows:
        raise SystemExit("Empty manifest for " + slug)
    for row in rows:
        digest, name = row.split("  ", 1)
        file = (root / name).resolve()
        if root not in file.parents or hashlib.sha256(file.read_bytes()).hexdigest() != digest:
            raise SystemExit("Hash mismatch for " + name)
    print(slug, len(rows), "files verified", flush=True)
    if args.quick:
        continue
    for script in tests:
        subprocess.run(python + [script], cwd=computation, check=True)
    if not args.tests:
        opts = [command_path(args.lean)]
        if key in {"003", "004", "005"}:
            opts = ["--lean", command_path(args.lean433)]
            if args.packages:
                opts.extend(["--packages", str(args.packages.resolve())])
        subprocess.run(python + ["verify.py", *opts], cwd=proof, check=True)
print("All requested checks passed")
