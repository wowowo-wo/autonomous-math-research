"""Run checks for one result or all results, from any working directory."""
from pathlib import Path
import argparse
import shutil
import subprocess
import sys
import hashlib

root = Path(__file__).resolve().parent
projects = {
    "001": ("001-lights-out", "LightsOut", ["basis.py", "counter.py"]),
    "002": ("002-spider-cooling", "SpiderCooling",
            ["tests/books.py", "tests/ranks.py", "tests/check.py"]),
}
parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("result", nargs="?", choices=projects)
parser.add_argument("--lean", default="lean")
mode = parser.add_mutually_exclusive_group()
mode.add_argument("--quick", action="store_true", help="check file hashes only")
mode.add_argument("--tests", action="store_true", help="check hashes and Python tests")
args = parser.parse_args()
lean = shutil.which(args.lean)
if not (args.quick or args.tests):
    if not lean:
        parser.error("Pass --lean /path/to/lean for Lean 4.36.0")
    lean = str(Path(lean).absolute())
for key in [args.result] if args.result else projects:
    slug, library, tests = projects[key]
    proof = root / "lean/AutonomousMath" / library
    computation = root / "computational" / slug
    manifest = root / "preprints" / slug / "SHA256SUMS"
    rows = manifest.read_text(encoding="utf8").splitlines()
    for row in rows:
        digest, name = row.split("  ", 1)
        file = (root / name).resolve()
        if root not in file.parents or hashlib.sha256(file.read_bytes()).hexdigest() != digest:
            raise SystemExit("Hash mismatch for " + name)
    print(slug, len(rows), "files verified", flush=True)
    if args.quick:
        continue
    python = [sys.executable, "-B", "-X", "utf8"]
    for script in tests:
        subprocess.run(python + [script], cwd=computation, check=True)
    if not args.tests:
        subprocess.run(python + ["verify.py", lean], cwd=proof, check=True)
print("All requested checks passed")
