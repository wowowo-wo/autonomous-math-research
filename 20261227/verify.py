"""Check packaged files, run independent tests, and rebuild both proofs."""
from pathlib import Path
import argparse
import hashlib
import shutil
import subprocess
import sys

root = Path(__file__).resolve().parent
parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("--lean", default="lean", help="Lean 4.36.0 executable")
mode = parser.add_mutually_exclusive_group()
mode.add_argument("--quick", action="store_true", help="only check file hashes")
mode.add_argument("--tests", action="store_true", help="hashes and Python tests only")
args = parser.parse_args()
projects = {
    "lights-out": ("verify_boyles.py", ["basis.py", "counter.py"]),
    "spiders": ("verify.py", ["P65/tests/" + s + ".py" for s in ("books", "ranks", "check")]),
}
for folder in projects:
    base = root / folder
    manifest = base / "SHA256SUMS"
    rows = manifest.read_text(encoding="utf8").splitlines()
    for row in rows:
        digest, name = row.split("  ", 1)
        path = (base / name).resolve()
        if base not in path.parents or hashlib.sha256(path.read_bytes()).hexdigest() != digest:
            raise SystemExit("Check failed for " + name)
    print(folder, len(rows), "files verified", flush=True)
if args.quick:
    sys.exit(0)
if not args.tests:
    lean = shutil.which(args.lean)
    if not lean:
        raise SystemExit("Supply --lean with the path to Lean 4.36.0")
    lean = str(Path(lean).absolute())
for folder, (build, tests) in projects.items():
    for script in tests + ([] if args.tests else [build]):
        print(folder, script, flush=True)
        subprocess.run([sys.executable, "-B", "-X", "utf8", script] +
                       ([lean] if script == build else []), cwd=root / folder, check=True)
print("All requested checks passed")
