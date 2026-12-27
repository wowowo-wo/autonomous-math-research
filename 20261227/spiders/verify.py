"""Build all bundled Lean sources in an empty directory. Python 3.10+."""
from pathlib import Path
import hashlib
import os
import re
import shutil
import subprocess
import sys
import tempfile

root = Path(__file__).resolve().parent
standalone = (root / "P65/formal").is_dir()
formal = root / "P65/formal" if standalone else root
shared = formal.parents[1] / "P63/formal"
if standalone:
    for line in (root / "SHA256SUMS").read_text(encoding="utf-8").splitlines():
        digest, rel = line.split("  ", 1)
        target = (root / rel).resolve()
        if root not in target.parents or hashlib.sha256(target.read_bytes()).hexdigest() != digest:
            raise SystemExit("Digest mismatch " + rel)

lean = shutil.which(sys.argv[1] if len(sys.argv) > 1 else "lean")
if not lean:
    raise SystemExit("Please pass the path to Lean 4.36.0 as the first argument.")
lean = str(Path(lean).absolute())
ps = (formal / "check.ps1").read_text(encoding="utf-8-sig")
order = re.findall(r"'(\w+)'", " ".join(row for row in ps.splitlines() if "foreach(" in row))
files = [(shared if j < 3 else formal) / (name + ".lean") for j, name in enumerate(order)]
if len(set(order)) != len(order) or set(files[3:]) != set(formal.glob("*.lean")):
    raise SystemExit("Source inventory mismatch")
expected = {"Clock.solution", "Clock.maxPolynomial", "Clock.decPolynomial",
            "Clock.maximumSpec", "Clock.thresholdSpec", "sweepCorrect65"}
seen = set()
with tempfile.TemporaryDirectory() as tmp:
    folder = Path(tmp).resolve()
    env = dict(os.environ, LEAN_PATH=str(folder))
    version = subprocess.check_output([lean, "--version"], cwd=folder, env=env, text=True)
    if not re.search(r"version 4\.36\.0\b", version):
        raise SystemExit("Unexpected version " + version)
    print(version.strip())
    for path in files:
        src = path.read_text(encoding="utf-8-sig")
        if re.search(r"\b(?:sorry|admit|axiom|native_decide)\b", src):
            raise SystemExit("Review forbidden proof marker in " + path.name)
        shutil.copyfile(path, folder / path.name)
        job = subprocess.run([lean, "-j2", "-o", path.stem + ".olean", path.name],
                             cwd=folder, env=env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                             encoding="utf-8")
        print(path.name, job.stdout, sep="\n", end="", flush=True)
        if job.returncode or "sorryAx" in job.stdout or "warning:" in job.stdout:
            raise SystemExit("Build error or warning in " + path.name)
        for name, deps in re.findall(r"'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)", job.stdout):
            if deps and set(deps.split(", ")) - {"propext", "Classical.choice", "Quot.sound"}:
                raise SystemExit("Review dependencies of " + name)
            seen.add(name)
if not {"Cooling65.Packing." + name for name in expected}.issubset(seen):
    raise SystemExit("Missing main axiom report")
print(len(files), "modules,", len(seen), "distinct declarations checked")
