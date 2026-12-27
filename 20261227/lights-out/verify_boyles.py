"""Recheck the two Boyles results in a fresh directory with Lean 4.36.0."""
from pathlib import Path
import hashlib
import os
import re
import shutil
import subprocess
import sys
import tempfile

ORDER = ["Lift","Radii","Descent","Twelve","Reflect","Strip","Quadrant","Reduce71","Patterns","Basis71","Boyles","BoxBits","Kernel71"]
root = Path(__file__).resolve().parent
if (root / "SHA256SUMS").exists():
    for row in (root / "SHA256SUMS").read_text().splitlines():
        digest, name = row.split("  ", 1)
        if hashlib.sha256((root / name).read_bytes()).hexdigest() != digest:
            raise SystemExit("Hash mismatch " + name)
lean = shutil.which(sys.argv[1] if len(sys.argv) > 1 else "lean")
if not lean:
    raise SystemExit("Pass the path to Lean 4.36.0 as the first argument.")
lean = str(Path(lean).absolute())
reports = {}
with tempfile.TemporaryDirectory() as tmp:
    path = Path(tmp).resolve()
    toolchain = "leanprover/lean4:v4.36.0"
    (path / "lean-toolchain").write_text(toolchain + "\n")
    env = dict(os.environ, LEAN_PATH=str(path))
    ver = subprocess.check_output([lean, "--version"], cwd=path, env=env, text=True)
    if not re.search(r"version 4\.36\.0\b",ver):
        raise SystemExit(ver)
    print(ver.strip())
    for name in ORDER:
        source = root / (name+".lean")
        raw = source.read_text(encoding="utf-8-sig")
        if re.search(r"\b(?:axiom|admit|sorry)\b",raw):
            raise SystemExit("Check proof markers in " + name)
        shutil.copyfile(source,path/source.name)
        p = subprocess.run([lean,"-j2","-o",name+".olean",source.name],cwd=path,env=env,
            stdout=subprocess.PIPE,stderr=subprocess.STDOUT,encoding="utf-8")
        print(name,p.stdout,sep="\n",end="",flush=True)
        if p.returncode or "warning:" in p.stdout or "sorryAx" in p.stdout:
            raise SystemExit("Build failed " + name)
        for thm, deps in re.findall(r"'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)",p.stdout):
            reports[thm] = {s.strip() for s in deps.split(",") if s.strip()}
std = {"propext","Classical.choice","Quot.sound"}
compiled = {"unique56._native.native_decide.ax_1_1","nonunique3248._native.native_decide.ax_1_1"}
for thm, deps in reports.items():
    if deps-std-(compiled if thm in {"Boyles.counterexample","Boyles.Lift.conjecture52_false"} else set()):
        raise SystemExit("Review axioms for " + thm)
for thm in ("conjecture51","infinitelyMany","explicitBasis","bitsIff","conjecture52_false"):
    if "Boyles.Lift."+thm not in reports:
        raise SystemExit("Missing theorem " + thm)
print(len(ORDER),"modules,",len(reports),"axiom reports PASS")

