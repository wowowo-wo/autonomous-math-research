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
lean = shutil.which(sys.argv[1] if len(sys.argv) > 1 else "lean")
if not lean:
    raise SystemExit("Please pass the path to Lean 4.36.0 as the first argument.")
lean = str(Path(lean).absolute())
order = ['Compression', 'Dynamics', 'Counting', 'Arm', 'Spider', 'Capacity', 'Decision', 'Moves', 'Plans', 'Normal', 'Sorting', 'Bridge', 'Columns', 'Frontier', 'Bands', 'Ranks', 'Summary65', 'Reserve', 'Fill', 'Restore', 'Books', 'Queue', 'Tickets', 'Online', 'States', 'Decode', 'Table', 'Factory', 'Reduced', 'Grading', 'CutOrder', 'Holes', 'Runs65', 'Frame65', 'Frames', 'SplitBlocks', 'Cap65', 'Route65', 'Untrace65', 'Sweep65', 'Budget65', 'Trial65', 'Chunks65', 'OneChunk65', 'Locate65', 'Lane65', 'Slot65', 'Window65', 'Assign65', 'GapCover65', 'OrderGap65', 'Tag65', 'Forward65', 'Undo65', 'Region65', 'Local65', 'Merge65', 'Join65', 'Tile65', 'Correct65', 'Cooling65', 'Probes65', 'Scan65', 'ScanAll65', 'Meter65', 'ClockRow65', 'ClockTable65', 'ClockKeys65', 'ClockSweep65', 'ClockMax65', 'Poly65', 'Input65', 'Words65', 'Examples']
files = [root / (name + ".lean") for name in order]
if len(set(order)) != len(order) or set(files) != set(root.glob("*.lean")):
    raise SystemExit("Source inventory mismatch")
expected = {"Clock.solution", "Clock.maxPolynomial", "Clock.decPolynomial",
            "Clock.maximumSpec", "Clock.thresholdSpec", "sweepCorrect65"}
seen = set()
with tempfile.TemporaryDirectory() as tmp:
    folder = Path(tmp).resolve()
    (folder / "lean-toolchain").write_text("leanprover/lean4:v4.36.0\n")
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
