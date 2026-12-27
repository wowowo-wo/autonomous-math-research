"""Recompile in dependency order, check reports and reject proof placeholders."""
import os
import re
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parent
MODULES = ['R009Hex', 'R009Budget9', 'R009Bound', 'R009Play', 'R009Center', 'R009Board', 'Bases', 'R009Ranges', 'R009Local', 'R009Account', 'R009Rank5', 'R009Window9', 'R009Sort5', 'R009Geometry9', 'R009Strip5', 'R009Strata9', 'R009Normalize5', 'R009Loss9', 'R009Mask5', 'R009Middle9', 'R009Half5', 'R009Cross9', 'R009Check5', 'R009Saturate9', 'R009Enum5', 'R009Pass5', 'R009Reach9', 'R009Slots9', 'R009Minimum5', 'R009Halo9', 'R009Lock9', 'R009Charges9', 'R009Rotate9', 'R009Side9', 'R009Groups9', 'R009Rows9', 'R009Minimum9']
MATHLIB = False
NATIVE = True
EXPECTED = ['Hex.Five.mean', 'Hex.Five.minimum', 'Hex.Bands.minimum']
lean = shutil.which(sys.argv[1] if len(sys.argv) > 1 else "lean")
if not lean:
    raise SystemExit("Supply the Lean 4.36.0 executable")
lean = str(Path(lean).resolve())
if set(MODULES) != {p.stem for p in ROOT.glob("*.lean")}:
    raise SystemExit("Review the module inventory")
paths = []
if MATHLIB:
    packages = Path(os.environ.get("RESEARCH_PACKAGES", ROOT / ".lake/packages")).resolve()
    paths = [str(p) for p in packages.glob("*/.lake/build/lib/lean") if p.is_dir()]
    if not paths:
        raise SystemExit("Run lake update and lake exe cache get in this proof directory first")
reports = {}
with tempfile.TemporaryDirectory() as tmp:
    directory = Path(tmp)
    (directory / "lean-toolchain").write_text("leanprover/lean4:v4.36.0\\n")
    env = dict(os.environ, LEAN_PATH=os.pathsep.join([tmp] + paths))
    version = subprocess.check_output([lean, "--version"], cwd=tmp, env=env, text=True)
    if "version 4.36.0," not in version:
        raise SystemExit(version)
    print(version.strip(), flush=True)
    for file in ROOT.glob("*.txt"):
        shutil.copyfile(file, directory / file.name)
    for mod in MODULES:
        src = ROOT / (mod + ".lean")
        if re.search(r"\b(?:sorry|admit|axiom)\b", src.read_text(encoding="utf-8-sig")):
            raise SystemExit("Proof marker in " + mod)
        shutil.copyfile(src, directory / src.name)
        print(mod, flush=True)
        result = subprocess.run([lean, "-j2", "-o", mod + ".olean", src.name],
                                cwd=tmp, env=env, stdout=subprocess.PIPE,
                                stderr=subprocess.STDOUT, encoding="utf8")
        print(result.stdout, end="", flush=True)
        if result.returncode or "sorryAx" in result.stdout or "warning:" in result.stdout:
            raise SystemExit("Review " + mod)
        for thm, raw in re.findall(r"'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)", result.stdout):
            axioms = {a.strip() for a in raw.split(",") if a.strip()}
            for ax in axioms - {"propext", "Quot.sound", "Classical.choice"}:
                if not (NATIVE and "native_decide" in ax):
                    raise SystemExit("Unexpected axiom " + ax)
            reports[thm] = sorted(axioms)
if not reports or set(EXPECTED) - set(reports):
    raise SystemExit("Missing theorem reports")
print(len(MODULES), "modules,", len(reports), "distinct axiom reports PASS")
