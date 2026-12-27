"""Recompile in dependency order, check reports and reject proof placeholders."""
import os
import re
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parent
MODULES = ['R013P14', 'R013Packed', 'R013Sevens', 'R013Asymptotic', 'R013Bits', 'R013Neighbors', 'R013Windows', 'R013Board', 'R013Dimensions', 'R013Flow', 'R013Bridge', 'R013Color', 'R013Shape', 'R013Plans', 'R013Strict', 'R013Exception', 'R013Realize', 'R013Tiles', 'R013Main', 'R013Cover', 'R013Construct', 'R013Exact']
MATHLIB = True
NATIVE = True
EXPECTED = ['P14.main', 'Sevens.minimum', 'Sevens.exact_count', 'Sevens.maximum']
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
        warnings = [line for line in result.stdout.splitlines()
                    if re.search(r"\.lean:\d+:\d+: warning:", line)]
        unexpected = [line for line in warnings if not re.match(
            r"^(?:R013Bits\.lean:(?:22|27):\d+: warning: (?:Unused tactic linter:|"
            r"this tactic is never executed|Used `tac1 <;> tac2`)|"
            r"(?:R013Tiles\.lean:88|R013Cover\.lean:11):38: warning: Variable name `hl` is not explicitly referenced)", line)]
        if result.returncode or "sorryAx" in result.stdout or unexpected:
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
