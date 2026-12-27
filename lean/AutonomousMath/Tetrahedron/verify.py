"""Rebuild this result from its archived submissions with Lean 4.33.1."""
from pathlib import Path
import argparse
import hashlib
import json
import os
import re
import shutil
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parent
MAIN = "Tetrahedron"
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


def generate(out):
    # Repeated helper declarations stay private to their original module.
    sources = {}
    targets = {}
    for source in sorted((ROOT / "Definitions").glob("*.lean")):
        s = source.read_text(encoding="utf8")
        s = re.sub(r"(?m)^import ", "public import ", s)
        # The new module elaborator needs an explicit return type here.
        s = s.replace("(event : Coins n → Prop) (p : ℚ) := by",
                      "(event : Coins n → Prop) (p : ℚ) : Prop := by")
        last = list(re.finditer(r"(?m)^public import .+$", s))[-1].end()
        sources["Definitions." + source.stem] = (
            "module\n" + s[:last] + "\n@[expose] public section\n" + s[last:])
    for name, record in json.loads((ROOT / "records.json").read_text("utf8")).items():
        raw = (ROOT / "Submitted" / (name + ".lean")).read_bytes()
        if hashlib.sha256(raw).hexdigest() != record["sha256"]:
            raise ValueError("Submission changed: " + name)
        s = raw.decode("utf8")
        if name != MAIN:
            s = re.sub(r"(?m)^import Definitions", "public import Definitions", s)
            target = "ryo4376." + name
            s, count = re.subn(r"(?m)^theorem solution\b", "public theorem " + target, s)
            if count != 1 or target != record["theorem"]:
                raise ValueError(name)
            key = "Theorems.Thm_ryo4376_" + name
        else:
            key, target = "Solutions." + name, "solution"
        targets[key] = target
        sources[key] = "module\n" + s + "\n#print axioms " + target + "\n"
    for key, s in sources.items():
        if re.search(r"\b(?:sorry|admit|native_decide)\b|^\s*axiom\b", s, re.M):
            raise ValueError("Review proof markers in " + key)
        path = out / (key.replace(".", "/") + ".lean")
        path.parent.mkdir(exist_ok=True, parents=True)
        path.write_bytes(s.encode())
    return sources, targets


def verify(out, lean, packages):
    sources, targets = generate(out)
    (out / "lean-toolchain").write_bytes((ROOT / "lean-toolchain").read_bytes())
    manifest = json.loads((ROOT / "lake-manifest.json").read_text("utf8"))
    paths = [out] + [packages / pkg["name"] / ".lake/build/lib/lean"
                     for pkg in manifest["packages"]]
    if not (packages / "mathlib" / ".lake/build/lib/lean/Mathlib").is_dir():
        raise SystemExit("Missing mathlib cache. Run lake exe cache get in " + str(ROOT))
    env = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str, paths)))
    ver = subprocess.check_output([lean, "--version"], cwd=out, env=env, text=True)
    if not re.search(r"version 4\.33\.1\b", ver):
        raise SystemExit(ver)
    print(ver.strip(), flush=True)
    done = set()

    def build(key):
        if key in done:
            return
        for dep in re.findall(r"(?m)^(?:public )?import ((?:Definitions|Theorems)\.\w+)", sources[key]):
            build(dep)
        print(key, flush=True)
        stem = key.replace(".", "/")
        p = subprocess.run([lean, "-j3", "-DautoImplicit=false", "-o", stem + ".olean",
                            stem + ".lean"], cwd=out, env=env, stdout=subprocess.PIPE,
                           stderr=subprocess.STDOUT, encoding="utf8")
        if p.returncode or "sorryAx" in p.stdout or "declaration uses 'sorry'" in p.stdout:
            raise SystemExit(p.stdout)
        if key in targets:
            reports = re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]", p.stdout)
            if len(reports) != 1:
                raise SystemExit("Expected one axiom report for " + key + "\n" + p.stdout)
            name, deps = reports[0]
            if (name != targets[key] and not name.endswith("." + targets[key])) or (
                    {s.strip() for s in deps.split(",")} - ALLOWED):
                raise SystemExit("Unexpected report: " + name + " " + deps)
            print(name, "[" + deps + "]", flush=True)
        done.add(key)

    build("Solutions." + MAIN)
    if done != set(sources):
        raise SystemExit("Unreached modules: " + repr(set(sources) - done))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean", default="lean")
    parser.add_argument("--packages", type=Path, default=ROOT / ".lake/packages")
    parser.add_argument("--generate-only", action="store_true")
    args = parser.parse_args()
    if args.generate_only:
        generate(ROOT / ".lake/replay")
    else:
        binary = shutil.which(args.lean)
        if not binary:
            parser.error("Pass --lean with the path to a Lean 4.33.1 executable")
        with tempfile.TemporaryDirectory() as tmp:
            verify(Path(tmp).resolve(), str(Path(binary).absolute()), args.packages.resolve())
