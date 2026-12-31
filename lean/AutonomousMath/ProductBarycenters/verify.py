"""Rebuild in a fresh directory and audit the entire local proof dependency graph."""
import json
import os
import re
import shutil
import sys
import subprocess
import tempfile
from concurrent.futures import FIRST_COMPLETED, ThreadPoolExecutor, wait
from graphlib import TopologicalSorter
from pathlib import Path

HERE = Path(__file__).resolve().parent
ALLOWED = {"propext", "Quot.sound", "Classical.choice"}


def main():
    if len(sys.argv) > 2:
        raise SystemExit("Usage: python3 verify.py [lean]")
    path = shutil.which(sys.argv[1] if len(sys.argv) > 1 else "lean")
    if not path:
        raise SystemExit("Install Lean 4.36.0 first.")
    path = str(Path(path).absolute())
    prefix = subprocess.check_output([path, "--print-prefix"], text=True, cwd=HERE).strip()
    lean = Path(prefix) / "bin" / "lean"
    checker = lean.with_name("leanchecker")
    if not checker.is_file():
        raise SystemExit("Use the Lean 4.36.0 bin directory on PATH, including leanchecker.")
    jobs = int(os.environ.get("PROOF_JOBS", os.environ.get("RESEARCH_JOBS", "1")))
    if jobs < 1:
        raise SystemExit("RESEARCH_JOBS must be positive.")
    packages = Path(os.environ.get("RESEARCH_PACKAGES", HERE / ".lake/packages")).resolve()
    manifest = json.loads((HERE / "lake-manifest.json").read_text())
    paths = []
    for entry in manifest["packages"]:
        root = packages / entry["name"]
        if not (root / ".git").exists():
            raise SystemExit(f"Prepare the pinned packages before running verification: {root}")
        rev = subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=root, text=True).strip()
        if rev != entry["rev"]:
            raise SystemExit(f"Unexpected revision for {entry['name']}: {rev}")
        lib = root / ".lake/build/lib/lean"
        if lib.is_dir():
            paths.append(str(lib))
    if not (packages / "mathlib/.lake/build/lib/lean/Mathlib").is_dir():
        raise SystemExit("Build the pinned Mathlib first.")
    if any(p.is_symlink() for p in (HERE / "ProductBarycenters").rglob("*")):
        raise SystemExit("Expected a source tree without symbolic links.")
    inventory = json.loads((HERE / "targets.json").read_text())
    actual = {p.stem for p in (HERE / "ProductBarycenters").glob("*.lean")}
    if set(inventory) != actual or "Main" not in actual:
        raise SystemExit(f"Check inventory: {set(inventory) ^ actual}")
    targets = [name for names in inventory.values() for name in names]
    if not targets or len(set(targets)) != len(targets):
        raise SystemExit("Expected a nonempty set of distinct declarations.")
    with tempfile.TemporaryDirectory() as tmp:
        out = Path(tmp)
        (out / "ProductBarycenters").mkdir()
        shutil.copy(HERE / "lean-toolchain", out)
        env = dict(os.environ, LEAN_PATH=os.pathsep.join([tmp, *paths]), LEAN_NUM_THREADS="2")

        def run(*args):
            res = subprocess.run(args, cwd=out, env=env, stdout=subprocess.PIPE,
                                 stderr=subprocess.STDOUT, text=True)
            if res.returncode or "warning:" in res.stdout or "sorryAx" in res.stdout:
                raise SystemExit(f"Failed ({res.returncode}): {args[-1]}\n{res.stdout}")
            return res.stdout

        version = run(lean, "--version").strip()
        if "version 4.36.0," not in version:
            raise SystemExit(version)
        print(version, flush=True)
        deps = {}

        def include(name):
            if name in deps:
                return
            if not re.fullmatch(r"ProductBarycenters\.\w+", name):
                raise SystemExit(f"Unexpected import {name}")
            f = Path(*name.split(".")).with_suffix(".lean")
            if f.stem not in actual:
                raise SystemExit(f"Unknown local module {name}")
            data = (HERE / f).read_bytes()
            source = data.decode("utf-8")
            if re.search(r"\b(sorry|admit|axiom|unsafe|native_decide|sorryAx)\b", source):
                raise SystemExit(f"Review proof markers in {f}")
            (out / f).parent.mkdir(exist_ok=True)
            (out / f).write_bytes(data)
            deps[name] = re.findall(r"^import (ProductBarycenters\.\w+)$", source, re.M)
            for dep in deps[name]:
                include(dep)

        include("ProductBarycenters.Main")
        missing = {"ProductBarycenters." + m for m in actual} - deps.keys()
        if missing:
            raise SystemExit(f"Unreachable modules: {missing}")
        order = list(TopologicalSorter(deps).static_order())

        def build(name):
            path = Path(*name.split(".")).with_suffix(".lean")
            run(lean, "-j2", "-o", path.with_suffix(".olean"), path)

        graph = TopologicalSorter(deps)
        graph.prepare()
        with ThreadPoolExecutor(max_workers=jobs) as pool:
            active = {}
            finished = set()
            i = 0
            while graph.is_active():
                for name in graph.get_ready():
                    active[pool.submit(build, name)] = name
                done, _ = wait(active, return_when=FIRST_COMPLETED)
                for task in done:
                    task.result()
                    name = active.pop(task)
                    graph.done(name)
                    finished.add(name)
                while i < len(order) and order[i] in finished:
                    print("Compiled " + order[i], flush=True)
                    i += 1
        if i != len(order):
            raise SystemExit("Incomplete build.")
        audit = (HERE / "Audit.lean.in").read_text(encoding="utf-8")
        mods = ", ".join("`" + m for m in order)
        (out / "Audit.lean").write_text("import ProductBarycenters.Main\n" +
            audit.replace("MODULE_NAMES", mods) +
            "".join("#print axioms " + name + "\n" for name in targets), encoding="utf-8")
        log = run(lean, "-j2", "Audit.lean")
        print(log, end="", flush=True)
        checked = re.findall(r"^Checked (ProductBarycenters\.\w+) (\d+)$", log, re.M)
        if [m for m, _ in checked] != order:
            raise SystemExit("Incomplete module audit.")
        pat = r"^'(.+?)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)$"
        reports = re.findall(pat, log, re.M)
        if [d for d, _ in reports] != targets:
            raise SystemExit("Missing or unexpected axiom report.")
        for d, raw in reports:
            extra = {s.strip() for s in raw.split(",") if s.strip()} - ALLOWED
            if extra:
                raise SystemExit(f"{d} uses {extra}")

        def replay(name):
            if f"replaying {name}" not in run(checker, "-v", name).splitlines():
                raise SystemExit(f"Missing replay for {name}")
            return name

        with ThreadPoolExecutor(max_workers=jobs) as pool:
            for name in pool.map(replay, order):
                print(f"Replayed {name}", flush=True)
        print(f"{len(order)} modules, {sum(int(k) for _, k in checked)} theorem constants, "
              f"{len(targets)} named axiom reports PASS")


if __name__ == "__main__":
    main()
