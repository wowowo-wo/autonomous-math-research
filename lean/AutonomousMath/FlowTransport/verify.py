"""Isolated Lean 4.36.0 build for finite transport and flow sparsification."""
import concurrent.futures as futures
import graphlib
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parent
MODULES = """
FlowAssemble FlowBound FlowConnect FlowConstruct FlowCube FlowDual FlowGreedy
FlowKR FlowLift FlowMain FlowOpt FlowPacking FlowPath FlowPositive FlowProduct
FlowRound FlowSelection FlowSize FlowSmooth FlowTag FlowTransport FlowTriangles FlowTrim
FlowBits FlowLP FlowOptimum FlowProjection FlowRational FlowVertex FlowBasic FlowBudget FlowSimple
""".split()
REQUIRED = {
    "FlowLift.flow_sparsification", "FlowLift.rational_sparsification",
    "FlowBits.basic_solution", "FlowVertex.finite_test", "FlowVertex.vertices_rational",
    "FlowLP.greedy_step", "FlowLP.rational_response", "FlowRational.rational_transport",
    "FlowRational.candidates_bits", "FlowRational.candidates_cover",
    "FlowLP.optimizer_bits", "FlowLP.dot_optimizer_bits", "FlowLP.bounded_response", "FlowLift.merge_routes", "FlowLift.simple_sparsification",
    "FlowLift.routes_iff", "FlowLift.coupling_of_estimate",
    "FlowLift.finite_transport_box", "FlowLift.stateBound_power",
    "FlowLift.Graph.exists_connected", "FlowLift.construct",
    "FlowSelection.exists_small_family", "FlowSize.log_bound",
}
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


def build(lean, out, env, name):
    result = subprocess.run(
        [lean, "-j2", "-o", name + ".olean", name + ".lean"],
        cwd=out, env=env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
        encoding="utf-8",
    )
    log = result.stdout
    if result.returncode or "warning:" in log or "sorryAx" in log:
        raise RuntimeError(name + "\n" + log)
    return log


def main():
    lean = shutil.which(sys.argv[1] if len(sys.argv) > 1 else "lean")
    if not lean:
        raise SystemExit("Supply the path to Lean 4.36.0")
    lean = str(Path(lean).resolve())
    if set(MODULES) != {p.stem for p in ROOT.glob("*.lean")}:
        raise SystemExit("Review the module inventory")
    packages = Path(os.environ.get("RESEARCH_PACKAGES", ROOT / ".lake/packages")).resolve()
    paths = [str(p) for p in packages.glob("*/.lake/build/lib/lean") if p.is_dir()]
    if not paths:
        raise SystemExit("Run lake update and lake exe cache get first")
    graph = graphlib.TopologicalSorter()
    logs = {}
    with tempfile.TemporaryDirectory() as temp:
        out = Path(temp)
        shutil.copyfile(ROOT / "lean-toolchain", out / "lean-toolchain")
        env = dict(os.environ, LEAN_PATH=os.pathsep.join([temp] + paths))
        version = subprocess.check_output([lean, "--version"], cwd=temp, env=env, text=True)
        if "version 4.36.0," not in version:
            raise SystemExit(version)
        print(version.strip(), flush=True)
        for name in MODULES:
            src = ROOT / (name + ".lean")
            content = src.read_text(encoding="utf-8-sig")
            if re.search(r"\b(?:sorry|admit|axiom|native_decide|unsafe)\b", content):
                raise SystemExit("Review proof markers in " + name)
            deps = re.findall(r"^import (Flow\w+)", content, flags=re.MULTILINE)
            graph.add(name, *deps)
            shutil.copyfile(src, out / src.name)
        graph.prepare()
        workers = int(os.getenv("FLOW_JOBS", "2"))
        with futures.ThreadPoolExecutor(max_workers=workers) as pool:
            pending = {}
            while graph.is_active():
                for name in graph.get_ready():
                    pending[pool.submit(build, lean, out, env, name)] = name
                done, _ = futures.wait(pending, return_when=futures.FIRST_COMPLETED)
                for job in done:
                    name = pending.pop(job)
                    logs[name] = job.result()
                    graph.done(name)
                    print("Checked " + name, file=sys.stderr, flush=True)

    reports = set()
    pattern = r"'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)"
    for name in MODULES:
        print(name)
        print(logs[name], end="")
        for decl, raw in re.findall(pattern, logs[name]):
            extra = {a.strip() for a in raw.split(",") if a.strip()} - ALLOWED
            if extra:
                raise SystemExit(f"{decl} uses {extra}")
            reports.add(decl)
    if REQUIRED - reports:
        raise SystemExit(f"Missing axiom reports {REQUIRED - reports}")
    print(len(MODULES), "modules,", len(reports), "distinct axiom reports PASS")


if __name__ == "__main__":
    main()
