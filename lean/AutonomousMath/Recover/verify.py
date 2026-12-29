"""Build the paper's library from source and replay each module with Lean 4.36.0."""
from concurrent.futures import FIRST_COMPLETED, ThreadPoolExecutor, wait
from graphlib import TopologicalSorter
from pathlib import Path
import os
import re
import shutil
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parent
LIB = "Recover"
MODULES = """
Align Basic Budget Cache Cap Construct ConstructCert ConstructMetric ConstructPairs
ConstructTable Force Game Geo GeoFail GeoRow GeoState Hard Hidden Host HostGrid HostRoutes
HostScheme HostTrail HostWire Lottery Lower LowerProbe LowerProbePlan LowerProbeScale
LowerProbeTree Main Model ModelCert ModelGraph Normalize Optimum Outer Pair Predictor
Protocol Restart RowCost RowLoss Rows Scale ScaleCert ScalePad ScaleParam Scan Stage
Strategy Study Tape Token TokenDrop Trial Upper Vertex VertexRead Weight WeightLinear
WeightModels
""".split()
EXPORTS = """
reconcile verify Account.nn Account.from_funds Account.from_token Account.from_vertex resume
Plan.cache Plan.all_pairs Plan.nonneg Plan.restrict Plan.cap Grid.one_test Grid.unit_gap
Grid.small_certificate Grid.tree_bound Grid.cert Grid.metric Grid.diameter Grid.spectrum
Grid.exact_diameter Grid.edge_mem Grid.symmetric Grid.card_probe Grid.card_queries
Grid.card_body Grid.card_label Grid.card_index Grid.test Grid.separated certificate_iff
mem_ask ask_sub known_ask mem_read read_sub known_read Known.mono Full.mono AllMetric.mono
Known.rev Plan.batch unknown_le unknown_lt Geo.first_failure sweep Geo.Failed.absent
Geo.UpFail.swap Geo.LoFail.swap Geo.Failed.swap Geo.Upper.tight Geo.Lower.tight
Geo.UpFail.wrong Geo.LoFail.wrong Geo.Failed.hidden Geo.upper_neighbor Geo.lower_neighbor
Geo.knownSwap Geo.networkSymm Geo.State.respects Geo.State.charge Geo.maximal hard_family
trial_scale Phase.finish hidden_trials Grid.Gadget.pad_edges Grid.Gadget.pad_slots
Grid.Gadget.old_dist Grid.Gadget.pad_valid Grid.Gadget.pad_routes Grid.realized
Grid.padded_realized Grid.Gadget.has_code Grid.Gadget.valid Grid.Gadget.edge_count
Grid.Gadget.slots Grid.Gadget.routes Network.Scheme.lift_legal Network.Scheme.realized
Trail.join Trail.reverse Network.Reaches.flip Network.Reaches.trans Realized.of_aux
Network.Wire.positive Network.Path.lift Network.Route.self Network.Route.direct
Network.Route.flip Network.Route.via Network.Route.star Network.Route.bridge
Network.Path.reaches Plan.lottery Plan.thin Plan.triple reward_nn reward_sum lower_bound
probe_lower ProbeMixture.mean_mix ProbeMixture.marginal ProbeMixture.mean_branch
Plan.to_probe_mixture Plan.probe_lower probe_lower_scaled ProbeTree.lower_scaled
ProbeTree.card_trace_le ProbeTree.first_difference ProbeTree.consistent ProbeTree.lower
Routing.total Routing.equal_of_load Routing.fits_pick model_cover card_models_exact
card_models Trail.bound Metric.realized Trail.card_connected Realized.card_le Cert.realized
Trail.map Realized.of_graph Metric.div Cert.div Realized.div edges_le size_le realizes
optimal edges_size size_square both_ways Restart.outer Restart.adaptive pair_avg
Phase.pair_case err_nonneg err_le Protocol.Transcript.step Protocol.query_step inspect
Restart.inner total_more premium_pos premium_avg commit_row repr_ask exp_loss row_sum
stop_loss learn_row learn_set Grid.normalized_diameter Grid.normalized_spectrum
Grid.Dimensions.compare Grid.Dimensions.tree_cost Grid.padded_bound Grid.padded_diameter
Grid.padded_spectrum Grid.padded_gap Grid.padded_test Grid.extended_card
Grid.extended_symmetric Grid.extended_cert Grid.Dimensions.padded_size
Grid.Dimensions.cert_bound Grid.padded_card Grid.padded_metric Grid.symbols Grid.dimensions
scan_size hit_scan Phase.save Phase.miss Phase.error Phase.charge Restart.large
Restart.small Restart.stage_step Restart.start_mono Restart.cost_large Restart.cost_step
Plan.to_protocol certified study ProbeMixture.payoff_mix ProbeMixture.payoff_branch
Protocol.tapes Protocol.lower incoming_nonneg sum_incoming ordinary_le vertex_nonneg
vertex_le vertex_mono vertex_drop ordinary_nonneg ordinary_mono ordinary_drop trial
reconstruction Phase.vertex_case Phase.vertex_read Mass.clipped Mass.unbounded linear_mass
model_mass
""".split()
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


def module_file(name):
    return Path(*name.split(".")).with_suffix(".lean")


def main():
    binary = shutil.which(sys.argv[1] if len(sys.argv) > 1 else "lean")
    if not binary:
        raise SystemExit("Supply the path to Lean 4.36.0")
    lean = Path(binary).absolute()
    checker = lean.with_name("leanchecker" + lean.suffix)
    packages = Path(os.environ.get("RESEARCH_PACKAGES", ROOT / ".lake/packages")).resolve()
    paths = [str(p) for p in sorted(packages.glob("*/.lake/build/lib/lean")) if p.is_dir()]
    if not (packages / "mathlib/.lake/build/lib/lean/Mathlib").is_dir():
        raise SystemExit("Prepare the pinned Mathlib with lake exe cache get")
    expected = {LIB + "." + name for name in MODULES}
    found = {p.stem for p in ROOT.glob("*.lean")}
    found.update(".".join(p.relative_to(ROOT).with_suffix("").parts)
                 for p in (ROOT / LIB).rglob("*.lean"))
    if expected != found:
        raise SystemExit(f"Review the module inventory: {expected ^ found}")
    declarations = [LIB + "." + name for name in EXPORTS]
    workers = int(os.environ.get("PROOF_JOBS", "2"))
    graph = TopologicalSorter()
    with tempfile.TemporaryDirectory() as temp:
        out = Path(temp)
        (out / LIB).mkdir()
        shutil.copyfile(ROOT / "lean-toolchain", out / "lean-toolchain")
        env = dict(os.environ, LEAN_PATH=os.pathsep.join([temp] + paths), LEAN_NUM_THREADS="2")

        def run(*command):
            result = subprocess.run(command, cwd=out, env=env, stdout=subprocess.PIPE,
                                    stderr=subprocess.STDOUT, encoding="utf-8")
            if result.returncode or "warning:" in result.stdout or "sorryAx" in result.stdout:
                raise RuntimeError(f"{command[-1]} failed ({result.returncode})\n{result.stdout}")
            return result.stdout

        version = run(lean, "--version")
        if "version 4.36.0," not in version:
            raise SystemExit(version)
        print(version.strip(), flush=True)
        for name in sorted(expected):
            path = module_file(name)
            source = (ROOT / path).read_text(encoding="utf-8")
            if re.search(r"\b(sorry|admit|axiom|native_decide|unsafe)\b", source):
                raise SystemExit(f"Review proof markers in {path}")
            deps = re.findall(r"^import (" + LIB + r"\.\w+)", source, re.MULTILINE)
            if set(deps) - expected:
                raise SystemExit(f"Missing dependency in {name}")
            graph.add(name, *deps)
            shutil.copyfile(ROOT / path, out / path)
        graph.prepare()

        def build(name):
            path = module_file(name)
            run(lean, "-j2", "-o", path.with_suffix(".olean"), path)

        def replay(name):
            if f"replaying {name}" not in run(checker, "-v", name).splitlines():
                raise RuntimeError(f"No kernel replay for {name}")
            return name

        with ThreadPoolExecutor(max_workers=workers) as pool:
            pending = {}
            while graph.is_active():
                for name in graph.get_ready():
                    pending[pool.submit(build, name)] = name
                done, _ = wait(pending, return_when=FIRST_COMPLETED)
                for job in done:
                    job.result()
                    name = pending.pop(job)
                    graph.done(name)
                    print("Compiled " + name, file=sys.stderr, flush=True)
            audit = out / "Audit.lean"
            audit.write_text(f"import {LIB}.Main\n" +
                             "".join(f"#print axioms {d}\n" for d in declarations),
                             encoding="utf-8")
            log = run(lean, "-j2", audit.name)
            pattern = r"'([^']+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)"
            reports = {}
            for decl, raw in re.findall(pattern, log):
                extra = {a.strip() for a in raw.split(",") if a.strip()} - ALLOWED
                if extra:
                    raise SystemExit(f"{decl} uses {extra}")
                reports[decl] = raw
            if set(reports) != set(declarations):
                raise SystemExit(f"Check reports: {set(reports) ^ set(declarations)}")
            print(log, end="", flush=True)
            for name in pool.map(replay, sorted(expected)):
                print("Replayed " + name, flush=True)
        print(len(expected), "modules with kernel replay,", len(reports), "axiom reports PASS")


if __name__ == "__main__":
    main()
