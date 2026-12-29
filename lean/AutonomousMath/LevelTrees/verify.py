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
LIB = "LevelTrees"
MODULES = """
Board Closure ClosureCuts ClosureMST ClosureMap ClosureUnique Cost Delta Device Edges Fill
Gadget GadgetArms GadgetNet Iterate Lower Main Net Prices Ratio RatioBase RatioLog Round
SmallExtension SmallGap Splice Survive Upper UpperBands UpperBasic UpperCharge UpperCuts
UpperForest UpperJoin UpperLabels UpperMST UpperObserved UpperParts UpperRepair UpperRobust
UpperShortcut UpperTour
""".split()
EXPORTS = """
bill_map bill_add Board.fresh Board.receipts_valid Board.combined_cover IsMetric.lip
Net.basis_ne Net.basis_eq Net.ends_ne Net.span_value Net.zero_lip Net.cheap_le
Net.cheap_extra Net.le_full Net.full_edge Net.full_nn Net.full_symm Net.full_diag
Net.full_tri Net.full_lip Net.le_cheap Net.cheap_le_full Net.cheap_nn Net.cheap_symm
Net.cheap_diag Net.cheap_tri Net.cheap_lip Net.cheap_pos Net.cheap_metric Net.full_pos
Net.full_metric Net.cheap_cut Net.cheap_edge Net.cheap_strict Net.full_strict IsMetric.upper
exchange exchange_span forced image_join image_span IsTree.image span_preimage image_length
mst_image Same.map_on Same.map Same.empty Same.mst_eq Same.symm IsTree.ne IsTree.length_le
IsTree.unique same_of_forced Net.tree_mem Net.isTree Net.same Board.count_large
Board.pick_height Board.expanded Board.boards Board.mem_hits Board.step_lower
Board.step_upper Board.step_count Board.step_hits Board.step_labels Board.step_new
Board.all_seen Board.step_seen left_set right_set old_set count_set sum_set charge
Device.direct_charge Device.active_charge Device.both_charge Board.pad Gadget.many
Gadget.Prices.valid Gadget.Prices.bill_eq Gadget.Prices.cover device Gadget.direct_cut
Gadget.second_cut Gadget.entry_cut Gadget.pair_cut Gadget.basis Gadget.follow Gadget.span
Gadget.Prices.hc Gadget.Prices.margin Gadget.Prices.small Gadget.Prices.length
Gadget.Prices.direct_level Gadget.Prices.second_level Gadget.Prices.rises
Gadget.Prices.height Board.iteration request_labels opt_pos matching_gap Net.price_upper
Net.price_lower card_geom card_lower card_upper base_power compare_cost rounds_exist
rounds_ge rounds_cover rounds_le rounds_mono rounds_minimal rounds_card rounds_next
compare_parameter rounds_compare base_gt_one base_ge_one rounds_log_bounds rounds_asymptotic
rounds_linear Board.finish_step SmallExtension.metric SmallExtension.level_eq
SmallExtension.seen SmallExtension.lift_length SmallExtension.opt_eq
SmallExtension.potential_eq mem_unmatched mem_matching matching_labels
SmallExtension.matching_eq all_sizes_gap Net.left_side Net.right_side Net.side_eq
Net.old_plug Net.new_plug Net.side_old Net.restrict_base Net.extend Net.full_old
Net.cheap_old Upper.compatible_of_same Upper.potential_readout Upper.demand_readout
Upper.potential_upper Upper.demand_upper Upper.demand_upper_count Upper.band_nn
Upper.band_le Upper.toll_nn Upper.toll_total Upper.label_toll Upper.length_nn
Upper.length_mono Upper.length_union Upper.length_insert Upper.Metric.capped
Upper.Joined.refl Upper.Joined.symm Upper.Joined.trans Upper.Joined.edge Upper.Joined.pair
Upper.Joined.of_map Upper.Joined.mono Upper.Joined.agree Upper.Serves.mono
Upper.Joined.insert Upper.Roots.eq Upper.Roots.fix Upper.minimum_best Upper.opt_best
Upper.mst_best Upper.potential_best Upper.Span.crossing Upper.length_biUnion
Upper.potential_le_estimate Upper.trim_sub Upper.Joined.trimmed Upper.Joined.reach_iff
Upper.Span.trimmed Upper.Joined.erase_of_redundant Upper.Span.erase_of_redundant
Upper.side_mem Upper.Span.side_stable Upper.Span.side_span Upper.Span.side_union
Upper.Span.side_lengths Upper.prune Upper.opt_forest Upper.potential_forest Upper.cap_le
Upper.bundles Upper.estimate_le Upper.peak_le_payment Upper.estimate_le_potential
Upper.estimate_le_opt Upper.highest_nn Upper.le_highest Upper.attain Upper.estimate_zero
Upper.opt_nn Upper.potential_nn Upper.labels_agree Upper.Labels.count Upper.bounds
Upper.demand_bounds Upper.Span.cap_mst Upper.mst_tree Upper.clipped_eq Upper.reports_exist
Upper.Reports.read Upper.common_reports Upper.potential_uncertainty Upper.demand_uncertainty
Upper.label_spec Upper.roots_exist Upper.in_group Upper.Roots.mem Upper.Roots.span
Upper.parts_length Upper.Labels.partner Upper.Labels.part_le Upper.Labels.pay_le
Upper.potential_le_twice Upper.opt_le_potential Upper.Approx.control Upper.Approx.transfer
Upper.Approx.precision Upper.approx_demand_bounds Upper.approx_bounds Upper.Span.connect
Upper.Shortcut.join Upper.Tour.shortcut Upper.Tour.restrict Upper.Tour.distance
Upper.Tour.detour Upper.Span.open_tour Upper.Span.distance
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
