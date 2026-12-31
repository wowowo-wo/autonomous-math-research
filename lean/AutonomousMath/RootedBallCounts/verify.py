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
LIB = "RootedBallCounts"
MODULES = """
Apex Atlas Balls Boundaries Centers Chart Code Counting Decision Deck Dictionary
DictionaryBound Double FixedRadius Fragments Graphs Growth LowerArms LowerBlock
LowerBlockChart LowerBlockDegree LowerBlockLift LowerBlockRecover LowerBlockShort LowerChain
LowerChainDeck LowerChainFamily LowerChainNew LowerChainOld LowerChainRecover LowerCore
LowerCoreCount LowerCount LowerCover LowerEdited LowerFactorial LowerFrame LowerGirth
LowerGraph LowerGrowth LowerLift LowerLocal LowerMetric LowerMultiplicity LowerOrbit
LowerPadded LowerPatch LowerPaths LowerRate LowerRecovery LowerReflect LowerRegular
LowerRegularSharp LowerReplacement LowerResidue LowerSharp LowerStretch LowerSuppress
LowerTail LowerTailDegree LowerUniform LowerWindows Main Median Net Packing PowerBound Radii
Ramsey RealLower RegularSharp Remote Schedules Sharp SharpUpper SheetCount SheetDeck Signs
Small Threshold UpperBudget UpperCeil UpperConsequences UpperCount UpperCuts UpperEncoding
UpperExponential UpperFull UpperGlue UpperLog UpperMinor UpperMinorAssemble UpperMinorDeck
UpperMinorEstimate UpperMinorInputs UpperMinorLabels UpperMinorPadding UpperMinorParts
UpperMinorReduce UpperMinorTheorem UpperMinorTypes UpperNumeric UpperOwners UpperPartition
UpperPieceCount UpperPieces UpperReaders UpperRecovery UpperScale UpperSeparator
UpperSeparatorCount UpperSeparatorScale UpperSparse UpperUniform UpperVisits
""".split()
EXPORTS = """
Assembly.extra_iso Assembly.delete_extra Assembly.swap_isolates Assembly.cancel
Assembly.universal_iff Assembly.apex Assembly.only_apex Assembly.reflect
Assembly.aug_connected Assembly.aug_diameter Distances.atlas Distances.padded
Distances.center_index Distances.nonexpanding Distances.BallCopy.inside
Distances.Listed.observed Distances.boundaries Distances.Eligible.hub Distances.Hub.close
Distances.Hub.nearest Distances.Hub.le_root Distances.Hub.root_le Distances.Hub.lip
Distances.centers Distances.cross Distances.Chart.crossing Distances.Chart.dictionary
Distances.code Distances.connected Distances.counting Assembly.exact_allows
Assembly.full_copy Assembly.original Assembly.exact_of_iso Assembly.reflect_cards
Assembly.isomorphism_reduction Graphs.reaches Graphs.ball_connected Graphs.allowed_of_deck
Distances.has_near Distances.atBest_eq Distances.short_dictionary Graphs.dictionary_bound
Graphs.deck_bound Lifts.projected Lifts.to_extra Lifts.connected Lifts.invol Lifts.transform
Lifts.local_flip Graphs.power_dictionary Graphs.power_deck Peeling.join Peeling.fragment
Peeling.peel Graphs.separation Graphs.geodesic Graphs.listed Graphs.different
Graphs.degree_cap Graphs.finite_count Peeling.patch_subset Peeling.patch_mono
Peeling.center_mem Peeling.patch_inside Peeling.slow_layer Core.Inside.flip
Core.Inside.irrefl Core.order Core.charge_bound Core.charge_inside Core.charge_cross
Core.initial Core.Reached.step Core.Reached.commute Block.ports_exist Block.Exit.unique
Block.Exit.index Block.used_eq Block.Inside.flip Block.Link.flip Block.Link.adj
Block.Link.unique Block.Inside.cannot Block.through Block.find_link Block.three Block.within
Block.connected Block.extend Block.align_ports Block.exit_iff Block.used_iff Block.degree
Block.adj_lift Block.projection Block.match_block Block.regular_deck Block.Short.map
Block.same_block Block.recover Block.Link.not_short Block.Inside.short Block.short_iff
Chain.cells Chain.at_first Chain.at_last Chain.connected Chain.edit Chain.near_iff
Chain.restrict_deck Chain.edited Chain.pad regular_conversion Chain.new_degree
Chain.hit_unique Chain.hit_unique_left Chain.key_pair Chain.old_key_valid Chain.old_degree
Chain.new_triangle Chain.old_clean Chain.Touch.map Chain.marked Chain.recover
Core.read_popPush Core.reduced_popPush Core.popPush_length Core.chart_exists Core.Chart.symm
Core.Chart.center Core.Chart.color lifted_families Caterpillar.order_formula
Caterpillar.ones_le Caterpillar.order_padded Caterpillar.caterpillar_family
Core.Frame.shift_reverse Core.Frame.shift_tree Core.Frame.shift_chord Core.Frame.shift_cycle
Core.Frame.shift_free Core.Frame.cover_read Core.Frame.cover_free Core.Frame.spread
Core.Frame.tree_next Core.Frame.cycle_next Core.Frame.cover_joined Core.edited_deck
Estimate.count_log Estimate.base_cost Core.Frame.exists_frame Core.Frame.twice
Core.Frame.moves Core.Frame.unique Core.Frame.exists_index Core.Frame.index_bound
Core.Frame.three Core.Frame.index_exists Core.Frame.other_bound Core.trace_length
Core.trace_path Core.trace_injective Core.free_of_girth Caterpillar.shortest
Caterpillar.graph_connected Caterpillar.walk_bound Caterpillar.graph_distance
Caterpillar.subcubic Caterpillar.tree Caterpillar.graph_deck Caterpillar.iso_metric
Caterpillar.subcubic_tree_family Caterpillar.total_estimate Caterpillar.parameters
Core.adjacency Core.lift_walk Core.maps_ball Core.balls_match Core.equal_deck
Patch.propagate Patch.next_le Patch.local_match Caterpillar.ext_vertex Caterpillar.base_pos
Caterpillar.base_ht Caterpillar.ht_le Caterpillar.self_d Caterpillar.symm_d
Caterpillar.tri_d Caterpillar.coord_bound Caterpillar.Shift.flip Caterpillar.Shift.unique
Caterpillar.Shift.isometry Caterpillar.Agree.flip Caterpillar.Agree.transport
Caterpillar.same_ball Caterpillar.deck_of_windows Caterpillar.common_deck
Core.Frame.unique_code Core.Frame.describes_of_iso Core.Frame.many
Core.Reflection.act_linear Core.Reflection.coords_inj Core.Reflection.order_le
Core.Reflection.after_cancel Core.Reflection.read_action Core.Reflection.graph_free
Core.Reflection.graph_joined Core.padded_deck Core.padded_degree Core.padded_recover
Core.padded_family Patch.Match.symm Patch.Match.trans Patch.align Patch.replacement
Core.arm_path Core.cross_path Core.connected Core.advance Core.reached Core.edge_iff
Estimate.sheets Estimate.rate large_girth_lower Caterpillar.mark_bounds Caterpillar.padded
Caterpillar.d_base Caterpillar.d_left Caterpillar.d_right Caterpillar.d_ends
Caterpillar.Padded.long Caterpillar.Padded.inner Caterpillar.Padded.ends
Caterpillar.Isometric.symm Caterpillar.Padded.mark_mono Caterpillar.Padded.recovery
Caterpillar.layouts_distinct Core.Reflection.different Core.Reflection.split_color
Core.Reflection.size Core.Reflection.growth Core.Reflection.reflect_bound
Core.Reflection.alter_twice Core.Reflection.act_seed Core.Reflection.recover_word
TriangleAt.map Block.no_triangle regularize regular_lower uniform_regular_lower
Patch.Edit.far Patch.Edit.near Patch.edit_deck Estimate.residue Estimate.scales
Estimate.log_bound Estimate.compare_logs Estimate.log_split Estimate.tree_logs
tree_contribution uniform_subcubic_lower Core.joined_of_connected Core.span_condition
Core.transfer_family Core.arm_degree Core.hub_degree Core.degree_bound Core.degree_three
Core.hub_image Core.recover Tail.connected Tail.edit Tail.new_adj Tail.preserves_old
Tail.recover Tail.degree Core.two Caterpillar.SameGraphDeck.trans
Caterpillar.SameGraphDeck.of_iso Caterpillar.uniform_tree_lower Caterpillar.outside
Caterpillar.rotate_window Caterpillar.signal_injective Caterpillar.layout_card
Caterpillar.common_windows Caterpillar.marked_slot Caterpillar.common_spine_windows
Caterpillar.spine_injective Distances.best_exists Distances.cost_lipschitz Distances.trim
Distances.net Distances.sparse_card Distances.sparse_budget Distances.small_sphere
Distances.Remote.no_gap Distances.Remote.spread Distances.Remote.no_quad Peeling.power_bound
Peeling.power_log mem_candidates candidates_sum retain positions stars four_same
Graphs.normalize_count Graphs.sharp_lower Graphs.regular_subset Graphs.regular_sharp
Distances.packing Distances.radii_mem Distances.radii_inc Distances.cut_mem
Distances.cut_from Distances.mem_unit Distances.sparse_overlap Distances.crossing_value
Distances.plan Distances.Plan.osc_early Distances.Plan.osc_late Distances.Plan.covered
Distances.Plan.short Distances.Plan.close Graphs.sizes_bounded Graphs.sharp
Graphs.C_nonnegative Graphs.large_radius Graphs.bounded_degree Lifts.graph_injective
Lifts.select Lifts.lift_count Lifts.in_ball Lifts.common_deck Lifts.symmetric Lifts.extend
Lifts.parity_local Graphs.adjacency_count Graphs.short_log Graphs.log_adjacency
Graphs.small_scale Graphs.many_outputs Graphs.polynomial_outputs Graphs.output_threshold
Encoding.pay Numeric.rate_nonneg Numeric.sparse_bound Numeric.ceilings Numeric.exp_estimate
Numeric.large Numeric.bounded Encoding.count_with_full_chart Encoding.degree_bound
Encoding.partition_count Carving.tail Carving.total Carving.weighted_charge
Carving.hit_count Carving.choose_index Carving.carving Encoding.pack Encoding.encode
Encoding.same_message Encoding.count Numeric.tail_identity Numeric.tail_bounds
Numeric.incidence_rate Encoding.full_hit Encoding.alternative Glue.Join.cross
Glue.Join.kernel Glue.Join.unique Glue.store Glue.decode Glue.cardinal Numeric.letter_short
Numeric.letter_long Numeric.log_messages Pieces.padding_of_unit Pieces.trivial_padding
Pieces.minor_bound Pieces.join_isos Pieces.assemble Pieces.comp_eq Pieces.large_iff
Pieces.ball_full Pieces.large_ball Pieces.label_edge Pieces.large_fiber Pieces.small_fiber
Pieces.restore Pieces.count_log Pieces.sparse_estimate Pieces.split_of_separator
Pieces.label_bound Pieces.relabel Pieces.inexpensive Pieces.padded_dictionary
Pieces.partition_view Pieces.partition_dictionary Pieces.inside_core Pieces.Deck.agrees
Pieces.Deck.allowed Pieces.Deck.big Pieces.reduced_distinct Pieces.deck_sparse
Pieces.family_size Pieces.arc_bound Pieces.conditional_minor Pieces.token_eq
Pieces.occurrence_count Pieces.match_labels Numeric.upper Carving.owner_mem
Carving.visits_card Carving.incidence_card Carving.link_card Carving.Run.legal
Carving.bill_nonneg Carving.partition_bound Pieces.View.walks Pieces.View.stay
Pieces.View.keep_key Pieces.View.key_of_kept Pieces.View.recover Pieces.View.store
Pieces.unique Pieces.count Pieces.View.injective Pieces.View.deleted_iff
Pieces.View.joined_iff Pieces.View.step_iff Pieces.View.edge_iff Encoding.lookup_hit
Encoding.pair_hit Encoding.concrete ChartCode.Realization.sound
ChartCode.Realization.complete ChartCode.Realization.recover_edge
ChartCode.Realization.recovery Numeric.Scale.spos Numeric.Scale.rpos Numeric.Scale.nlarge
Numeric.Scale.radius Numeric.Scale.ratio Numeric.Scale.log_ratio Numeric.Scale.qpos
Numeric.Scale.slot_estimate Numeric.Scale.log_slots Glue.Join.edge_bound Glue.crude
Glue.linear Glue.entropy_nonneg Glue.log_recurrence Glue.recurrence Glue.root_nonneg
Glue.root_four Glue.root_two Glue.root_low Glue.base Glue.smaller Glue.root_cost
Glue.step_budget Carving.toll_sum Carving.sparse_index Carving.sparse Carving.bills_nonneg
Carving.visits_toll Carving.exceptional Numeric.from_count Carving.Schedule.threshold_le
Carving.Schedule.contains Carving.Schedule.meets Carving.empty_visits Carving.Run.total
Carving.visit_bound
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
