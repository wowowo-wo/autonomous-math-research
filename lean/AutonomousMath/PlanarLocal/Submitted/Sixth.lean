import Definitions.Def_ryo4376Rounds
import Definitions.Def_ryo4376Layouts
import Definitions.Def_TCS500_D_Graphs
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.Convex.Segment
import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Combinatorics.SimpleGraph.Bipartite
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Finite
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Combinatorics.SimpleGraph.Hasse
import Mathlib.Combinatorics.SimpleGraph.Maps
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.SimpleGraph.Subgraph
import Mathlib.Combinatorics.SimpleGraph.Walk.Traversal
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Finset.Union
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Card
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.GroupTheory.Perm.Cycle.Basic
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Logic.Equiv.Prod
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Tactic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Connected.PathConnected
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Topology.Sion
namespace ryo.BagMass
end ryo.BagMass
namespace ryo.ConflictAssembly
end ryo.ConflictAssembly
namespace ryo.CorridorConnected
end ryo.CorridorConnected
namespace ryo.CorridorDiameter
end ryo.CorridorDiameter
namespace ryo.FiniteTransport433
end ryo.FiniteTransport433
namespace ryo.FiniteUniversalCoupling
end ryo.FiniteUniversalCoupling
namespace ryo.GraphExpansionTransport433
end ryo.GraphExpansionTransport433
namespace ryo.GraphFiniteTransport433
end ryo.GraphFiniteTransport433
namespace ryo.MarkedDegree
end ryo.MarkedDegree
namespace ryo.OfficialChoice
end ryo.OfficialChoice
namespace ryo.OfficialSparse
end ryo.OfficialSparse
namespace ryo.Planar
end ryo.Planar
namespace ryo.Planar.BagRoundParameterChoice
end ryo.Planar.BagRoundParameterChoice
namespace ryo.Planar.BagState
end ryo.Planar.BagState
namespace ryo.Planar.BagState.BagMassRigidity
end ryo.Planar.BagState.BagMassRigidity
namespace ryo.Planar.BagState.FamilyConflictBridge
end ryo.Planar.BagState.FamilyConflictBridge
namespace ryo.Planar.BagState.FamilyGroup
end ryo.Planar.BagState.FamilyGroup
namespace ryo.Planar.BagState.FamilyHistoricalCorridors
end ryo.Planar.BagState.FamilyHistoricalCorridors
namespace ryo.Planar.BagState.FamilySelected
end ryo.Planar.BagState.FamilySelected
namespace ryo.Planar.BagState.MarkedPushforward
end ryo.Planar.BagState.MarkedPushforward
namespace ryo.Planar.BagState.SelectedMarks
end ryo.Planar.BagState.SelectedMarks
namespace ryo.Planar.BinBoundary
end ryo.Planar.BinBoundary
namespace ryo.Planar.BoundedConflict
end ryo.Planar.BoundedConflict
namespace ryo.Planar.BoundedPartition
end ryo.Planar.BoundedPartition
namespace ryo.Planar.ChoiceCount
end ryo.Planar.ChoiceCount
namespace ryo.Planar.ChoiceFamily
end ryo.Planar.ChoiceFamily
namespace ryo.Planar.EligibleMass
end ryo.Planar.EligibleMass
namespace ryo.Planar.ExceptionalActualCenters
end ryo.Planar.ExceptionalActualCenters
namespace ryo.Planar.ExceptionalBall
end ryo.Planar.ExceptionalBall
namespace ryo.Planar.ExceptionalColor
end ryo.Planar.ExceptionalColor
namespace ryo.Planar.ExceptionalCounting
end ryo.Planar.ExceptionalCounting
namespace ryo.Planar.ExceptionalDyadic
end ryo.Planar.ExceptionalDyadic
namespace ryo.Planar.ExceptionalLayer
end ryo.Planar.ExceptionalLayer
namespace ryo.Planar.ExceptionalMassSeparation
end ryo.Planar.ExceptionalMassSeparation
namespace ryo.Planar.ExceptionalMinor
end ryo.Planar.ExceptionalMinor
namespace ryo.Planar.ExceptionalOverlap
end ryo.Planar.ExceptionalOverlap
namespace ryo.Planar.ExceptionalSampleMinor
end ryo.Planar.ExceptionalSampleMinor
namespace ryo.Planar.ExceptionalTargetBound
end ryo.Planar.ExceptionalTargetBound
namespace ryo.Planar.GapWindowChoice
end ryo.Planar.GapWindowChoice
namespace ryo.Planar.IndependentWitness
end ryo.Planar.IndependentWitness
namespace ryo.Planar.PriorityWin
end ryo.Planar.PriorityWin
namespace ryo.Planar.SmallChoiceMass
end ryo.Planar.SmallChoiceMass
namespace ryo.Planar.SmallGroupChoiceBridge
end ryo.Planar.SmallGroupChoiceBridge
namespace ryo.Planar.SupportAbsorption
end ryo.Planar.SupportAbsorption
namespace ryo.Planar.TargetActiveResidual433
end ryo.Planar.TargetActiveResidual433
namespace ryo.Planar.TargetBagObservation433
end ryo.Planar.TargetBagObservation433
namespace ryo.Planar.TargetBandBudget
end ryo.Planar.TargetBandBudget
namespace ryo.Planar.TargetBandComponents
end ryo.Planar.TargetBandComponents
namespace ryo.Planar.TargetBandFull
end ryo.Planar.TargetBandFull
namespace ryo.Planar.TargetBandMassUnion
end ryo.Planar.TargetBandMassUnion
namespace ryo.Planar.TargetBandRatio
end ryo.Planar.TargetBandRatio
namespace ryo.Planar.TargetBandResidual
end ryo.Planar.TargetBandResidual
namespace ryo.Planar.TargetCanonicalComponent433
end ryo.Planar.TargetCanonicalComponent433
namespace ryo.Planar.TargetChoice
end ryo.Planar.TargetChoice
namespace ryo.Planar.TargetChoice.PublicHistory
end ryo.Planar.TargetChoice.PublicHistory
namespace ryo.Planar.TargetCombinedLoss433
end ryo.Planar.TargetCombinedLoss433
namespace ryo.Planar.TargetCommonClass433
end ryo.Planar.TargetCommonClass433
namespace ryo.Planar.TargetDecoder433
end ryo.Planar.TargetDecoder433
namespace ryo.Planar.TargetDecoderCost433
end ryo.Planar.TargetDecoderCost433
namespace ryo.Planar.TargetEligibleVertexCoverage
end ryo.Planar.TargetEligibleVertexCoverage
namespace ryo.Planar.TargetExpectedRule433
end ryo.Planar.TargetExpectedRule433
namespace ryo.Planar.TargetFinalMarkedCut
end ryo.Planar.TargetFinalMarkedCut
namespace ryo.Planar.TargetFinalSelectedPieces
end ryo.Planar.TargetFinalSelectedPieces
namespace ryo.Planar.TargetFinalSeparatorTransfer
end ryo.Planar.TargetFinalSeparatorTransfer
namespace ryo.Planar.TargetHereditary433
end ryo.Planar.TargetHereditary433
namespace ryo.Planar.TargetHistogram
end ryo.Planar.TargetHistogram
namespace ryo.Planar.TargetIntrinsicCutComponents
end ryo.Planar.TargetIntrinsicCutComponents
namespace ryo.Planar.TargetJointSeparatorTransfer433
end ryo.Planar.TargetJointSeparatorTransfer433
namespace ryo.Planar.TargetPhysicalDeletion433
end ryo.Planar.TargetPhysicalDeletion433
namespace ryo.Planar.TargetPlaneK5
end ryo.Planar.TargetPlaneK5
namespace ryo.Planar.TargetPrediction433
end ryo.Planar.TargetPrediction433
namespace ryo.Planar.TargetPrivateActualWin
end ryo.Planar.TargetPrivateActualWin
namespace ryo.Planar.TargetPrivateBoundaryTransport
end ryo.Planar.TargetPrivateBoundaryTransport
namespace ryo.Planar.TargetPrivateCandidateLocality
end ryo.Planar.TargetPrivateCandidateLocality
namespace ryo.Planar.TargetPrivateCandidateSlots
end ryo.Planar.TargetPrivateCandidateSlots
namespace ryo.Planar.TargetPrivateCandidateTransport
end ryo.Planar.TargetPrivateCandidateTransport
namespace ryo.Planar.TargetPrivateClosed433
end ryo.Planar.TargetPrivateClosed433
namespace ryo.Planar.TargetPrivateComponent433
end ryo.Planar.TargetPrivateComponent433
namespace ryo.Planar.TargetPrivateCutCharge
end ryo.Planar.TargetPrivateCutCharge
namespace ryo.Planar.TargetPrivateEdge433
end ryo.Planar.TargetPrivateEdge433
namespace ryo.Planar.TargetPrivateEligibleWin
end ryo.Planar.TargetPrivateEligibleWin
namespace ryo.Planar.TargetPrivateGlobalSampling
end ryo.Planar.TargetPrivateGlobalSampling
namespace ryo.Planar.TargetPrivateHereditaryCompose
end ryo.Planar.TargetPrivateHereditaryCompose
namespace ryo.Planar.TargetPrivateIteration
end ryo.Planar.TargetPrivateIteration
namespace ryo.Planar.TargetPrivateLabelEquiv
end ryo.Planar.TargetPrivateLabelEquiv
namespace ryo.Planar.TargetPrivateLaw433
end ryo.Planar.TargetPrivateLaw433
namespace ryo.Planar.TargetPrivateMarkCollision
end ryo.Planar.TargetPrivateMarkCollision
namespace ryo.Planar.TargetPrivatePartitionCost
end ryo.Planar.TargetPrivatePartitionCost
namespace ryo.Planar.TargetPrivatePriorityProbability
end ryo.Planar.TargetPrivatePriorityProbability
namespace ryo.Planar.TargetPrivateRemovedCharge
end ryo.Planar.TargetPrivateRemovedCharge
namespace ryo.Planar.TargetPrivateResidualEdgeCost
end ryo.Planar.TargetPrivateResidualEdgeCost
namespace ryo.Planar.TargetPrivateResidualStep
end ryo.Planar.TargetPrivateResidualStep
namespace ryo.Planar.TargetPrivateRestrictedView
end ryo.Planar.TargetPrivateRestrictedView
namespace ryo.Planar.TargetPrivateRoundCompose
end ryo.Planar.TargetPrivateRoundCompose
namespace ryo.Planar.TargetPrivateRoundMass
end ryo.Planar.TargetPrivateRoundMass
namespace ryo.Planar.TargetPrivateSubtypeBridge
end ryo.Planar.TargetPrivateSubtypeBridge
namespace ryo.Planar.TargetQuotientPart433
end ryo.Planar.TargetQuotientPart433
namespace ryo.Planar.TargetQuotientRounds433
end ryo.Planar.TargetQuotientRounds433
namespace ryo.Planar.TargetQuotientWindow433
end ryo.Planar.TargetQuotientWindow433
namespace ryo.Planar.TargetRefinedDecoder433
end ryo.Planar.TargetRefinedDecoder433
namespace ryo.Planar.TargetSeparatedEdges433
end ryo.Planar.TargetSeparatedEdges433
namespace ryo.Planar.TargetSeparatorRecursion
end ryo.Planar.TargetSeparatorRecursion
namespace ryo.Planar.TargetTerminalCost433
end ryo.Planar.TargetTerminalCost433
namespace ryo.Planar.TargetTwoDisks433
end ryo.Planar.TargetTwoDisks433
namespace ryo.Planar.TargetWeightedBandShift
end ryo.Planar.TargetWeightedBandShift
namespace ryo.PlaneDrawingBridge
end ryo.PlaneDrawingBridge
namespace ryo.QuotientConflict
end ryo.QuotientConflict
namespace ryo.QuotientTransfer
end ryo.QuotientTransfer
namespace ryo.SamplingCount
end ryo.SamplingCount
namespace ryo.SamplingIndependent
end ryo.SamplingIndependent
namespace ryo.SelectedPieces
end ryo.SelectedPieces
namespace ryo.StableCorridors
end ryo.StableCorridors
namespace ryo.StableScaleCount
end ryo.StableScaleCount
namespace ryo.StableTargets
end ryo.StableTargets
namespace ryo.TargetCapacity
end ryo.TargetCapacity
namespace ryo.TargetOverlapCount
end ryo.TargetOverlapCount
namespace ryo.UnmergedOverlapCount
end ryo.UnmergedOverlapCount
namespace ryo.WeightedEdgeDouble
end ryo.WeightedEdgeDouble
namespace ryo.WeightedSparse
end ryo.WeightedSparse
section Unit4
-- ryo.StableTargets
namespace ryo.StableTargets

open SimpleGraph

theorem within_symm {V : Type*} {A : SimpleGraph V} {r : ℕ} {x z : V}
    (h : within A r x z) : within A r z x := by
  rcases h with ⟨p, hp⟩
  exact ⟨p.reverse, by simpa only [SimpleGraph.Walk.length_reverse] using hp⟩

theorem within_add {V : Type*} {A : SimpleGraph V} {r s : ℕ} {x y z : V}
    (hxy : within A r x y) (hyz : within A s y z) :
    within A (r + s) x z := by
  rcases hxy with ⟨p, hp⟩
  rcases hyz with ⟨q, hq⟩
  refine ⟨p.append q, ?_⟩
  simpa only [SimpleGraph.Walk.length_append] using Nat.add_le_add hp hq

theorem within_mono {V : Type*} {A : SimpleGraph V} {r s : ℕ} {x z : V}
    (h : within A r x z) (hrs : r ≤ s) : within A s x z := by
  rcases h with ⟨p, hp⟩
  exact ⟨p, hp.trans hrs⟩

theorem within_refl {V : Type*} (A : SimpleGraph V) (x : V) :
    within A 0 x x := by
  exact ⟨.nil, by simp⟩

theorem within_adj {V : Type*} {A : SimpleGraph V} {x y : V}
    (hxy : A.Adj x y) : within A 1 x y := by
  exact ⟨.cons hxy .nil, by simp⟩

/-- Intersecting support unions force the centers to be close in the auxiliary graph. -/
theorem within_of_supportBall_overlap {W V : Type*} (A : SimpleGraph W)
    (support : W → Set V)
    (hconflict : ∀ z z' : W, z ≠ z' →
      (∃ v, v ∈ support z ∧ v ∈ support z') → A.Adj z z')
    (r : ℕ) (x x' : W)
    (hoverlap : (supportBall A support r x ∩ supportBall A support r x').Nonempty) :
    within A (2 * r + 1) x x' := by
  obtain ⟨v, hvx, hvx'⟩ := hoverlap
  obtain ⟨z, hxz, hvz⟩ := hvx
  obtain ⟨z', hx'z', hvz'⟩ := hvx'
  have hzz' : within A 1 z z' := by
    by_cases h : z = z'
    · subst z'
      exact within_mono (within_refl A z) (by omega)
    · exact within_adj (hconflict z z' h ⟨v, hvz, hvz'⟩)
  have hroute : within A (r + 1 + r) x x' :=
    within_add (within_add hxz hzz') (within_symm hx'z')
  exact within_mono hroute (by omega)

/-- Stabilized target sets agree at centers at distance at most `2r+1`. -/
theorem stable_targets_eq {V Y : Type*} (A : SimpleGraph V)
    (T : V → Y → Prop) (r : ℕ) (hr : 1 ≤ r) (x x' : V)
    (hxx' : within A (2 * r + 1) x x')
    (hx : targets A T r x = targets A T (5 * r) x)
    (hx' : targets A T r x' = targets A T (5 * r) x') :
    targets A T r x = targets A T r x' := by
  have hbound : (2 * r + 1) + r ≤ 5 * r := by omega
  have hbound' : (2 * r + 1) + r ≤ 5 * r := hbound
  apply Set.Subset.antisymm
  · intro y hy
    obtain ⟨z, hxz, hT⟩ := hy
    have hx'z : within A (5 * r) x' z :=
      within_mono (within_add (within_symm hxx') hxz) hbound
    have h : y ∈ targets A T (5 * r) x' := ⟨z, hx'z, hT⟩
    rw [← hx'] at h
    exact h
  · intro y hy
    obtain ⟨z, hx'z, hT⟩ := hy
    have hxz : within A (5 * r) x z :=
      within_mono (within_add hxx' hx'z) hbound'
    have h : y ∈ targets A T (5 * r) x := ⟨z, hxz, hT⟩
    rw [← hx] at h
    exact h

/-- The manuscript's overlap form of target stabilization. -/
theorem stable_targets_of_support_overlap {W V Y : Type*} (A : SimpleGraph W)
    (support : W → Set V) (T : W → Y → Prop)
    (hconflict : ∀ z z' : W, z ≠ z' →
      (∃ v, v ∈ support z ∧ v ∈ support z') → A.Adj z z')
    (r : ℕ) (hr : 1 ≤ r) (x x' : W)
    (hoverlap : (supportBall A support r x ∩ supportBall A support r x').Nonempty)
    (hx : targets A T r x = targets A T (5 * r) x)
    (hx' : targets A T r x' = targets A T (5 * r) x') :
    targets A T r x = targets A T r x' := by
  exact stable_targets_eq A T r hr x x'
    (within_of_supportBall_overlap A support hconflict r x x' hoverlap) hx hx'

end ryo.StableTargets
end Unit4
section Unit6
-- ryo.PlaneDrawingBridge
open scoped Classical

namespace ryo.PlaneDrawingBridge

def position {n : ℕ} (p : Fin n → ℝ × ℝ) (u : Fin n) : ℂ :=
  ⟨(p u).1, (p u).2⟩

/-- Exact three-clause shape of PaperLib's straight-line drawing predicate. -/
def IsStraightLinePlanarDrawing {n : ℕ}
    (G : SimpleGraph (Fin n)) (pos : Fin n → ℂ) : Prop :=
  Function.Injective pos ∧
    (∀ ⦃u v : Fin n⦄, G.Adj u v → ∀ w : Fin n,
      pos w ∉ openSegment ℝ (pos u) (pos v)) ∧
    (∀ ⦃u v u' v' : Fin n⦄, G.Adj u v → G.Adj u' v' →
      s(u, v) ≠ s(u', v') →
      Disjoint (openSegment ℝ (pos u) (pos v))
        (openSegment ℝ (pos u') (pos v')))

private theorem adj_iff {n : ℕ} (g : AtlasA.Graph n)
    (hg : AtlasA.simple g) (u v : Fin n) :
    (graph g).Adj u v ↔ g u v = true := by
  rw [graph, SimpleGraph.fromRel_adj]
  constructor
  · rintro ⟨_, h | h⟩
    · exact h
    · simpa [hg.2 u v] using h
  · intro h
    refine ⟨?_, Or.inl h⟩
    intro huv
    subst v
    simp [hg.1 u] at h

private theorem mem_undirectedList_iff_u6 {n : ℕ} (g : AtlasA.Graph n)
    (u v : Fin n) :
    (u, v) ∈ AtlasA.undirectedList g ↔ u < v ∧ g u v = true := by
  simp [AtlasA.undirectedList, AtlasA.arcList, and_comm]

private theorem mem_openSegment_iff {n : ℕ} (p : Fin n → ℝ × ℝ)
    (u v : Fin n) (z : ℂ) :
    z ∈ openSegment ℝ (position p u) (position p v) ↔
      ∃ t : ℝ, 0 < t ∧ t < 1 ∧
        z.re = (1 - t) * (p u).1 + t * (p v).1 ∧
        z.im = (1 - t) * (p u).2 + t * (p v).2 := by
  rw [openSegment_eq_image]
  simp only [Set.mem_image, Set.mem_Ioo]
  constructor
  · rintro ⟨t, ⟨ht0, ht1⟩, rfl⟩
    refine ⟨t, ht0, ht1, ?_, ?_⟩
    · simp [position]
    · simp [position]
  · rintro ⟨t, ht0, ht1, hre, him⟩
    refine ⟨t, ⟨ht0, ht1⟩, ?_⟩
    apply Complex.ext <;> simp [position, hre, him]

private theorem position_injective {n : ℕ} (p : Fin n → ℝ × ℝ)
    (hp : Function.Injective p) : Function.Injective (position p) := by
  intro u v h
  apply hp
  apply Prod.ext
  · exact congrArg Complex.re h
  · exact congrArg Complex.im h

private def orderedEdge {n : ℕ} (u v : Fin n) : Fin n × Fin n :=
  if u < v then (u, v) else (v, u)

private theorem orderedEdge_mem {n : ℕ} (g : AtlasA.Graph n)
    (hg : AtlasA.simple g) {u v : Fin n} (h : (graph g).Adj u v) :
    orderedEdge u v ∈ AtlasA.undirectedList g := by
  have h' := (adj_iff g hg u v).mp h
  unfold orderedEdge
  split_ifs with huv
  · exact (mem_undirectedList_iff_u6 g u v).mpr ⟨huv, h'⟩
  · have hvu : v < u := lt_of_le_of_ne (le_of_not_gt huv) h.ne.symm
    exact (mem_undirectedList_iff_u6 g v u).mpr
      ⟨hvu, by simpa [hg.2 u v] using h'⟩

private theorem orderedEdge_sym2 {n : ℕ} (u v : Fin n) :
    s((orderedEdge u v).1, (orderedEdge u v).2) = s(u, v) := by
  unfold orderedEdge
  split_ifs
  · rfl
  · exact Sym2.eq_swap

private theorem orderedEdge_ne {n : ℕ} {u v a b : Fin n}
    (h : s(u, v) ≠ s(a, b)) : orderedEdge u v ≠ orderedEdge a b := by
  intro heq
  apply h
  calc
    s(u, v) = s((orderedEdge u v).1, (orderedEdge u v).2) :=
      (orderedEdge_sym2 u v).symm
    _ = s((orderedEdge a b).1, (orderedEdge a b).2) := by rw [heq]
    _ = s(a, b) := orderedEdge_sym2 a b

private theorem orderedEdge_segment {n : ℕ} (p : Fin n → ℝ × ℝ)
    (u v : Fin n) :
    openSegment ℝ (position p u) (position p v) =
      openSegment ℝ (position p (orderedEdge u v).1)
        (position p (orderedEdge u v).2) := by
  unfold orderedEdge
  split_ifs
  · rfl
  · exact openSegment_symm ℝ _ _

/-- The official plane witness yields a drawing satisfying exactly PaperLib's
three straight-line drawing clauses. -/
theorem straightLineDrawing_of_plane {n : ℕ} (g : AtlasA.Graph n)
    (hg : AtlasA.simple g) (hplane : AtlasA.plane g) :
    ∃ pos : Fin n → ℂ, IsStraightLinePlanarDrawing (graph g) pos := by
  rcases hplane with ⟨p, hp, hn, hc⟩
  refine ⟨position p, position_injective p hp, ?_, ?_⟩
  · intro u v huv w hw
    let e := orderedEdge u v
    have he : e ∈ AtlasA.undirectedList g := orderedEdge_mem g hg huv
    have hno := hn e he w
    apply hno
    have hseg : position p w ∈
        openSegment ℝ (position p e.1) (position p e.2) := by
      rw [orderedEdge_segment p u v] at hw
      exact hw
    exact (mem_openSegment_iff p e.1 e.2 (position p w)).mp hseg
  · intro u v a b huv hab hne
    rw [Set.disjoint_left]
    intro z hz1 hz2
    let e := orderedEdge u v
    let f := orderedEdge a b
    have he : e ∈ AtlasA.undirectedList g := orderedEdge_mem g hg huv
    have hf : f ∈ AtlasA.undirectedList g := orderedEdge_mem g hg hab
    have hef : e ≠ f := orderedEdge_ne hne
    apply hc e he f hf hef
    refine ⟨(z.re, z.im), ?_, ?_⟩
    · have hz : z ∈ openSegment ℝ (position p e.1) (position p e.2) := by
        rw [orderedEdge_segment p u v] at hz1
        exact hz1
      exact (mem_openSegment_iff p e.1 e.2 z).mp hz
    · have hz : z ∈ openSegment ℝ (position p f.1) (position p f.2) := by
        rw [orderedEdge_segment p a b] at hz2
        exact hz2
      exact (mem_openSegment_iff p f.1 f.2 z).mp hz

end ryo.PlaneDrawingBridge
end Unit6
section Unit20
-- ryo.StateConflict
open SimpleGraph
namespace ryo.Planar.BagState

/-- Ignore stored supports of labels that have been absorbed in an earlier
round. They are not vertices of the current quotient. -/
noncomputable def State.activeSupport {n : ℕ} {G : SimpleGraph (Fin n)}
    (S : State G) (x : Fin n) : Finset (Fin n) :=
  if x ∈ S.active then S.support x else ∅

theorem State.activeSupport_eq {n : ℕ} {G : SimpleGraph (Fin n)}
    (S : State G) (x : Fin n) (hx : x ∈ S.active) :
    S.activeSupport x = S.support x := by
  simp [State.activeSupport, hx]

/-- Normalizing inactive labels does not alter any state invariant. It lets
generic support-intersection lemmas quantify over every label safely. -/
noncomputable def State.trimInactiveSupports {n : ℕ}
    {G : SimpleGraph (Fin n)} (S : State G) : State G :=
  { S with
    support := S.activeSupport
    contained := by
      intro x hx
      rw [S.activeSupport_eq x hx]
      exact S.contained x hx
    connected := by
      intro x hx
      rw [S.activeSupport_eq x hx]
      exact S.connected x hx }

theorem State.supportConflict_of_activeSupport_overlap {n : ℕ}
    {G : SimpleGraph (Fin n)} (S : State G) (a b : Fin n)
    (hne : a ≠ b)
    (hoverlap : ¬Disjoint (S.activeSupport a) (S.activeSupport b)) :
    S.supportConflict.Adj a b := by
  classical
  have ha : a ∈ S.active := by
    by_contra h
    simp [State.activeSupport, h] at hoverlap
  have hb : b ∈ S.active := by
    by_contra h
    simp [State.activeSupport, h] at hoverlap
  exact ⟨hne, ha, hb, by simpa [State.activeSupport, ha, hb] using hoverlap⟩

end ryo.Planar.BagState
namespace ryo.Planar.BagState
open scoped Classical

/-- A group representative's final support intersections are counted by the
other representatives and the unmerged active labels. -/
theorem State.group_rep_conflict_degree_le {n m : ℕ}
    {G : SimpleGraph (Fin n)} (Q : State G)
    (I : Finset (Fin m)) (y : Fin m → Fin n) (B : Finset (Fin n))
    (hactive : Q.active = I.image y ∪ B)
    (i : Fin m) (_hi : i ∈ I) (K : ℕ)
    (hcount :
      ((I.erase i).filter (fun j =>
        ¬Disjoint (Q.support (y i)) (Q.support (y j)))).card +
      (B.filter (fun b =>
        ¬Disjoint (Q.support (y i)) (Q.support b))).card ≤ K) :
    Q.supportConflict.degree (y i) ≤ K := by
  classical
  let U := (I.erase i).filter (fun j =>
    ¬Disjoint (Q.support (y i)) (Q.support (y j)))
  let V := B.filter (fun b =>
    ¬Disjoint (Q.support (y i)) (Q.support b))
  have hsub : Q.supportConflict.neighborFinset (y i) ⊆ U.image y ∪ V := by
    intro z hz
    have hadj := (Q.supportConflict.mem_neighborFinset (y i) z).mp hz
    change y i ≠ z ∧ y i ∈ Q.active ∧ z ∈ Q.active ∧
      ¬Disjoint (Q.support (y i)) (Q.support z) at hadj
    have hz' : z ∈ I.image y ∪ B := hactive ▸ hadj.2.2.1
    rcases Finset.mem_union.mp hz' with hj | hb
    · obtain ⟨j,hjI,hjz⟩ := Finset.mem_image.mp hj
      subst z
      apply Finset.mem_union_left
      apply Finset.mem_image.mpr
      have hji : j ≠ i := by
        intro h
        subst j
        exact hadj.1 rfl
      exact ⟨j, Finset.mem_filter.mpr
        ⟨Finset.mem_erase.mpr ⟨hji, hjI⟩, hadj.2.2.2⟩, rfl⟩
    · apply Finset.mem_union_right
      exact Finset.mem_filter.mpr ⟨hb, hadj.2.2.2⟩
  have hcard : Q.supportConflict.degree (y i) ≤ U.card + V.card := by
    calc
      Q.supportConflict.degree (y i) =
          (Q.supportConflict.neighborFinset (y i)).card := by
            rw [Q.supportConflict.card_neighborFinset_eq_degree]
      _ ≤ (U.image y ∪ V).card := Finset.card_le_card hsub
      _ ≤ (U.image y).card + V.card := Finset.card_union_le _ _
      _ ≤ U.card + V.card := Nat.add_le_add_right (Finset.card_image_le) _
  exact hcard.trans hcount
end ryo.Planar.BagState
namespace ryo.Planar.BagState
open scoped Classical

/-- The corresponding count for an unmerged active bag. -/
theorem State.unmerged_conflict_degree_le {n m : ℕ}
    {G : SimpleGraph (Fin n)} (Q : State G)
    (I : Finset (Fin m)) (y : Fin m → Fin n) (B : Finset (Fin n))
    (hactive : Q.active = I.image y ∪ B)
    (b : Fin n) (_hb : b ∈ B) (K : ℕ)
    (hcount :
      (I.filter (fun i =>
        ¬Disjoint (Q.support (y i)) (Q.support b))).card +
      ((B.erase b).filter (fun c =>
        ¬Disjoint (Q.support b) (Q.support c))).card ≤ K) :
    Q.supportConflict.degree b ≤ K := by
  classical
  let U := I.filter (fun i =>
    ¬Disjoint (Q.support (y i)) (Q.support b))
  let V := (B.erase b).filter (fun c =>
    ¬Disjoint (Q.support b) (Q.support c))
  have hsub : Q.supportConflict.neighborFinset b ⊆ U.image y ∪ V := by
    intro z hz
    have hadj := (Q.supportConflict.mem_neighborFinset b z).mp hz
    change b ≠ z ∧ b ∈ Q.active ∧ z ∈ Q.active ∧
      ¬Disjoint (Q.support b) (Q.support z) at hadj
    have hz' : z ∈ I.image y ∪ B := hactive ▸ hadj.2.2.1
    rcases Finset.mem_union.mp hz' with hj | hb
    · obtain ⟨j,hjI,hjz⟩ := Finset.mem_image.mp hj
      subst z
      apply Finset.mem_union_left
      apply Finset.mem_image.mpr
      refine ⟨j, Finset.mem_filter.mpr ⟨hjI, ?_⟩, rfl⟩
      intro hd
      exact hadj.2.2.2 hd.symm
    · apply Finset.mem_union_right
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_erase.mpr ⟨hadj.1.symm, hb⟩, hadj.2.2.2⟩
  have hcard : Q.supportConflict.degree b ≤ U.card + V.card := by
    calc
      Q.supportConflict.degree b = (Q.supportConflict.neighborFinset b).card := by
        rw [Q.supportConflict.card_neighborFinset_eq_degree]
      _ ≤ (U.image y ∪ V).card := Finset.card_le_card hsub
      _ ≤ (U.image y).card + V.card := Finset.card_union_le _ _
      _ ≤ U.card + V.card := Nat.add_le_add_right (Finset.card_image_le) _
  exact hcard.trans hcount
end ryo.Planar.BagState
namespace ryo.Planar.BagState
open scoped Classical

/-- Conditional post-round conflict-degree invariant for the actual state.
Inactive labels are isolated by the definition of `supportConflict`. -/
theorem State.supportConflict_degree_le_of_partition {n m : ℕ}
    {G : SimpleGraph (Fin n)} (Q : State G)
    (I : Finset (Fin m)) (y : Fin m → Fin n) (B : Finset (Fin n))
    (hactive : Q.active = I.image y ∪ B) (K : ℕ)
    (hgroups : ∀ i ∈ I,
      ((I.erase i).filter (fun j =>
        ¬Disjoint (Q.support (y i)) (Q.support (y j)))).card +
      (B.filter (fun b =>
        ¬Disjoint (Q.support (y i)) (Q.support b))).card ≤ K)
    (hunmerged : ∀ b ∈ B,
      (I.filter (fun i =>
        ¬Disjoint (Q.support (y i)) (Q.support b))).card +
      ((B.erase b).filter (fun c =>
        ¬Disjoint (Q.support b) (Q.support c))).card ≤ K) :
    ∀ x, Q.supportConflict.degree x ≤ K := by
  classical
  intro x
  by_cases hx : x ∈ Q.active
  · have hx' : x ∈ I.image y ∪ B := hactive ▸ hx
    rcases Finset.mem_union.mp hx' with hi | hb
    · obtain ⟨i,hiI,hix⟩ := Finset.mem_image.mp hi
      subst x
      exact Q.group_rep_conflict_degree_le I y B hactive i hiI K (hgroups i hiI)
    · exact Q.unmerged_conflict_degree_le I y B hactive x hb K (hunmerged x hb)
  · have hneigh : Q.supportConflict.neighborFinset x = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro z hz
      have hadj := (Q.supportConflict.mem_neighborFinset x z).mp hz
      exact hx hadj.2.1
    have hzero : Q.supportConflict.degree x = 0 := by
      rw [← Q.supportConflict.card_neighborFinset_eq_degree, hneigh]
      rfl
    simp [hzero]
end ryo.Planar.BagState
end Unit20
section Unit21
-- ryo.StableCorridors
open SimpleGraph
open scoped Classical
namespace ryo.StableCorridors

variable {W V Y L A : Type*} [Fintype V] [DecidableEq V]
  [DecidableEq A]

omit [DecidableEq V] in
theorem mem_corridor_iff (aux : SimpleGraph W) (support : W → Finset V)
    (r : ℕ) (x : W) (v : V) :
    v ∈ corridor aux support r x ↔
      v ∈ ryo.StableTargets.supportBall aux
        (fun z => (support z : Set V)) r x := by
  classical
  simp [corridor]

theorem bit_eq_of_walk (aux : SimpleGraph W) (bit : W → Bool)
    (hbit : ∀ a b, aux.Adj a b → bit a = bit b)
    {x z : W} (p : aux.Walk x z) : bit x = bit z := by
  induction p with
  | nil => rfl
  | @cons _ _ _ hab _ ih => exact (hbit _ _ hab).trans ih

theorem bit_eq_of_within (aux : SimpleGraph W) (bit : W → Bool)
    (hbit : ∀ a b, aux.Adj a b → bit a = bit b)
    (r : ℕ) (x z : W) (hxz : ryo.StableTargets.within aux r x z) :
    bit x = bit z := by
  obtain ⟨p, _⟩ := hxz
  exact bit_eq_of_walk aux bit hbit p

omit [DecidableEq V] in
/-- Every bag reached inside a source corridor keeps the source bit. Thus a
zero-bit corridor misses every one-bit target support when overlap is recorded
by an auxiliary edge. -/
theorem corridor_target_disjoint_of_bits
    (aux : SimpleGraph W) (support : W → Finset V) (bit : W → Bool)
    (hbit : ∀ a b, aux.Adj a b → bit a = bit b)
    (hconflict : ∀ z y : W, z ≠ y →
      (∃ v, v ∈ support z ∧ v ∈ support y) → aux.Adj z y)
    (r : ℕ) (x y : W) (hx : bit x = false) (hy : bit y = true) :
    Disjoint (corridor aux support r x) (support y) := by
  classical
  apply Finset.disjoint_left.mpr
  intro v hvx hvy
  obtain ⟨z, hxz, hvz⟩ := (mem_corridor_iff aux support r x v).mp hvx
  have hxbit := bit_eq_of_within aux bit hbit r x z hxz
  have hzbit : bit z = bit y := by
    by_cases hzy : z = y
    · exact congrArg bit hzy
    · exact hbit z y (hconflict z y hzy ⟨v, hvz, hvy⟩)
  have hxy := hxbit.trans hzbit
  rw [hx, hy] at hxy
  cases hxy

end ryo.StableCorridors
end Unit21
section Unit22
-- ryo.StateAuxiliary
open SimpleGraph
namespace ryo.Planar.BagState

theorem State.auxiliary_adj_active {n : ℕ} {G : SimpleGraph (Fin n)}
    (S : State G) {x y : Fin n} (hxy : S.auxiliary.Adj x y) :
    x ∈ S.active ∧ y ∈ S.active := by
  change S.supportConflict.Adj x y ∨ S.marked.Adj x y at hxy
  rcases hxy with hc | hm
  · exact ⟨hc.2.1, hc.2.2.1⟩
  · have hq := S.marks hm
    exact ⟨hq.2.1, hq.2.2.1⟩

theorem State.active_of_auxiliary_walk {n : ℕ}
    {G : SimpleGraph (Fin n)} (S : State G)
    {x z : Fin n} (hx : x ∈ S.active)
    (p : S.auxiliary.Walk x z) : z ∈ S.active := by
  induction p with
  | nil => exact hx
  | @cons _ _ _ h _ ih =>
      exact ih (S.auxiliary_adj_active h).2

theorem State.active_of_auxiliary_within {n : ℕ}
    {G : SimpleGraph (Fin n)} (S : State G)
    (r : ℕ) {x z : Fin n} (hx : x ∈ S.active)
    (hxz : ryo.StableTargets.within S.auxiliary r x z) :
    z ∈ S.active := by
  obtain ⟨p, _⟩ := hxz
  exact S.active_of_auxiliary_walk hx p

/-- Normalizing stale inactive supports does not change any auxiliary-ball
corridor around an active center. -/
theorem State.corridor_activeSupport_eq {n : ℕ}
    {G : SimpleGraph (Fin n)} (S : State G)
    (r : ℕ) (x : Fin n) (hx : x ∈ S.active) :
    ryo.StableCorridors.corridor S.auxiliary S.activeSupport r x =
      ryo.StableCorridors.corridor S.auxiliary S.support r x := by
  classical
  ext v
  simp only [ryo.StableCorridors.mem_corridor_iff,
    ryo.StableTargets.supportBall, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨z, hxz, hv⟩
    have hz := S.active_of_auxiliary_within r hx hxz
    rw [S.activeSupport_eq z hz] at hv
    exact ⟨z, hxz, hv⟩
  · rintro ⟨z, hxz, hv⟩
    have hz := S.active_of_auxiliary_within r hx hxz
    refine ⟨z, hxz, ?_⟩
    rw [S.activeSupport_eq z hz]
    exact hv

end ryo.Planar.BagState
end Unit22
section Unit23
-- ryo.CorridorConnected
open SimpleGraph
namespace ryo.CorridorConnected

variable {W V : Type*}

/-- Support vertices seen along a particular auxiliary walk. -/
def walkPatch (A : SimpleGraph W) (support : W → Set V) :
    {x y : W} → A.Walk x y → Set V
  | x, _, .nil => support x
  | x, _, .cons _ p => support x ∪ walkPatch A support p

theorem support_start_subset (A : SimpleGraph W) (support : W → Set V)
    {x y : W} (p : A.Walk x y) : support x ⊆ walkPatch A support p := by
  cases p with
  | nil => exact Set.Subset.rfl
  | cons _ _ => exact Set.subset_union_left

theorem support_end_subset (A : SimpleGraph W) (support : W → Set V)
    {x y : W} (p : A.Walk x y) : support y ⊆ walkPatch A support p := by
  induction p with
  | nil => exact Set.Subset.rfl
  | cons _ p ih => exact ih.trans Set.subset_union_right

/-- Each auxiliary edge is realized by overlap or an original edge. -/
def EdgeRealized (A : SimpleGraph W) (G : SimpleGraph V)
    (support : W → Set V) : Prop :=
  ∀ x y, A.Adj x y →
    (support x ∩ support y).Nonempty ∨
      ∃ u ∈ support x, ∃ v ∈ support y, G.Adj u v

theorem connected_union_of_realized (G : SimpleGraph V)
    {s t : Set V} (hs : (G.induce s).Connected)
    (ht : (G.induce t).Connected)
    (h : (s ∩ t).Nonempty ∨ ∃ u ∈ s, ∃ v ∈ t, G.Adj u v) :
    (G.induce (s ∪ t)).Connected := by
  rcases h with hoverlap | ⟨u, hu, v, hv, huv⟩
  · exact G.induce_union_connected hs.preconnected ht.preconnected hoverlap
  · exact G.connected_induce_union hs.preconnected ht.preconnected hu hv huv

theorem walkPatch_connected (A : SimpleGraph W) (G : SimpleGraph V)
    (support : W → Set V) (active : W → Prop)
    (hconn : ∀ x, active x → (G.induce (support x)).Connected)
    (hclosed : ∀ x y, A.Adj x y → active y)
    (hreal : EdgeRealized A G support)
    {x y : W} (p : A.Walk x y) (hx : active x) :
    (G.induce (walkPatch A support p)).Connected := by
  induction p with
  | nil => exact hconn _ hx
  | @cons x z y hxz p ih =>
      apply connected_union_of_realized G (hconn x hx) (ih (hclosed x z hxz))
      rcases hreal x z hxz with hov | ⟨u, hu, v, hv, huv⟩
      · left
        obtain ⟨v, hvx, hvz⟩ := hov
        exact ⟨v, hvx, support_start_subset A support p hvz⟩
      · right
        exact ⟨u, hu, v, support_start_subset A support p hv, huv⟩

theorem walkPatch_subset_supportBall (A : SimpleGraph W)
    (support : W → Set V) {x y : W} (p : A.Walk x y) :
    walkPatch A support p ⊆
      ryo.StableTargets.supportBall A support p.length x := by
  induction p with
  | nil =>
      intro v hv
      exact ⟨_, ryo.StableTargets.within_refl A _, hv⟩
  | @cons x z y hxz p ih =>
      intro v hv
      rcases hv with hvx | hvp
      · exact ⟨x, ryo.StableTargets.within_mono
          (ryo.StableTargets.within_refl A x) (Nat.zero_le _), hvx⟩
      · obtain ⟨w, hzw, hvw⟩ := ih hvp
        refine ⟨w, ?_, hvw⟩
        have hxw := ryo.StableTargets.within_add
          (ryo.StableTargets.within_adj hxz) hzw
        simpa [SimpleGraph.Walk.length_cons, Nat.add_comm] using hxw

/-- Every auxiliary ball of connected supports is connected whenever its
auxiliary edges are realized by support overlap or original graph edges. -/
theorem supportBall_connected (A : SimpleGraph W) (G : SimpleGraph V)
    (support : W → Set V) (active : W → Prop)
    (hconn : ∀ z, active z → (G.induce (support z)).Connected)
    (hclosed : ∀ z z', A.Adj z z' → active z')
    (hreal : EdgeRealized A G support)
    (r : ℕ) (x : W) (hx : active x) :
    (G.induce (ryo.StableTargets.supportBall A support r x)).Connected := by
  obtain ⟨u, hu⟩ := (hconn x hx).nonempty
  apply G.induce_connected_of_patches u
    (show u ∈ ryo.StableTargets.supportBall A support r x from
      ⟨x, ryo.StableTargets.within_mono
        (ryo.StableTargets.within_refl A x) (Nat.zero_le r), hu⟩)
  intro v hv
  obtain ⟨z, ⟨p, hp⟩, hvz⟩ := hv
  let patch := walkPatch A support p
  have hsubset : patch ⊆ ryo.StableTargets.supportBall A support r x := by
    intro w hw
    obtain ⟨q, hq, hwq⟩ := walkPatch_subset_supportBall A support p hw
    exact ⟨q, ryo.StableTargets.within_mono hq hp, hwq⟩
  have hupatch : u ∈ patch := support_start_subset A support p hu
  have hvpatch : v ∈ patch := support_end_subset A support p hvz
  exact ⟨patch, hsubset, hupatch, hvpatch,
    (walkPatch_connected A G support active hconn hclosed hreal p hx).preconnected _ _⟩

end ryo.CorridorConnected

namespace ryo.Planar.BagState

/-- Conflict edges overlap in the original graph, and marked quotient edges
have an original surviving edge between their bags. -/
theorem State.auxiliary_edge_realized {n : ℕ}
    {G : SimpleGraph (Fin n)} (S : State G) :
    ryo.CorridorConnected.EdgeRealized S.auxiliary G
      (fun x => (S.support x : Set (Fin n))) := by
  intro x y hxy
  change S.supportConflict.Adj x y ∨ S.marked.Adj x y at hxy
  rcases hxy with hc | hm
  · left
    obtain ⟨v, hv⟩ := Finset.not_disjoint_iff_nonempty_inter.mp hc.2.2.2
    obtain ⟨hvx, hvy⟩ := Finset.mem_inter.mp hv
    exact ⟨v, hvx, hvy⟩
  · right
    have hq := S.marks hm
    obtain ⟨_, hx, hy, u, hu, v, hv, huv⟩ := hq
    exact ⟨u, S.contained x hx hu, v, S.contained y hy hv, S.surviving huv⟩

/-- The actual auxiliary-ball corridor around an active bag is connected in
the original graph. No connectedness is required of stale inactive supports. -/
theorem State.auxiliary_corridor_connected {n : ℕ}
    {G : SimpleGraph (Fin n)} (S : State G)
    (r : ℕ) (x : Fin n) (hx : x ∈ S.active) :
    (G.induce ((ryo.StableCorridors.corridor S.auxiliary S.support r x :
      Finset (Fin n)) : Set (Fin n))).Connected := by
  have hset : ((ryo.StableCorridors.corridor S.auxiliary S.support r x :
      Finset (Fin n)) : Set (Fin n)) =
      ryo.StableTargets.supportBall S.auxiliary
        (fun z => (S.support z : Set (Fin n))) r x := by
    ext v
    exact ryo.StableCorridors.mem_corridor_iff _ _ _ _ _
  rw [hset]
  exact ryo.CorridorConnected.supportBall_connected S.auxiliary G
    (fun z => (S.support z : Set (Fin n))) (fun z => z ∈ S.active)
    (fun z hz => S.connected z hz)
    (fun z z' h => (S.auxiliary_adj_active h).2)
    S.auxiliary_edge_realized r x hx

/-- A quotient target visible from the auxiliary ball has a surviving
original edge from the actual corridor to the target support. -/
theorem State.corridor_quotient_bridge {n : ℕ}
    {G : SimpleGraph (Fin n)} (S : State G)
    (r : ℕ) (x y : Fin n)
    (hy : y ∈ ryo.StableTargets.targets S.auxiliary
      (fun z t => (quotient S.H S.active S.bag).Adj z t) r x) :
    ∃ u ∈ ryo.StableCorridors.corridor S.auxiliary S.support r x,
      ∃ v ∈ S.support y, G.Adj u v := by
  obtain ⟨z, hxz, hz⟩ := hy
  obtain ⟨_, hzactive, hyactive, u, hu, v, hv, huv⟩ := hz
  refine ⟨u, ?_, v, S.contained y hyactive hv, S.surviving huv⟩
  apply (ryo.StableCorridors.mem_corridor_iff _ _ _ _ _).2
  exact ⟨z, hxz, S.contained z hzactive hu⟩

/-- Actual source corridors and all targets in their common target set form
a connected support. This uses quotient reachability, rather than assuming
connector edges separately. -/
theorem State.group_corridors_connected {n : ℕ}
    {G : SimpleGraph (Fin n)} (S : State G) (r : ℕ)
    (centers targets : Finset (Fin n))
    (hc : centers.Nonempty) (ht : targets.Nonempty)
    (hca : centers ⊆ S.active) (hta : targets ⊆ S.active)
    (hreach : ∀ x ∈ centers, ∀ y ∈ targets,
      y ∈ ryo.StableTargets.targets S.auxiliary
        (fun z t => (quotient S.H S.active S.bag).Adj z t) r x) :
    (G.induce (((centers.biUnion
      (ryo.StableCorridors.corridor S.auxiliary S.support r)) ∪
      targets.biUnion S.support : Finset (Fin n)) : Set (Fin n))).Connected := by
  classical
  let C := ryo.StableCorridors.corridor S.auxiliary S.support r
  let T := S.support
  let U := centers.biUnion C ∪ targets.biUnion T
  have hC : ∀ x ∈ centers, (G.induce (C x : Set (Fin n))).Connected := by
    intro x hx
    exact S.auxiliary_corridor_connected r x (hca hx)
  have hT : ∀ y ∈ targets, (G.induce (T y : Set (Fin n))).Connected := by
    intro y hy
    exact S.connected y (hta hy)
  have hbridge : ∀ x ∈ centers, ∀ y ∈ targets,
      ∃ u ∈ C x, ∃ v ∈ T y, G.Adj u v := by
    intro x hx y hy
    exact S.corridor_quotient_bridge r x y (hreach x hx y hy)
  obtain ⟨x₀, hx₀⟩ := hc
  obtain ⟨y₀, hy₀⟩ := ht
  have hbase : (G.induce ((C x₀ ∪ T y₀ : Finset (Fin n)) : Set (Fin n))).Connected := by
    have heq : ((C x₀ ∪ T y₀ : Finset (Fin n)) : Set (Fin n)) =
        (C x₀ : Set (Fin n)) ∪ (T y₀ : Set (Fin n)) := by
      ext v; simp
    rw [heq]
    exact ryo.CorridorConnected.connected_union_of_realized G
      (hC x₀ hx₀) (hT y₀ hy₀) (Or.inr (hbridge x₀ hx₀ y₀ hy₀))
  obtain ⟨u, hu⟩ := hbase.nonempty
  have huU : u ∈ U := by
    rcases Finset.mem_union.mp hu with h | h
    · exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨x₀, hx₀, h⟩)
    · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨y₀, hy₀, h⟩)
  apply G.induce_connected_of_patches u huU
  intro v hv
  rcases Finset.mem_union.mp hv with hvC | hvT
  · obtain ⟨x, hx, hvx⟩ := Finset.mem_biUnion.mp hvC
    let patch := (C x₀ ∪ T y₀) ∪ C x
    have hpatch : (G.induce (patch : Set (Fin n))).Connected := by
      obtain ⟨a, ha, b, hb, hab⟩ := hbridge x hx y₀ hy₀
      have heq : (patch : Set (Fin n)) =
          ((C x₀ ∪ T y₀ : Finset (Fin n)) : Set (Fin n)) ∪ (C x : Set (Fin n)) := by
        ext v; simp [patch, or_assoc]
      rw [heq]
      exact ryo.CorridorConnected.connected_union_of_realized G hbase (hC x hx)
        (Or.inr ⟨b, Finset.mem_union_right _ hb, a, ha, hab.symm⟩)
    refine ⟨(patch : Set (Fin n)), ?_, ?_, ?_, hpatch.preconnected _ _⟩
    · intro w hw
      rcases Finset.mem_union.mp hw with hwbase | hwx
      · rcases Finset.mem_union.mp hwbase with hwx₀ | hwy₀
        · exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨x₀, hx₀, hwx₀⟩)
        · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨y₀, hy₀, hwy₀⟩)
      · exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨x, hx, hwx⟩)
    · exact Finset.mem_union_left _ hu
    · exact Finset.mem_union_right _ hvx
  · obtain ⟨y, hy, hvy⟩ := Finset.mem_biUnion.mp hvT
    let patch := (C x₀ ∪ T y₀) ∪ T y
    have hpatch : (G.induce (patch : Set (Fin n))).Connected := by
      obtain ⟨a, ha, b, hb, hab⟩ := hbridge x₀ hx₀ y hy
      have heq : (patch : Set (Fin n)) =
          ((C x₀ ∪ T y₀ : Finset (Fin n)) : Set (Fin n)) ∪ (T y : Set (Fin n)) := by
        ext v; simp [patch, or_assoc]
      rw [heq]
      exact ryo.CorridorConnected.connected_union_of_realized G hbase (hT y hy)
        (Or.inr ⟨a, Finset.mem_union_left _ ha, b, hb, hab⟩)
    refine ⟨(patch : Set (Fin n)), ?_, ?_, ?_, hpatch.preconnected _ _⟩
    · intro w hw
      rcases Finset.mem_union.mp hw with hwbase | hwy
      · rcases Finset.mem_union.mp hwbase with hwx₀ | hwy₀
        · exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨x₀, hx₀, hwx₀⟩)
        · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨y₀, hy₀, hwy₀⟩)
      · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨y, hy, hwy⟩)
    · exact Finset.mem_union_left _ hu
    · exact Finset.mem_union_right _ hvy

end ryo.Planar.BagState
end Unit23
section Unit24
-- ryo.BagSupport
open SimpleGraph
open scoped Classical
namespace ryo.Planar.BagState

/-- Enlarging a support by original-graph vertices does not add those vertices
to the active bag. This permits a later source merge to use target supports
as connectivity witnesses while keeping the target bags separate. -/
noncomputable def State.extendSupport {n : ℕ} {G : SimpleGraph (Fin n)}
    (S : State G) (y : Fin n) (hy : y ∈ S.active)
    (T : Finset (Fin n)) (hsub : S.support y ⊆ T)
    (hconn : (G.induce (T : Set (Fin n))).Connected) : State G where
  active := S.active
  bag := S.bag
  support := Function.update S.support y T
  H := S.H
  marked := S.marked
  surviving := S.surviving
  edge_covered := S.edge_covered
  nonempty := S.nonempty
  disjoint := S.disjoint
  contained := by
    intro x hx
    by_cases hxy : x = y
    · subst x
      simpa using (S.contained y hy).trans hsub
    · simpa [Function.update_of_ne hxy] using S.contained x hx
  connected := by
    intro x hx
    by_cases hxy : x = y
    · subst x
      rw [show Function.update S.support y T y = T by simp]
      exact hconn
    · rw [show Function.update S.support y T x = S.support x by
        exact Function.update_of_ne hxy T S.support]
      exact S.connected x hx
  marks := S.marks

end ryo.Planar.BagState
end Unit24
section Unit25
-- ryo.BagMerge
open SimpleGraph
open scoped Classical BigOperators
namespace ryo.Planar.BagState

noncomputable def State.mergeSources {n : ℕ} {G : SimpleGraph (Fin n)}
    (S : State G) (U : Finset (Fin n)) (y : Fin n)
    (hU : U ⊆ S.active) (hy : y ∈ S.active) (hyU : y ∉ U)
    (hconn : (G.induce
      ((S.support y ∪ U.biUnion S.support : Finset (Fin n)) : Set (Fin n))).Connected) :
    State G := by
  let B : Fin n → Finset (Fin n) :=
    Function.update S.bag y (S.bag y ∪ U.biUnion S.bag)
  let T : Fin n → Finset (Fin n) :=
    Function.update S.support y (S.support y ∪ U.biUnion S.support)
  let bad : Set (Sym2 (Fin n)) :=
    {e | ∃ x ∈ U, e ∈ S.marked.incidenceSet x}
  have hBy : B y = S.bag y ∪ U.biUnion S.bag := by simp [B]
  have hTy : T y = S.support y ∪ U.biUnion S.support := by simp [T]
  have hBo : ∀ z, z ≠ y → B z = S.bag z := by
    intro z hz; simp [B, Function.update_of_ne hz]
  have hTo : ∀ z, z ≠ y → T z = S.support z := by
    intro z hz; simp [T, Function.update_of_ne hz]
  have hBsub : ∀ z, S.bag z ⊆ B z := by
    intro z
    by_cases hzy : z = y
    · subst z; rw [hBy]; exact Finset.subset_union_left
    · rw [hBo z hzy]
  have hcover : ∀ v, v ∈ S.active.biUnion S.bag →
      v ∈ (S.active \ U).biUnion B := by
    intro v hv
    obtain ⟨z, hz, hvz⟩ := Finset.mem_biUnion.mp hv
    by_cases hzU : z ∈ U
    · apply Finset.mem_biUnion.mpr
      refine ⟨y, Finset.mem_sdiff.mpr ⟨hy, hyU⟩, ?_⟩
      rw [hBy]
      exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨z, hzU, hvz⟩)
    · exact Finset.mem_biUnion.mpr
        ⟨z, Finset.mem_sdiff.mpr ⟨hz, hzU⟩, hBsub z hvz⟩
  refine {
    active := S.active \ U
    bag := B
    support := T
    H := S.H
    marked := S.marked.deleteEdges bad
    surviving := S.surviving
    edge_covered := ?_
    nonempty := ?_
    disjoint := ?_
    contained := ?_
    connected := ?_
    marks := ?_ }
  · intro u v huv
    obtain ⟨hu,hv⟩ := S.edge_covered u v huv
    exact ⟨hcover u hu, hcover v hv⟩
  · intro z hz
    exact (S.nonempty z (Finset.mem_sdiff.mp hz).1).mono (hBsub z)
  · intro z hz w hw hzw
    have hzOld := (Finset.mem_sdiff.mp hz).1
    have hwOld := (Finset.mem_sdiff.mp hw).1
    have hzU := (Finset.mem_sdiff.mp hz).2
    have hwU := (Finset.mem_sdiff.mp hw).2
    apply Finset.disjoint_left.mpr
    intro u huz huw
    by_cases hzy : z = y
    · subst z
      rw [hBy] at huz
      have hwy : w ≠ y := fun h => hzw h.symm
      rw [hBo w hwy] at huw
      rcases Finset.mem_union.mp huz with huy | huU
      · exact (Finset.disjoint_left.mp (S.disjoint y hy w hwOld hzw)) huy huw
      · obtain ⟨q, hqU, huq⟩ := Finset.mem_biUnion.mp huU
        have hqw : q = w := S.bag_unique (hU hqU) hwOld huq huw
        exact hwU (hqw ▸ hqU)
    · by_cases hwy : w = y
      · subst w
        rw [hBo z hzy] at huz
        rw [hBy] at huw
        rcases Finset.mem_union.mp huw with huy | huU
        · exact (Finset.disjoint_left.mp (S.disjoint z hzOld y hy hzw)) huz huy
        · obtain ⟨q, hqU, huq⟩ := Finset.mem_biUnion.mp huU
          have hqz : q = z := S.bag_unique (hU hqU) hzOld huq huz
          exact hzU (hqz ▸ hqU)
      · rw [hBo z hzy] at huz
        rw [hBo w hwy] at huw
        exact (Finset.disjoint_left.mp (S.disjoint z hzOld w hwOld hzw)) huz huw
  · intro z hz
    have hzOld := (Finset.mem_sdiff.mp hz).1
    by_cases hzy : z = y
    · subst z
      rw [hBy, hTy]
      intro v hv
      rcases Finset.mem_union.mp hv with hv | hv
      · exact Finset.mem_union_left _ (S.contained y hy hv)
      · obtain ⟨q, hqU, hvq⟩ := Finset.mem_biUnion.mp hv
        exact Finset.mem_union_right _
          (Finset.mem_biUnion.mpr ⟨q, hqU, S.contained q (hU hqU) hvq⟩)
    · rw [hBo z hzy, hTo z hzy]
      exact S.contained z hzOld
  · intro z hz
    have hzOld := (Finset.mem_sdiff.mp hz).1
    by_cases hzy : z = y
    · subst z; rw [hTy]; exact hconn
    · rw [hTo z hzy]; exact S.connected z hzOld
  · intro z w hmark
    have hparts := SimpleGraph.deleteEdges_adj.mp hmark
    have hzU : z ∉ U := by
      intro hzU
      exact hparts.2 ⟨z, hzU, (S.marked.mem_incidenceSet z w).mpr hparts.1⟩
    have hwU : w ∉ U := by
      intro hwU
      exact hparts.2 ⟨w, hwU, (S.marked.mk'_mem_incidenceSet_iff).mpr
        ⟨hparts.1, Or.inr rfl⟩⟩
    obtain ⟨hzw, hz, hw, u, hu, v, hv, huv⟩ := S.marks hparts.1
    exact ⟨hzw, Finset.mem_sdiff.mpr ⟨hz,hzU⟩,
      Finset.mem_sdiff.mpr ⟨hw,hwU⟩, u, hBsub z hu, v, hBsub w hv, huv⟩

end ryo.Planar.BagState
end Unit25
section Unit26
-- ryo.BagGroup
open SimpleGraph
open scoped Classical BigOperators
namespace ryo.Planar.BagState

noncomputable def groupSources {n : ℕ} {G : SimpleGraph (Fin n)}
    (S : State G) (U : Finset (Fin n)) (y : Fin n)
    (hU : U ⊆ S.active) (hy : y ∈ S.active) (hyU : y ∉ U)
    (T : Finset (Fin n)) (hbase : S.support y ⊆ T)
    (hTconn : (G.induce (T : Set (Fin n))).Connected)
    (hFinalConn : (G.induce
      ((T ∪ U.biUnion S.support : Finset (Fin n)) : Set (Fin n))).Connected) :
    State G := by
  let S' := S.extendSupport y hy T hbase hTconn
  have hTy : S'.support y = T := by simp [S', State.extendSupport]
  have hUeq : U.biUnion S'.support = U.biUnion S.support := by
    ext v
    constructor
    · intro hv
      obtain ⟨q, hqU, hvq⟩ := Finset.mem_biUnion.mp hv
      have hqy : q ≠ y := by intro h; exact hyU (h ▸ hqU)
      apply Finset.mem_biUnion.mpr
      refine ⟨q, hqU, ?_⟩
      simpa [S', State.extendSupport, Function.update_of_ne hqy] using hvq
    · intro hv
      obtain ⟨q, hqU, hvq⟩ := Finset.mem_biUnion.mp hv
      have hqy : q ≠ y := by intro h; exact hyU (h ▸ hqU)
      apply Finset.mem_biUnion.mpr
      refine ⟨q, hqU, ?_⟩
      simpa [S', State.extendSupport, Function.update_of_ne hqy] using hvq
  have hconn' : (G.induce
      ((S'.support y ∪ U.biUnion S'.support : Finset (Fin n)) : Set (Fin n))).Connected := by
    rw [hTy, hUeq]
    exact hFinalConn
  exact S'.mergeSources U y hU hy hyU hconn'

theorem groupSources_target_unchanged {n : ℕ} {G : SimpleGraph (Fin n)}
    (S : State G) (U : Finset (Fin n)) (y : Fin n)
    (hU : U ⊆ S.active) (hy : y ∈ S.active) (hyU : y ∉ U)
    (T : Finset (Fin n)) (hbase : S.support y ⊆ T)
    (hTconn : (G.induce (T : Set (Fin n))).Connected)
    (hFinalConn : (G.induce
      ((T ∪ U.biUnion S.support : Finset (Fin n)) : Set (Fin n))).Connected)
    (t : Fin n) (ht : t ∈ S.active) (htU : t ∉ U) (hty : t ≠ y) :
    let S' := groupSources S U y hU hy hyU T hbase hTconn hFinalConn
    t ∈ S'.active ∧ S'.bag t = S.bag t ∧
      S'.support t = S.support t ∧ S'.mass t = S.mass t := by
  dsimp
  constructor
  · change t ∈ S.active \ U
    exact Finset.mem_sdiff.mpr ⟨ht, htU⟩
  constructor
  · change Function.update S.bag y (S.bag y ∪ U.biUnion S.bag) t = S.bag t
    rw [Function.update_of_ne hty]
  constructor
  · change Function.update (Function.update S.support y T) y
        ((Function.update S.support y T) y ∪
          U.biUnion (Function.update S.support y T)) t = S.support t
    rw [Function.update_of_ne hty, Function.update_of_ne hty]
  · change (Function.update S.bag y (S.bag y ∪ U.biUnion S.bag) t).sum
      (fun v => 1 + G.degree v) = (S.bag t).sum (fun v => 1 + G.degree v)
    rw [Function.update_of_ne hty]

theorem groupSources_bag_rep {n : ℕ} {G : SimpleGraph (Fin n)}
    (S : State G) (U : Finset (Fin n)) (y : Fin n)
    (hU : U ⊆ S.active) (hy : y ∈ S.active) (hyU : y ∉ U)
    (T : Finset (Fin n)) (hbase : S.support y ⊆ T)
    (hTconn : (G.induce (T : Set (Fin n))).Connected)
    (hFinalConn : (G.induce
      ((T ∪ U.biUnion S.support : Finset (Fin n)) : Set (Fin n))).Connected) :
    (groupSources S U y hU hy hyU T hbase hTconn hFinalConn).bag y =
      S.bag y ∪ U.biUnion S.bag := by
  change Function.update S.bag y (S.bag y ∪ U.biUnion S.bag) y = _
  rw [Function.update_self]

theorem groupSources_support_rep {n : ℕ} {G : SimpleGraph (Fin n)}
    (S : State G) (U : Finset (Fin n)) (y : Fin n)
    (hU : U ⊆ S.active) (hy : y ∈ S.active) (hyU : y ∉ U)
    (T : Finset (Fin n)) (hbase : S.support y ⊆ T)
    (hTconn : (G.induce (T : Set (Fin n))).Connected)
    (hFinalConn : (G.induce
      ((T ∪ U.biUnion S.support : Finset (Fin n)) : Set (Fin n))).Connected) :
    (groupSources S U y hU hy hyU T hbase hTconn hFinalConn).support y =
      T ∪ U.biUnion S.support := by
  have hU : U.biUnion (Function.update S.support y T) = U.biUnion S.support := by
    apply Finset.biUnion_congr rfl
    intro x hx
    have hxy : x ≠ y := by
      intro h
      exact hyU (h ▸ hx)
    exact Function.update_of_ne hxy T S.support
  change Function.update (Function.update S.support y T) y
      ((Function.update S.support y T) y ∪
        U.biUnion (Function.update S.support y T)) y = _
  rw [Function.update_self, Function.update_self, hU]

end ryo.Planar.BagState
end Unit26
section Unit29
-- ryo.MarkedPushforward
open SimpleGraph
open scoped Classical
namespace ryo.Planar.BagState.MarkedPushforward
open ryo.Planar.BagState

noncomputable def rep {n : ℕ} (U : Finset (Fin n)) (y p : Fin n) : Fin n :=
  if p ∈ U then y else p

noncomputable def pushMarked {n : ℕ} (M : SimpleGraph (Fin n))
    (r : Fin n → Fin n) : SimpleGraph (Fin n) where
  Adj a b := a ≠ b ∧ ∃ p q, M.Adj p q ∧ r p = a ∧ r q = b
  symm := ⟨by
    intro a b h
    obtain ⟨hne,p,q,hpq,hpa,hqb⟩ := h
    exact ⟨hne.symm,q,p,hpq.symm,hqb,hpa⟩⟩
  loopless := ⟨by intro a h; exact h.1 rfl⟩

theorem pushMarked_id {n : ℕ} (M : SimpleGraph (Fin n)) :
    pushMarked M id = M := by
  ext a b
  constructor
  · rintro ⟨_, p, q, hpq, rfl, rfl⟩
    exact hpq
  · intro hab
    exact ⟨M.ne_of_adj hab, a, b, hab, rfl, rfl⟩

theorem pushMarked_comp {n : ℕ} (M : SimpleGraph (Fin n))
    (r s : Fin n → Fin n) :
    pushMarked (pushMarked M r) s = pushMarked M (s ∘ r) := by
  ext a b
  constructor
  · rintro ⟨hne, p, q, ⟨_, u, v, huv, hup, hvq⟩, hpa, hqb⟩
    refine ⟨hne, u, v, huv, ?_, ?_⟩
    · change s (r u) = a
      rw [hup, hpa]
    · change s (r v) = b
      rw [hvq, hqb]
  · rintro ⟨hne, u, v, huv, hpa, hqb⟩
    have hrv : r u ≠ r v := by
      intro he
      apply hne
      change s (r u) = a at hpa
      change s (r v) = b at hqb
      rw [he] at hpa
      exact hpa.symm.trans hqb
    refine ⟨hne, r u, r v, ⟨hrv, u, v, huv, rfl, rfl⟩, ?_, ?_⟩
    · exact hpa
    · exact hqb

theorem pushMarked_le_quotient {n : ℕ} {G : SimpleGraph (Fin n)}
    (Sold Snew : State G) (r : Fin n → Fin n)
    (hH : Snew.H = Sold.H)
    (hactive : ∀ p ∈ Sold.active, r p ∈ Snew.active)
    (hbag : ∀ p ∈ Sold.active, Sold.bag p ⊆ Snew.bag (r p)) :
    pushMarked Sold.marked r ≤ quotient Snew.H Snew.active Snew.bag := by
  intro a b hab
  obtain ⟨hne,p,q,hpq,hpa,hqb⟩ := hab
  obtain ⟨_,hp,hq,u,hu,v,hv,huv⟩ := Sold.marks hpq
  subst a
  subst b
  refine ⟨hne, hactive p hp, hactive q hq,
    u, hbag p hp hu, v, hbag q hq hv, ?_⟩
  rw [hH]
  exact huv

noncomputable def groupSourcesWithMarks {n : ℕ} {G : SimpleGraph (Fin n)}
    (S : State G) (U : Finset (Fin n)) (y : Fin n)
    (hU : U ⊆ S.active) (hy : y ∈ S.active) (hyU : y ∉ U)
    (T : Finset (Fin n)) (hbase : S.support y ⊆ T)
    (hTconn : (G.induce (T : Set (Fin n))).Connected)
    (hFinalConn : (G.induce
      ((T ∪ U.biUnion S.support : Finset (Fin n)) : Set (Fin n))).Connected) :
    State G := by
  let Snew := groupSources S U y hU hy hyU T hbase hTconn hFinalConn
  let r := rep U y
  have hH : Snew.H = S.H := rfl
  have hactive : ∀ p ∈ S.active, r p ∈ Snew.active := by
    intro p hp
    by_cases hpU : p ∈ U
    · have hr : r p = y := by simp [r, rep, hpU]
      rw [hr]
      change y ∈ S.active \ U
      exact Finset.mem_sdiff.mpr ⟨hy, hyU⟩
    · have hr : r p = p := by simp [r, rep, hpU]
      rw [hr]
      change p ∈ S.active \ U
      exact Finset.mem_sdiff.mpr ⟨hp, hpU⟩
  have hbag : ∀ p ∈ S.active, S.bag p ⊆ Snew.bag (r p) := by
    intro p hp
    by_cases hpU : p ∈ U
    · have hr : r p = y := by simp [r, rep, hpU]
      rw [hr]
      have hbagY := groupSources_bag_rep S U y hU hy hyU T hbase hTconn hFinalConn
      change Snew.bag y = S.bag y ∪ U.biUnion S.bag at hbagY
      rw [hbagY]
      exact (Finset.subset_biUnion_of_mem _ hpU).trans Finset.subset_union_right
    · have hr : r p = p := by simp [r, rep, hpU]
      rw [hr]
      by_cases hpy : p = y
      · subst p
        have hbagY := groupSources_bag_rep S U y hU hy hyU T hbase hTconn hFinalConn
        change Snew.bag y = S.bag y ∪ U.biUnion S.bag at hbagY
        rw [hbagY]
        exact Finset.subset_union_left
      · have hkeep := groupSources_target_unchanged S U y hU hy hyU T hbase
          hTconn hFinalConn p hp hpU hpy
        have hEq : Snew.bag p = S.bag p := hkeep.2.1
        rw [hEq]
  exact { Snew with
    marked := pushMarked S.marked r
    marks := pushMarked_le_quotient S Snew r hH hactive hbag }

theorem groupSourcesWithMarks_preserves_mark {n : ℕ} {G : SimpleGraph (Fin n)}
    (S : State G) (U : Finset (Fin n)) (y : Fin n)
    (hU : U ⊆ S.active) (hy : y ∈ S.active) (hyU : y ∉ U)
    (T : Finset (Fin n)) (hbase : S.support y ⊆ T)
    (hTconn : (G.induce (T : Set (Fin n))).Connected)
    (hFinalConn : (G.induce
      ((T ∪ U.biUnion S.support : Finset (Fin n)) : Set (Fin n))).Connected)
    {p q : Fin n} (hpq : S.marked.Adj p q)
    (hne : rep U y p ≠ rep U y q) :
    (groupSourcesWithMarks S U y hU hy hyU T hbase hTconn hFinalConn).marked.Adj
      (rep U y p) (rep U y q) := by
  change (pushMarked S.marked (rep U y)).Adj (rep U y p) (rep U y q)
  exact ⟨hne,p,q,hpq,rfl,rfl⟩

end ryo.Planar.BagState.MarkedPushforward
end Unit29
section Unit30
-- ryo.FamilyGroup
open SimpleGraph
open scoped Classical BigOperators
namespace ryo.Planar.BagState.FamilyGroup
open ryo.Planar.BagState
open ryo.Planar.BagState.MarkedPushforward

variable {n m : ℕ} {G : SimpleGraph (Fin n)}

def carrier (y : Fin m → Fin n) (U : Fin m → Finset (Fin n)) (i : Fin m) :
    Finset (Fin n) := insert (y i) (U i)

theorem simultaneous_groups
    (S : State G) (I : Finset (Fin m))
    (y : Fin m → Fin n) (U : Fin m → Finset (Fin n))
    (T : Fin m → Finset (Fin n))
    (hpair : ∀ i ∈ I, ∀ j ∈ I, i ≠ j →
      Disjoint (carrier y U i) (carrier y U j))
    (hdata : ∀ i ∈ I,
      carrier y U i ⊆ S.active ∧ y i ∉ U i ∧
      S.support (y i) ⊆ T i ∧
      (G.induce (T i : Set (Fin n))).Connected ∧
      (G.induce ((T i ∪ (U i).biUnion S.support : Finset (Fin n)) : Set (Fin n))).Connected) :
    ∃ (Q : State G) (r : Fin n → Fin n),
      Q.H = S.H ∧
      Q.active = S.active \ I.biUnion U ∧
      (∀ x ∈ S.active, x ∉ I.biUnion (carrier y U) →
        x ∈ Q.active ∧ Q.bag x = S.bag x ∧ Q.support x = S.support x) ∧
      (∀ i ∈ I, y i ∈ Q.active ∧
        Q.bag (y i) = S.bag (y i) ∪ (U i).biUnion S.bag) ∧
      (∀ i ∈ I, Q.support (y i) = T i ∪ (U i).biUnion S.support) ∧
      (∀ p, p ∉ I.biUnion (carrier y U) → r p = p) ∧
      (∀ i ∈ I, ∀ p ∈ carrier y U i, r p = y i) ∧
      (∀ p q, S.marked.Adj p q → r p ≠ r q → Q.marked.Adj (r p) (r q)) ∧
      Q.marked = pushMarked S.marked r := by
  have hfar : ∀ i ∈ I, ∀ J : Finset (Fin m), J ⊆ I → i ∉ J →
      Disjoint (carrier y U i) (J.biUnion (carrier y U)) := by
    intro i hi J hJI hiJ
    apply Finset.disjoint_left.mpr
    intro x hxi hxJ
    obtain ⟨j, hjJ, hxj⟩ := Finset.mem_biUnion.mp hxJ
    have hij : i ≠ j := by intro he; exact hiJ (he ▸ hjJ)
    exact (Finset.disjoint_left.mp (hpair i hi j (hJI hjJ) hij)) hxi hxj
  have hind : ∀ J : Finset (Fin m), J ⊆ I →
      ∃ (Q : State G) (r : Fin n → Fin n),
        Q.H = S.H ∧
        Q.active = S.active \ J.biUnion U ∧
        (∀ x ∈ S.active, x ∉ J.biUnion (carrier y U) →
          x ∈ Q.active ∧ Q.bag x = S.bag x ∧ Q.support x = S.support x) ∧
        (∀ i ∈ J, y i ∈ Q.active ∧
          Q.bag (y i) = S.bag (y i) ∪ (U i).biUnion S.bag) ∧
        (∀ i ∈ J, Q.support (y i) = T i ∪ (U i).biUnion S.support) ∧
        (∀ p, p ∉ J.biUnion (carrier y U) → r p = p) ∧
        (∀ i ∈ J, ∀ p ∈ carrier y U i, r p = y i) ∧
        (∀ p q, S.marked.Adj p q → r p ≠ r q → Q.marked.Adj (r p) (r q)) ∧
        Q.marked = pushMarked S.marked r := by
    intro J
    induction J using Finset.induction_on with
    | empty =>
      intro _
      refine ⟨S, id, rfl, by simp, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro x hx _; exact ⟨hx, rfl, rfl⟩
      · simp
      · simp
      · intro p _; rfl
      · simp
      · intro p q hpq _; exact hpq
      · exact (pushMarked_id S.marked).symm
    | @insert i J hiJ ih =>
      intro hJI
      have hiI : i ∈ I := hJI (Finset.mem_insert_self _ _)
      have hJI' : J ⊆ I := by
        intro j hj
        exact hJI (Finset.mem_insert_of_mem hj)
      obtain ⟨Q, r, hH, hactive, hstable, hmerged, hsupport,
        hmapOutside, hmapInside, hmarks, hmarkedEq⟩ := ih hJI'
      have haway := hfar i hiI J hJI' hiJ
      have hAt : ∀ x ∈ carrier y U i,
          x ∈ Q.active ∧ Q.bag x = S.bag x ∧ Q.support x = S.support x := by
        intro x hx
        have hxS : x ∈ S.active := (hdata i hiI).1 hx
        have hxJ : x ∉ J.biUnion (carrier y U) :=
          Finset.disjoint_left.mp haway hx
        exact hstable x hxS hxJ
      have hyQ := (hAt (y i) (Finset.mem_insert_self _ _)).1
      have hUQ : U i ⊆ Q.active := by
        intro x hx
        exact (hAt x (Finset.mem_insert_of_mem hx)).1
      have hyU := (hdata i hiI).2.1
      have hsupportY : Q.support (y i) = S.support (y i) :=
        (hAt (y i) (Finset.mem_insert_self _ _)).2.2
      have hsupportU : (U i).biUnion Q.support = (U i).biUnion S.support := by
        ext v
        simp only [Finset.mem_biUnion]
        constructor
        · rintro ⟨x, hx, hv⟩
          exact ⟨x, hx, by rw [(hAt x (Finset.mem_insert_of_mem hx)).2.2] at hv; exact hv⟩
        · rintro ⟨x, hx, hv⟩
          exact ⟨x, hx, by rw [(hAt x (Finset.mem_insert_of_mem hx)).2.2]; exact hv⟩
      have hbagY : Q.bag (y i) = S.bag (y i) :=
        (hAt (y i) (Finset.mem_insert_self _ _)).2.1
      have hbagU : (U i).biUnion Q.bag = (U i).biUnion S.bag := by
        ext v
        simp only [Finset.mem_biUnion]
        constructor
        · rintro ⟨x, hx, hv⟩
          exact ⟨x, hx, by rw [(hAt x (Finset.mem_insert_of_mem hx)).2.1] at hv; exact hv⟩
        · rintro ⟨x, hx, hv⟩
          exact ⟨x, hx, by rw [(hAt x (Finset.mem_insert_of_mem hx)).2.1]; exact hv⟩
      have hbase : Q.support (y i) ⊆ T i := by
        rw [hsupportY]
        exact (hdata i hiI).2.2.1
      have hconnT := (hdata i hiI).2.2.2.1
      have hconnFinal : (G.induce
          ((T i ∪ (U i).biUnion Q.support : Finset (Fin n)) : Set (Fin n))).Connected := by
        rw [hsupportU]
        exact (hdata i hiI).2.2.2.2
      let Q' := groupSourcesWithMarks Q (U i) (y i) hUQ hyQ hyU
        (T i) hbase hconnT hconnFinal
      have hkeep : ∀ x, x ∈ Q.active → x ∉ carrier y U i →
          x ∈ Q'.active ∧ Q'.bag x = Q.bag x ∧ Q'.support x = Q.support x := by
        intro x hxQ hxaway
        have hxU : x ∉ U i := by
          intro hx
          exact hxaway (Finset.mem_insert_of_mem hx)
        have hxy : x ≠ y i := by
          intro he
          exact hxaway (he ▸ Finset.mem_insert_self _ _)
        have h := groupSources_target_unchanged Q (U i) (y i) hUQ hyQ hyU
            (T i) hbase hconnT hconnFinal x hxQ hxU hxy
        exact ⟨h.1, h.2.1, h.2.2.1⟩
      have hstable' : ∀ x ∈ S.active, x ∉ (insert i J).biUnion (carrier y U) →
          x ∈ Q'.active ∧ Q'.bag x = S.bag x ∧ Q'.support x = S.support x := by
        intro x hxS hxnew
        have hxJ : x ∉ J.biUnion (carrier y U) := by
          intro hx
          obtain ⟨j, hj, hxj⟩ := Finset.mem_biUnion.mp hx
          exact hxnew (Finset.mem_biUnion.mpr ⟨j, Finset.mem_insert_of_mem hj, hxj⟩)
        have hxcur : x ∉ carrier y U i := by
          intro hx
          exact hxnew (Finset.mem_biUnion.mpr ⟨i, Finset.mem_insert_self _ _, hx⟩)
        obtain ⟨hxQ, hbag, hsup⟩ := hstable x hxS hxJ
        obtain ⟨hxQ', hbag', hsup'⟩ := hkeep x hxQ hxcur
        exact ⟨hxQ', hbag'.trans hbag, hsup'.trans hsup⟩
      have hmerged' : ∀ j ∈ insert i J, y j ∈ Q'.active ∧
          Q'.bag (y j) = S.bag (y j) ∪ (U j).biUnion S.bag := by
        intro j hj
        rcases Finset.mem_insert.mp hj with hji | hjJ
        · subst j
          have hrep := groupSources_bag_rep Q (U i) (y i) hUQ hyQ hyU
            (T i) hbase hconnT hconnFinal
          have hactiveRep : y i ∈ Q'.active := by
            change y i ∈ Q.active \ U i
            exact Finset.mem_sdiff.mpr ⟨hyQ, hyU⟩
          refine ⟨hactiveRep, ?_⟩
          change (groupSources Q (U i) (y i) hUQ hyQ hyU
            (T i) hbase hconnT hconnFinal).bag (y i) = _
          rw [hrep, hbagY, hbagU]
        · obtain ⟨hjQ, hjBag⟩ := hmerged j hjJ
          have hjAway : y j ∉ carrier y U i := by
            intro hyj
            have hjCarrier : y j ∈ carrier y U j := Finset.mem_insert_self _ _
            exact (Finset.disjoint_left.mp (hpair j (hJI' hjJ) i hiI
              (by intro he; exact hiJ (he ▸ hjJ)))) hjCarrier hyj
          obtain ⟨hjQ', hjBag', _⟩ := hkeep (y j) hjQ hjAway
          exact ⟨hjQ', hjBag'.trans hjBag⟩
      have hsupport' : ∀ j ∈ insert i J,
          Q'.support (y j) = T j ∪ (U j).biUnion S.support := by
        intro j hj
        rcases Finset.mem_insert.mp hj with hji | hjJ
        · subst j
          have hrep := groupSources_support_rep Q (U i) (y i) hUQ hyQ hyU
            (T i) hbase hconnT hconnFinal
          change (groupSources Q (U i) (y i) hUQ hyQ hyU
            (T i) hbase hconnT hconnFinal).support (y i) = _
          rw [hrep, hsupportU]
        · have hjAway : y j ∉ carrier y U i := by
            intro hyj
            have hjCarrier : y j ∈ carrier y U j := Finset.mem_insert_self _ _
            exact (Finset.disjoint_left.mp (hpair j (hJI' hjJ) i hiI
              (by intro he; exact hiJ (he ▸ hjJ)))) hjCarrier hyj
          have hjQ : y j ∈ Q.active := (hmerged j hjJ).1
          obtain ⟨_, _, hsup'⟩ := hkeep (y j) hjQ hjAway
          exact hsup'.trans (hsupport j hjJ)
      refine ⟨Q', rep (U i) (y i) ∘ r, ?_, ?_, hstable', hmerged', hsupport', ?_, ?_, ?_, ?_⟩
      · exact hH
      · change Q.active \ U i = S.active \ (insert i J).biUnion U
        rw [hactive]
        simp only [Finset.biUnion_insert]
        ext x
        simp only [Finset.mem_sdiff, Finset.mem_union]
        tauto
      · intro p hpnew
        have hpJ : p ∉ J.biUnion (carrier y U) := by
          intro hp
          obtain ⟨j, hj, hpj⟩ := Finset.mem_biUnion.mp hp
          exact hpnew (Finset.mem_biUnion.mpr ⟨j, Finset.mem_insert_of_mem hj, hpj⟩)
        have hpcur : p ∉ carrier y U i := by
          intro hp
          exact hpnew (Finset.mem_biUnion.mpr ⟨i, Finset.mem_insert_self _ _, hp⟩)
        have hpU : p ∉ U i := by
          intro hp
          exact hpcur (Finset.mem_insert_of_mem hp)
        change rep (U i) (y i) (r p) = p
        rw [hmapOutside p hpJ]
        simp [rep, hpU]
      · intro j hj p hp
        rcases Finset.mem_insert.mp hj with hji | hjJ
        · subst j
          have hpJ : p ∉ J.biUnion (carrier y U) :=
            Finset.disjoint_left.mp haway hp
          change rep (U i) (y i) (r p) = y i
          rw [hmapOutside p hpJ]
          by_cases hpU : p ∈ U i
          · simp [rep, hpU]
          · have hpy : p = y i := by
              rcases Finset.mem_insert.mp hp with hpy | hpU'
              · exact hpy
              · exact False.elim (hpU hpU')
            subst p
            simp [rep, hyU]
        · have hjne : j ≠ i := by intro he; exact hiJ (he ▸ hjJ)
          have hjiDisj := hpair j (hJI' hjJ) i hiI hjne
          have hyjNotU : y j ∉ U i := by
            intro hyjU
            exact (Finset.disjoint_left.mp hjiDisj)
              (Finset.mem_insert_self _ _) (Finset.mem_insert_of_mem hyjU)
          change rep (U i) (y i) (r p) = y j
          rw [hmapInside j hjJ p hp]
          simp [rep, hyjNotU]
      · intro p q hpq hne
        have hneOld : r p ≠ r q := by
          intro he
          exact hne (congrArg (rep (U i) (y i)) he)
        exact groupSourcesWithMarks_preserves_mark Q (U i) (y i)
          hUQ hyQ hyU (T i) hbase hconnT hconnFinal
          (hmarks p q hpq hneOld) hne
      · change pushMarked Q.marked (rep (U i) (y i)) =
          pushMarked S.marked (rep (U i) (y i) ∘ r)
        rw [hmarkedEq, pushMarked_comp]
  exact hind I (Finset.Subset.refl I)

/-- Exact active labels after a family of disjoint groups.  The labels outside
all carriers remain, while each carrier contributes its representative. -/
theorem active_partition_of_disjoint_groups
    (S Q : State G) (I : Finset (Fin m))
    (y : Fin m → Fin n) (U : Fin m → Finset (Fin n))
    (hpair : ∀ i ∈ I, ∀ j ∈ I, i ≠ j →
      Disjoint (carrier y U i) (carrier y U j))
    (hdata : ∀ i ∈ I, carrier y U i ⊆ S.active ∧ y i ∉ U i)
    (hactive : Q.active = S.active \ I.biUnion U) :
    Q.active = I.image y ∪ (S.active \ I.biUnion (carrier y U)) := by
  classical
  rw [hactive]
  ext x
  constructor
  · intro hx
    have hxS := (Finset.mem_sdiff.mp hx).1
    by_cases hc : x ∈ I.biUnion (carrier y U)
    · obtain ⟨i, hi, hxi⟩ := Finset.mem_biUnion.mp hc
      rcases Finset.mem_insert.mp hxi with hxy | hxU
      · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨i, hi, hxy.symm⟩)
      · exact False.elim ((Finset.mem_sdiff.mp hx).2
          (Finset.mem_biUnion.mpr ⟨i, hi, hxU⟩))
    · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hxS, hc⟩)
  · intro hx
    rcases Finset.mem_union.mp hx with hy | hb
    · obtain ⟨i, hi, hxy⟩ := Finset.mem_image.mp hy
      subst x
      apply Finset.mem_sdiff.mpr
      constructor
      · exact (hdata i hi).1 (Finset.mem_insert_self _ _)
      · intro hyU
        obtain ⟨j, hj, hyjU⟩ := Finset.mem_biUnion.mp hyU
        by_cases hij : i = j
        · subst j
          exact (hdata i hi).2 hyjU
        · exact (Finset.disjoint_left.mp (hpair i hi j hj hij))
            (Finset.mem_insert_self _ _) (Finset.mem_insert_of_mem hyjU)
    · obtain ⟨hxS, hxNot⟩ := Finset.mem_sdiff.mp hb
      apply Finset.mem_sdiff.mpr
      refine ⟨hxS, ?_⟩
      intro hxU
      obtain ⟨i, hi, hxi⟩ := Finset.mem_biUnion.mp hxU
      exact hxNot (Finset.mem_biUnion.mpr
        ⟨i, hi, Finset.mem_insert_of_mem hxi⟩)

theorem mass_of_bag_union (S Q : State G) (U : Finset (Fin n)) (y : Fin n)
    (hUactive : U ⊆ S.active) (hyactive : y ∈ S.active) (hyU : y ∉ U)
    (hbag : Q.bag y = S.bag y ∪ U.biUnion S.bag) :
    Q.mass y = S.mass y + ∑ x ∈ U, S.mass x := by
  have hdisj_y : Disjoint (S.bag y) (U.biUnion S.bag) := by
    apply Finset.disjoint_left.mpr
    intro v hv hvU
    obtain ⟨q, hqU, hvq⟩ := Finset.mem_biUnion.mp hvU
    have hyq : y = q := S.bag_unique hyactive (hUactive hqU) hv hvq
    exact hyU (hyq ▸ hqU)
  have hpairU : (↑U : Set (Fin n)).PairwiseDisjoint S.bag := by
    intro a ha b hb hab
    exact S.disjoint a (hUactive ha) b (hUactive hb) hab
  unfold State.mass
  rw [hbag, Finset.sum_union hdisj_y, Finset.sum_biUnion hpairU]

end ryo.Planar.BagState.FamilyGroup
end Unit30
section Unit32
-- ryo.FamilySelected
open SimpleGraph
open scoped Classical BigOperators
namespace ryo.Planar.BagState.FamilySelected
open ryo.Planar.BagState
open ryo.Planar.BagState.FamilyGroup

variable {n m : ℕ} {G : SimpleGraph (Fin n)}

/-- Select links in the quotient after cuts, then group a disjoint finite family.
Every selected link whose ends remain distinct is marked after the entire
simultaneous update. The hypothesis `L ≤ quotient ...` supplies actual
surviving-edge witnesses, not merely links in the original graph. -/
theorem simultaneous_groups_with_selected
    (S : State G) (I : Finset (Fin m))
    (y : Fin m → Fin n) (U : Fin m → Finset (Fin n))
    (T : Fin m → Finset (Fin n))
    (L : SimpleGraph (Fin n))
    (hL : L ≤ quotient S.H S.active S.bag)
    (hpair : ∀ i ∈ I, ∀ j ∈ I, i ≠ j →
      Disjoint (carrier y U i) (carrier y U j))
    (hdata : ∀ i ∈ I,
      carrier y U i ⊆ S.active ∧ y i ∉ U i ∧
      S.support (y i) ⊆ T i ∧
      (G.induce (T i : Set (Fin n))).Connected ∧
      (G.induce ((T i ∪ (U i).biUnion S.support : Finset (Fin n)) :
        Set (Fin n))).Connected) :
    ∃ (Q : State G) (r : Fin n → Fin n),
      Q.H = S.H ∧
      Q.active = I.image y ∪ (S.active \ I.biUnion (carrier y U)) ∧
      (∀ x ∈ S.active, x ∉ I.biUnion (carrier y U) →
        x ∈ Q.active ∧ Q.bag x = S.bag x ∧ Q.support x = S.support x) ∧
      (∀ i ∈ I, y i ∈ Q.active ∧
        Q.bag (y i) = S.bag (y i) ∪ (U i).biUnion S.bag) ∧
      (∀ i ∈ I, Q.support (y i) = T i ∪ (U i).biUnion S.support) ∧
      (∀ i ∈ I, Q.mass (y i) = S.mass (y i) + ∑ x ∈ U i, S.mass x) ∧
      (∀ p, p ∉ I.biUnion (carrier y U) → r p = p) ∧
      (∀ i ∈ I, ∀ p ∈ carrier y U i, r p = y i) ∧
      (∀ p q, S.marked.Adj p q → r p ≠ r q → Q.marked.Adj (r p) (r q)) ∧
      (∀ p q, L.Adj p q → r p ≠ r q → Q.marked.Adj (r p) (r q)) ∧
      Q.marked = ryo.Planar.BagState.MarkedPushforward.pushMarked
        (S.marked ⊔ L) r := by
  let Saux : State G := { S with
    marked := S.marked ⊔ L
    marks := sup_le S.marks hL }
  obtain ⟨Q, r, hH, hactive, hstable, hmerged, hsupport, hout, hin, hmark, hmarkEq⟩ :=
    simultaneous_groups Saux I y U T hpair hdata
  refine ⟨Q, r, hH, ?_, hstable, hmerged, hsupport, ?_, hout, hin, ?_, ?_, hmarkEq⟩
  · exact active_partition_of_disjoint_groups Saux Q I y U hpair
      (fun i hi => ⟨(hdata i hi).1, (hdata i hi).2.1⟩) hactive
  · intro i hi
    apply mass_of_bag_union S Q (U i) (y i)
    · intro x hx
      exact (hdata i hi).1 (Finset.mem_insert_of_mem hx)
    · exact (hdata i hi).1 (Finset.mem_insert_self _ _)
    · exact (hdata i hi).2.1
    · exact (hmerged i hi).2
  · intro p q hpq hne
    exact hmark p q ((le_sup_left : S.marked ≤ S.marked ⊔ L) hpq) hne
  · intro p q hpq hne
    exact hmark p q ((le_sup_right : L ≤ S.marked ⊔ L) hpq) hne

end ryo.Planar.BagState.FamilySelected

namespace ryo.Planar.BagState.FamilySelected

open ryo.Planar.BagState.FamilyGroup

/-- The simultaneous merge map sends each old active bag into its new bag.
This permits original-edge weights to be tracked through a round. -/
theorem bag_subset_of_family_map
    {n m : ℕ} {G : SimpleGraph (Fin n)}
    (S Q : State G) (I : Finset (Fin m))
    (y : Fin m → Fin n) (U : Fin m → Finset (Fin n))
    (r : Fin n → Fin n)
    (hstable : ∀ x ∈ S.active, x ∉ I.biUnion (carrier y U) →
      x ∈ Q.active ∧ Q.bag x = S.bag x ∧ Q.support x = S.support x)
    (hmerged : ∀ i ∈ I, y i ∈ Q.active ∧
      Q.bag (y i) = S.bag (y i) ∪ (U i).biUnion S.bag)
    (hout : ∀ p, p ∉ I.biUnion (carrier y U) → r p = p)
    (hin : ∀ i ∈ I, ∀ p ∈ carrier y U i, r p = y i)
    (p : Fin n) (hp : p ∈ S.active) :
    S.bag p ⊆ Q.bag (r p) := by
  classical
  by_cases hpc : p ∈ I.biUnion (carrier y U)
  · obtain ⟨i, hi, hpi⟩ := Finset.mem_biUnion.mp hpc
    rw [hin i hi p hpi, (hmerged i hi).2]
    rcases Finset.mem_insert.mp hpi with hpy | hpU
    · subst p
      exact Finset.subset_union_left
    · exact (Finset.subset_biUnion_of_mem _ hpU).trans
        Finset.subset_union_right
  · rw [hout p hpc, (hstable p hp hpc).2.1]

/-- An old active label is sent to an active label by the family merge. -/
theorem active_of_family_map
    {n m : ℕ} {G : SimpleGraph (Fin n)}
    (S Q : State G) (I : Finset (Fin m))
    (y : Fin m → Fin n) (U : Fin m → Finset (Fin n))
    (r : Fin n → Fin n)
    (hstable : ∀ x ∈ S.active, x ∉ I.biUnion (carrier y U) →
      x ∈ Q.active ∧ Q.bag x = S.bag x ∧ Q.support x = S.support x)
    (hmerged : ∀ i ∈ I, y i ∈ Q.active ∧
      Q.bag (y i) = S.bag (y i) ∪ (U i).biUnion S.bag)
    (hout : ∀ p, p ∉ I.biUnion (carrier y U) → r p = p)
    (hin : ∀ i ∈ I, ∀ p ∈ carrier y U i, r p = y i)
    (p : Fin n) (hp : p ∈ S.active) : r p ∈ Q.active := by
  by_cases hpc : p ∈ I.biUnion (carrier y U)
  · obtain ⟨i, hi, hpi⟩ := Finset.mem_biUnion.mp hpc
    rw [hin i hi p hpi]
    exact (hmerged i hi).1
  · rw [hout p hpc]
    exact (hstable p hp hpc).1

end ryo.Planar.BagState.FamilySelected
end Unit32
section Unit33
-- ryo.TargetOverlapCount
open SimpleGraph
open scoped Classical BigOperators
namespace ryo.TargetOverlapCount

variable {A W : Type*} [DecidableEq A] [Fintype W] [DecidableEq W]

noncomputable def near (C : SimpleGraph W) (a : W) : Finset W :=
  insert a (C.neighborFinset a)

noncomputable def groupsAt (I : Finset A) (P : A → Finset W) (b : W) : Finset A :=
  I.filter (fun j => b ∈ P j)

omit [DecidableEq A] [Fintype W] in
theorem groupsAt_card_le_of_mass (I : Finset A) (P : A → Finset W)
    (mass : A → ℕ) (targetMass : W → ℕ) (t c : ℕ)
    (b : W) (hpos : 0 < targetMass b)
    (hlower : ∀ i ∈ groupsAt I P b, targetMass b ≤ t * mass i)
    (hcapacity : (∑ i ∈ groupsAt I P b, mass i) ≤ c * targetMass b) :
    (groupsAt I P b).card ≤ t * c := by
  have hsum : (groupsAt I P b).card * targetMass b ≤
      t * c * targetMass b := by
    calc
      (groupsAt I P b).card * targetMass b =
          ∑ _i ∈ groupsAt I P b, targetMass b := by simp
      _ ≤ ∑ i ∈ groupsAt I P b, t * mass i := by
        apply Finset.sum_le_sum
        intro i hi
        exact hlower i hi
      _ = t * ∑ i ∈ groupsAt I P b, mass i := by rw [Finset.mul_sum]
      _ ≤ t * (c * targetMass b) := Nat.mul_le_mul_left t hcapacity
      _ = t * c * targetMass b := by ac_rfl
  exact Nat.le_of_mul_le_mul_right hsum hpos

omit [DecidableEq A] in
/-- Disjoint source groups let the sum of their masses be computed on their
union, which is the form produced by the target-capacity charge. -/
theorem group_mass_reindex {V : Type*} [DecidableEq V]
    (I : Finset A) (src : A → Finset V) (mass : V → ℕ)
    (hdisj : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (src i) (src j)) :
    (∑ i ∈ I, ∑ x ∈ src i, mass x) = ∑ x ∈ I.biUnion src, mass x := by
  classical
  have hp : Set.PairwiseDisjoint (↑I) src := by
    intro i hi j hj hij
    exact hdisj i hi j hj hij
  exact (Finset.sum_biUnion hp).symm

omit [DecidableEq A] [Fintype W] in
/-- Combine a source-level capacity charge with the lower mass bound on each
retained choice to bound the number of groups using one target. -/
theorem groupsAt_card_le_of_source_capacity {V : Type*} [DecidableEq V]
    (I : Finset A) (P : A → Finset W) (src : A → Finset V)
    (mass : V → ℕ) (targetMass : W → ℕ) (t c : ℕ)
    (hdisj : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (src i) (src j))
    (b : W) (hpos : 0 < targetMass b)
    (hlower : ∀ i ∈ groupsAt I P b,
      targetMass b ≤ t * ∑ x ∈ src i, mass x)
    (hcapacity :
      (∑ x ∈ (groupsAt I P b).biUnion src, mass x) ≤ c * targetMass b) :
    (groupsAt I P b).card ≤ t * c := by
  apply groupsAt_card_le_of_mass I P (fun i => ∑ x ∈ src i, mass x)
    targetMass t c b hpos hlower ?_
  have hdisj' : ∀ i ∈ groupsAt I P b, ∀ j ∈ groupsAt I P b,
      i ≠ j → Disjoint (src i) (src j) := by
    intro i hi j hj hij
    exact hdisj i (Finset.mem_filter.mp hi).1 j (Finset.mem_filter.mp hj).1 hij
  rw [group_mass_reindex _ _ _ hdisj']
  exact hcapacity

noncomputable def possible (I : Finset A) (P : A → Finset W)
    (C : SimpleGraph W) (i : A) : Finset A :=
  (P i).biUnion (fun a => (near C a).biUnion (groupsAt I P))

theorem possible_card_le (I : Finset A) (P : A → Finset W)
    (C : SimpleGraph W) (D Z Q : ℕ)
    (hdeg : ∀ a, C.degree a ≤ D)
    (hsize : ∀ i ∈ I, (P i).card ≤ Z)
    (hocc : ∀ b, (groupsAt I P b).card ≤ Q)
    (i : A) (hi : i ∈ I) :
    (possible I P C i).card ≤ Z * (D + 1) * Q := by
  classical
  have hnear (a : W) : (near C a).card ≤ D + 1 := by
    calc
      (near C a).card ≤ (C.neighborFinset a).card + 1 := Finset.card_insert_le _ _
      _ = C.degree a + 1 := rfl
      _ ≤ D + 1 := Nat.add_le_add_right (hdeg a) 1
  calc
    (possible I P C i).card ≤
        ∑ a ∈ P i, ((near C a).biUnion (groupsAt I P)).card := by
      exact Finset.card_biUnion_le
    _ ≤ ∑ a ∈ P i, ∑ b ∈ near C a, (groupsAt I P b).card := by
      apply Finset.sum_le_sum
      intro a ha
      exact Finset.card_biUnion_le
    _ ≤ ∑ a ∈ P i, ∑ _b ∈ near C a, Q := by
      apply Finset.sum_le_sum
      intro a ha
      apply Finset.sum_le_sum
      intro b hb
      exact hocc b
    _ = ∑ a ∈ P i, (near C a).card * Q := by simp
    _ ≤ ∑ _a ∈ P i, (D + 1) * Q := by
      apply Finset.sum_le_sum
      intro a ha
      exact Nat.mul_le_mul_right Q (hnear a)
    _ = (P i).card * (D + 1) * Q := by simp [Nat.mul_assoc]
    _ ≤ Z * (D + 1) * Q := by
      exact Nat.mul_le_mul_right Q (Nat.mul_le_mul_right (D + 1) (hsize i hi))

omit [DecidableEq A] in
theorem overlap_forces_near_targets {V : Type*} [DecidableEq V]
    (I : Finset A) (P : A → Finset W) (src : A → Finset V)
    (support : W → Finset V) (C : SimpleGraph W)
    (hsrc : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (src i) (src j))
    (hcross : ∀ i ∈ I, ∀ j ∈ I, i ≠ j →
      Disjoint (src i) ((P j).biUnion support))
    (htarget : ∀ a b v, v ∈ support a → v ∈ support b → b ∈ near C a)
    (i : A) (hi : i ∈ I) (j : A) (hj : j ∈ I) (hij : i ≠ j)
    (hoverlap : ¬Disjoint (groupSupport src P support i)
      (groupSupport src P support j)) :
    ∃ a ∈ P i, ∃ b ∈ P j, b ∈ near C a := by
  obtain ⟨v, hv⟩ := Finset.not_disjoint_iff_nonempty_inter.mp hoverlap
  obtain ⟨hvi, hvj⟩ := Finset.mem_inter.mp hv
  rcases Finset.mem_union.mp hvi with hsi | hti
  · rcases Finset.mem_union.mp hvj with hsj | htj
    · exact False.elim ((Finset.disjoint_left.mp (hsrc i hi j hj hij)) hsi hsj)
    · exact False.elim ((Finset.disjoint_left.mp (hcross i hi j hj hij)) hsi htj)
  · rcases Finset.mem_union.mp hvj with hsj | htj
    · exact False.elim ((Finset.disjoint_right.mp (hcross j hj i hi hij.symm)) hti hsj)
    · obtain ⟨a, ha, hva⟩ := Finset.mem_biUnion.mp hti
      obtain ⟨b, hb, hvb⟩ := Finset.mem_biUnion.mp htj
      exact ⟨a, ha, b, hb, htarget a b v hva hvb⟩

theorem group_support_conflict_degree {V : Type*} [DecidableEq V]
    (I : Finset A) (P : A → Finset W) (src : A → Finset V)
    (support : W → Finset V) (C : SimpleGraph W) (D Z Q : ℕ)
    (hsrc : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (src i) (src j))
    (hcross : ∀ i ∈ I, ∀ j ∈ I, i ≠ j →
      Disjoint (src i) ((P j).biUnion support))
    (htarget : ∀ a b v, v ∈ support a → v ∈ support b → b ∈ near C a)
    (hdeg : ∀ a, C.degree a ≤ D)
    (hsize : ∀ i ∈ I, (P i).card ≤ Z)
    (hocc : ∀ b, (groupsAt I P b).card ≤ Q)
    (i : A) (hi : i ∈ I) :
    ((I.erase i).filter (fun j =>
      ¬Disjoint (groupSupport src P support i) (groupSupport src P support j))).card ≤
      Z * (D + 1) * Q := by
  classical
  calc
    _ ≤ (possible I P C i).card := by
      apply Finset.card_le_card
      intro j hj
      obtain ⟨hji, hoverlap⟩ := Finset.mem_filter.mp hj
      have hjI : j ∈ I := (Finset.mem_erase.mp hji).2
      have hij : i ≠ j := by
        intro h
        exact (Finset.mem_erase.mp hji).1 h.symm
      obtain ⟨a, ha, b, hb, hnear⟩ :=
        overlap_forces_near_targets I P src support C hsrc hcross htarget
          i hi j hjI hij hoverlap
      apply Finset.mem_biUnion.mpr
      refine ⟨a, ha, ?_⟩
      apply Finset.mem_biUnion.mpr
      exact ⟨b, hnear, Finset.mem_filter.mpr ⟨hjI, hb⟩⟩
    _ ≤ Z * (D + 1) * Q := possible_card_le I P C D Z Q hdeg hsize hocc i hi

end ryo.TargetOverlapCount
end Unit33
section Unit34
-- ryo.UnmergedOverlapCount
open SimpleGraph
open scoped Classical
namespace ryo.UnmergedOverlapCount

open ryo.TargetOverlapCount

variable {W V : Type*} [Fintype W] [DecidableEq W] [DecidableEq V]

/-- A source union that misses every unmerged support can gain conflicts
with unmerged bags only through its selected target supports. -/
theorem group_unmerged_conflicts_le
    (C : SimpleGraph W) (support : W → Finset V)
    (src : Finset V) (P U : Finset W) (D Z : ℕ)
    (hconflict : ∀ a b, a ≠ b →
      ¬Disjoint (support a) (support b) → C.Adj a b)
    (hsrc : ∀ b ∈ U, Disjoint src (support b))
    (hdeg : ∀ a, C.degree a ≤ D)
    (hsize : P.card ≤ Z) :
    (U.filter (fun b =>
      ¬Disjoint (src ∪ P.biUnion support) (support b))).card ≤
      Z * (D + 1) := by
  classical
  have hnear (a : W) : (near C a).card ≤ D + 1 := by
    calc
      (near C a).card ≤ (C.neighborFinset a).card + 1 := Finset.card_insert_le _ _
      _ = C.degree a + 1 := rfl
      _ ≤ D + 1 := Nat.add_le_add_right (hdeg a) 1
  calc
    (U.filter (fun b =>
        ¬Disjoint (src ∪ P.biUnion support) (support b))).card ≤
        (P.biUnion (near C)).card := by
      apply Finset.card_le_card
      intro b hb
      obtain ⟨hbU, hoverlap⟩ := Finset.mem_filter.mp hb
      obtain ⟨v, hv⟩ := Finset.not_disjoint_iff_nonempty_inter.mp hoverlap
      obtain ⟨hvleft, hvb⟩ := Finset.mem_inter.mp hv
      rcases Finset.mem_union.mp hvleft with hvsrc | hvtgt
      · exact False.elim ((Finset.disjoint_left.mp (hsrc b hbU)) hvsrc hvb)
      · obtain ⟨a, ha, hva⟩ := Finset.mem_biUnion.mp hvtgt
        apply Finset.mem_biUnion.mpr
        refine ⟨a, ha, ?_⟩
        by_cases he : a = b
        · subst b
          exact Finset.mem_insert_self _ _
        · have hab : C.Adj a b := hconflict a b he
            (Finset.not_disjoint_iff_nonempty_inter.mpr
              ⟨v, Finset.mem_inter.mpr ⟨hva, hvb⟩⟩)
          exact Finset.mem_insert_of_mem (by simpa using hab)
    _ ≤ P.card * (D + 1) := by
      apply Finset.card_biUnion_le_card_mul
      intro a ha
      exact hnear a
    _ ≤ Z * (D + 1) := by
      exact Nat.mul_le_mul_right _ hsize

/-- Conversely, the number of groups that can overlap one unmerged bag is
bounded by the number of nearby targets and their group occupancy. -/
theorem unmerged_group_conflicts_le
    {A : Type*} [DecidableEq A]
    (C : SimpleGraph W) (support : W → Finset V)
    (I : Finset A) (P : A → Finset W) (src : A → Finset V)
    (b : W) (D Q : ℕ)
    (hconflict : ∀ a c, a ≠ c →
      ¬Disjoint (support a) (support c) → C.Adj a c)
    (hsrc : ∀ i ∈ I, Disjoint (src i) (support b))
    (hdeg : C.degree b ≤ D)
    (hocc : ∀ a, (groupsAt I P a).card ≤ Q) :
    (I.filter (fun i =>
      ¬Disjoint (groupSupport src P support i) (support b))).card ≤
      (D + 1) * Q := by
  classical
  calc
    (I.filter (fun i =>
        ¬Disjoint (groupSupport src P support i) (support b))).card ≤
        ((near C b).biUnion (groupsAt I P)).card := by
      apply Finset.card_le_card
      intro i hi
      obtain ⟨hiI, hoverlap⟩ := Finset.mem_filter.mp hi
      obtain ⟨v, hv⟩ := Finset.not_disjoint_iff_nonempty_inter.mp hoverlap
      obtain ⟨hvleft, hvb⟩ := Finset.mem_inter.mp hv
      rcases Finset.mem_union.mp hvleft with hvsrc | hvtgt
      · exact False.elim ((Finset.disjoint_left.mp (hsrc i hiI)) hvsrc hvb)
      · obtain ⟨a, ha, hva⟩ := Finset.mem_biUnion.mp hvtgt
        apply Finset.mem_biUnion.mpr
        refine ⟨a, ?_, Finset.mem_filter.mpr ⟨hiI, ha⟩⟩
        by_cases he : a = b
        · subst a
          exact Finset.mem_insert_self _ _
        · have hab : C.Adj a b := hconflict a b he
            (Finset.not_disjoint_iff_nonempty_inter.mpr
              ⟨v, Finset.mem_inter.mpr ⟨hva, hvb⟩⟩)
          exact Finset.mem_insert_of_mem (by simpa using hab.symm)
    _ ≤ (near C b).card * Q := by
      apply Finset.card_biUnion_le_card_mul
      intro a ha
      exact hocc a
    _ ≤ (D + 1) * Q := by
      have hnear : (near C b).card ≤ D + 1 := by
        calc
          (near C b).card ≤ (C.neighborFinset b).card + 1 := Finset.card_insert_le _ _
          _ = C.degree b + 1 := rfl
          _ ≤ D + 1 := Nat.add_le_add_right hdeg 1
      exact Nat.mul_le_mul_right Q hnear

end ryo.UnmergedOverlapCount
end Unit34
section Unit35
-- ryo.ConflictAssembly
open SimpleGraph
open scoped Classical
namespace ryo.ConflictAssembly

open ryo.TargetOverlapCount ryo.UnmergedOverlapCount

variable {A W V : Type*} [DecidableEq A] [Fintype W] [DecidableEq W]
  [DecidableEq V]

/-- The group-group and group-unmerged conflict counts combine into an
explicit next-round bound. The assumptions concern one fixed original
support assignment and one fixed selected family of groups. -/
theorem grouped_conflict_counts
    (C : SimpleGraph W) (support : W → Finset V)
    (I : Finset A) (P : A → Finset W) (src : A → Finset V)
    (U : Finset W) (D Z Q : ℕ)
    (hconflict : ∀ a b, a ≠ b →
      ¬Disjoint (support a) (support b) → C.Adj a b)
    (hsrc : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (src i) (src j))
    (hcross : ∀ i ∈ I, ∀ j ∈ I, i ≠ j →
      Disjoint (src i) ((P j).biUnion support))
    (hsrcU : ∀ i ∈ I, ∀ b ∈ U, Disjoint (src i) (support b))
    (hdeg : ∀ a, C.degree a ≤ D)
    (hsize : ∀ i ∈ I, (P i).card ≤ Z)
    (hocc : ∀ a, (groupsAt I P a).card ≤ Q) :
    (∀ i ∈ I,
      ((I.erase i).filter (fun j =>
        ¬Disjoint (groupSupport src P support i)
          (groupSupport src P support j))).card +
      (U.filter (fun b =>
        ¬Disjoint (groupSupport src P support i) (support b))).card ≤
        Z * (D + 1) * (Q + 1)) ∧
    (∀ b ∈ U,
      (I.filter (fun i =>
        ¬Disjoint (groupSupport src P support i) (support b))).card +
      ((U.erase b).filter (fun c =>
        ¬Disjoint (support b) (support c))).card ≤
        (D + 1) * Q + D) := by
  classical
  have htarget : ∀ a b v, v ∈ support a → v ∈ support b → b ∈ near C a := by
    intro a b v hva hvb
    by_cases he : a = b
    · subst b
      exact Finset.mem_insert_self _ _
    · have hab := hconflict a b he
        (Finset.not_disjoint_iff_nonempty_inter.mpr
          ⟨v, Finset.mem_inter.mpr ⟨hva, hvb⟩⟩)
      exact Finset.mem_insert_of_mem (by simpa using hab)
  constructor
  · intro i hi
    have hg := group_support_conflict_degree I P src support C D Z Q
      hsrc hcross htarget hdeg hsize hocc i hi
    have hu := group_unmerged_conflicts_le C support (src i) (P i) U D Z
      hconflict (hsrcU i hi) hdeg (hsize i hi)
    change _ + _ ≤ _
    calc
      _ ≤ Z * (D + 1) * Q + Z * (D + 1) := Nat.add_le_add hg hu
      _ = Z * (D + 1) * (Q + 1) := by ring
  · intro b hb
    have hg := unmerged_group_conflicts_le C support I P src b D Q
      hconflict (fun i hi => hsrcU i hi b hb) (hdeg b) hocc
    have hu : ((U.erase b).filter (fun c =>
        ¬Disjoint (support b) (support c))).card ≤ D := by
      calc
        _ ≤ (C.neighborFinset b).card := by
          apply Finset.card_le_card
          intro c hc
          obtain ⟨hcU, hbc⟩ := Finset.mem_filter.mp hc
          have hne : b ≠ c := by
            intro he
            exact (Finset.mem_erase.mp hcU).1 he.symm
          have hadj := hconflict b c hne hbc
          simpa using hadj
        _ = C.degree b := rfl
        _ ≤ D := hdeg b
    exact (Nat.add_le_add hg hu).trans (by omega)

end ryo.ConflictAssembly
end Unit35
section Unit36
-- ryo.FamilyConflictBridge
open SimpleGraph
open scoped Classical BigOperators
namespace ryo.Planar.BagState.FamilyConflictBridge

open ryo.Planar.BagState
open ryo.Planar.BagState.FamilyGroup
open ryo.Planar.BagState.FamilySelected
open ryo.TargetOverlapCount

variable {n m : ℕ} {G : SimpleGraph (Fin n)}

/-- With the canonical target support choice, the same final state that
preserves masses and selected marks has precisely the support expression
used by the post-group conflict count. Unmerged active bags keep their
original supports. -/
theorem simultaneous_groups_supports_for_conflicts
    (S : State G) (I : Finset (Fin m))
    (y : Fin m → Fin n) (U P : Fin m → Finset (Fin n))
    (src : Fin m → Finset (Fin n))
    (T : Fin m → Finset (Fin n)) (B : Finset (Fin n))
    (L : SimpleGraph (Fin n))
    (hL : L ≤ quotient S.H S.active S.bag)
    (hpair : ∀ i ∈ I, ∀ j ∈ I, i ≠ j →
      Disjoint (carrier y U i) (carrier y U j))
    (hdata : ∀ i ∈ I,
      carrier y U i ⊆ S.active ∧ y i ∉ U i ∧
      S.support (y i) ⊆ T i ∧
      (G.induce (T i : Set (Fin n))).Connected ∧
      (G.induce ((T i ∪ (U i).biUnion S.support : Finset (Fin n)) :
        Set (Fin n))).Connected)
    (hfinal : ∀ i ∈ I,
      T i ∪ (U i).biUnion S.support = groupSupport src P S.support i)
    (hB : B ⊆ S.active)
    (hBaway : Disjoint B (I.biUnion (carrier y U))) :
    ∃ (Q : State G) (r : Fin n → Fin n),
      Q.H = S.H ∧
      Q.active = I.image y ∪ (S.active \ I.biUnion (carrier y U)) ∧
      (∀ i ∈ I,
        Q.support (y i) = groupSupport src P S.support i ∧
        Q.mass (y i) = S.mass (y i) + ∑ x ∈ U i, S.mass x) ∧
      (∀ b ∈ B, Q.support b = S.support b ∧ Q.mass b = S.mass b) ∧
      (∀ p, p ∉ I.biUnion (carrier y U) → r p = p) ∧
      (∀ i ∈ I, ∀ p ∈ carrier y U i, r p = y i) ∧
      (∀ p q, S.marked.Adj p q → r p ≠ r q → Q.marked.Adj (r p) (r q)) ∧
      (∀ p q, L.Adj p q → r p ≠ r q → Q.marked.Adj (r p) (r q)) ∧
      (∀ p ∈ S.active, r p ∈ Q.active ∧ S.bag p ⊆ Q.bag (r p)) ∧
      Q.marked = ryo.Planar.BagState.MarkedPushforward.pushMarked
        (S.marked ⊔ L) r := by
  obtain ⟨Q, r, hH, hactive, hstable, hmerged, hsupport, hmass, hout, hin, hmark, hselect, hmarkEq⟩ :=
    simultaneous_groups_with_selected S I y U T L hL hpair hdata
  refine ⟨Q, r, hH, hactive, ?_, ?_, hout, hin, hmark, hselect, ?_, hmarkEq⟩
  · intro i hi
    constructor
    · rw [hsupport i hi, hfinal i hi]
    · exact hmass i hi
  · intro b hb
    have hbaway : b ∉ I.biUnion (carrier y U) :=
      Finset.disjoint_left.mp hBaway hb
    have hs := hstable b (hB hb) hbaway
    exact ⟨hs.2.2, by simpa only [State.mass, hs.2.1]⟩
  · intro p hp
    exact ⟨active_of_family_map S Q I y U r hstable hmerged hout hin p hp,
      bag_subset_of_family_map S Q I y U r hstable hmerged hout hin p hp⟩

end ryo.Planar.BagState.FamilyConflictBridge

namespace ryo.Planar.BagState.FamilyConflictBridge

open ryo.ConflictAssembly ryo.TargetOverlapCount

/-- The abstract conflict counts apply to the supports of one actual final
state once the state has the exact group and unmerged support equations. -/
theorem conflict_counts_in_final_state
    {n m : ℕ} {G : SimpleGraph (Fin n)}
    (S Q : State G) (I : Finset (Fin m))
    (y : Fin m → Fin n) (P : Fin m → Finset (Fin n))
    (src : Fin m → Finset (Fin n)) (B : Finset (Fin n))
    (C : SimpleGraph (Fin n)) (D Z N : ℕ)
    (hgroup : ∀ i ∈ I, Q.support (y i) =
      groupSupport src P S.support i)
    (hB : ∀ b ∈ B, Q.support b = S.support b)
    (hconflict : ∀ a b, a ≠ b →
      ¬Disjoint (S.support a) (S.support b) → C.Adj a b)
    (hsrc : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (src i) (src j))
    (hcross : ∀ i ∈ I, ∀ j ∈ I, i ≠ j →
      Disjoint (src i) ((P j).biUnion S.support))
    (hsrcB : ∀ i ∈ I, ∀ b ∈ B, Disjoint (src i) (S.support b))
    (hdeg : ∀ a, C.degree a ≤ D)
    (hsize : ∀ i ∈ I, (P i).card ≤ Z)
    (hocc : ∀ a, (groupsAt I P a).card ≤ N) :
    (∀ i ∈ I,
      ((I.erase i).filter (fun j =>
        ¬Disjoint (Q.support (y i)) (Q.support (y j)))).card +
      (B.filter (fun b =>
        ¬Disjoint (Q.support (y i)) (Q.support b))).card ≤
        Z * (D + 1) * (N + 1)) ∧
    (∀ b ∈ B,
      (I.filter (fun i =>
        ¬Disjoint (Q.support (y i)) (Q.support b))).card +
      ((B.erase b).filter (fun c =>
        ¬Disjoint (Q.support b) (Q.support c))).card ≤
        (D + 1) * N + D) := by
  classical
  obtain ⟨hg, hb⟩ := grouped_conflict_counts C S.support I P src B D Z N
    hconflict hsrc hcross hsrcB hdeg hsize hocc
  constructor
  · intro i hi
    have h1 : ((I.erase i).filter (fun j =>
        ¬Disjoint (Q.support (y i)) (Q.support (y j)))).card =
        ((I.erase i).filter (fun j =>
          ¬Disjoint (groupSupport src P S.support i)
            (groupSupport src P S.support j))).card := by
      congr 1
      apply Finset.filter_congr
      intro j hj
      rw [hgroup i hi, hgroup j (Finset.mem_erase.mp hj).2]
    have h2 : (B.filter (fun b =>
        ¬Disjoint (Q.support (y i)) (Q.support b))).card =
        (B.filter (fun b =>
          ¬Disjoint (groupSupport src P S.support i) (S.support b))).card := by
      congr 1
      apply Finset.filter_congr
      intro b hb
      rw [hgroup i hi, hB b hb]
    rw [h1, h2]
    exact hg i hi
  · intro b hbB
    have h1 : (I.filter (fun i =>
        ¬Disjoint (Q.support (y i)) (Q.support b))).card =
        (I.filter (fun i =>
          ¬Disjoint (groupSupport src P S.support i) (S.support b))).card := by
      congr 1
      apply Finset.filter_congr
      intro i hi
      rw [hgroup i hi, hB b hbB]
    have h2 : ((B.erase b).filter (fun c =>
        ¬Disjoint (Q.support b) (Q.support c))).card =
        ((B.erase b).filter (fun c =>
          ¬Disjoint (S.support b) (S.support c))).card := by
      congr 1
      apply Finset.filter_congr
      intro c hc
      rw [hB b hbB, hB c (Finset.mem_erase.mp hc).2]
    rw [h1, h2]
    exact hb b hbB

end ryo.Planar.BagState.FamilyConflictBridge
end Unit36
section Unit37
-- ryo.FamilyHistoricalCorridors
open SimpleGraph
open scoped Classical BigOperators
namespace ryo.Planar.BagState.FamilyHistoricalCorridors

open ryo.Planar.BagState
open ryo.Planar.BagState.FamilyGroup
open ryo.Planar.BagState.FamilyConflictBridge
open ryo.TargetOverlapCount

/-- All chosen groups can use corridors and target witnesses measured in an
earlier state. The live state may have lost the witnessing quotient edges.
The group choices and their pairwise disjoint carriers remain explicit
obligations of the random round. -/
theorem simultaneous_groups_from_historical_corridors
    {n m : ℕ} {G : SimpleGraph (Fin n)}
    (old live : State G) (r : ℕ) (I : Finset (Fin m))
    (y : Fin m → Fin n) (U P : Fin m → Finset (Fin n))
    (B : Finset (Fin n)) (L : SimpleGraph (Fin n))
    (hsupport : live.support = old.support)
    (hL : L ≤ quotient live.H live.active live.bag)
    (hpair : ∀ i ∈ I, ∀ j ∈ I, i ≠ j →
      Disjoint (carrier y U i) (carrier y U j))
    (hsourceOld : ∀ i ∈ I, carrier y U i ⊆ old.active)
    (hsourceLive : ∀ i ∈ I, carrier y U i ⊆ live.active)
    (hrep : ∀ i ∈ I, y i ∉ U i)
    (hP : ∀ i ∈ I, (P i).Nonempty)
    (hPold : ∀ i ∈ I, P i ⊆ old.active)
    (hreach : ∀ i ∈ I, ∀ x ∈ carrier y U i, ∀ t ∈ P i,
      t ∈ ryo.StableTargets.targets old.auxiliary
        (fun z q => (quotient old.H old.active old.bag).Adj z q) r x)
    (hB : B ⊆ live.active)
    (hBaway : Disjoint B (I.biUnion (carrier y U))) :
    let src := fun i => (carrier y U i).biUnion
      (ryo.StableCorridors.corridor old.auxiliary old.support r)
    ∃ (Q : State G) (f : Fin n → Fin n),
      Q.H = live.H ∧
      Q.active = I.image y ∪ (live.active \ I.biUnion (carrier y U)) ∧
      (∀ i ∈ I,
        Q.support (y i) = groupSupport src P live.support i ∧
        Q.mass (y i) = live.mass (y i) + ∑ x ∈ U i, live.mass x) ∧
      (∀ b ∈ B, Q.support b = live.support b ∧ Q.mass b = live.mass b) ∧
      (∀ p, p ∉ I.biUnion (carrier y U) → f p = p) ∧
      (∀ i ∈ I, ∀ p ∈ carrier y U i, f p = y i) ∧
      (∀ p q, live.marked.Adj p q → f p ≠ f q → Q.marked.Adj (f p) (f q)) ∧
      (∀ p q, L.Adj p q → f p ≠ f q → Q.marked.Adj (f p) (f q)) ∧
      (∀ p ∈ live.active, f p ∈ Q.active ∧ live.bag p ⊆ Q.bag (f p)) ∧
      Q.marked = ryo.Planar.BagState.MarkedPushforward.pushMarked
        (live.marked ⊔ L) f := by
  classical
  let src := fun i => (carrier y U i).biUnion
    (ryo.StableCorridors.corridor old.auxiliary old.support r)
  let T := fun i => groupSupport src P live.support i
  have hdata : ∀ i ∈ I,
      carrier y U i ⊆ live.active ∧ y i ∉ U i ∧
      live.support (y i) ⊆ T i ∧
      (G.induce (T i : Set (Fin n))).Connected ∧
      (G.induce ((T i ∪ (U i).biUnion live.support : Finset (Fin n)) :
        Set (Fin n))).Connected := by
    intro i hi
    let C := ryo.StableCorridors.corridor old.auxiliary old.support r
    have hself : ∀ x ∈ carrier y U i, old.support x ⊆ C x := by
      intro x hx v hv
      apply (ryo.StableCorridors.mem_corridor_iff _ _ _ _ _).2
      exact ⟨x, ryo.StableTargets.within_mono
        (ryo.StableTargets.within_refl old.auxiliary x) (Nat.zero_le r), hv⟩
    have hsrc : (U i).biUnion live.support ⊆ src i := by
      rw [hsupport]
      intro v hv
      obtain ⟨x, hx, hvx⟩ := Finset.mem_biUnion.mp hv
      exact Finset.mem_biUnion.mpr ⟨x, Finset.mem_insert_of_mem hx,
        hself x (Finset.mem_insert_of_mem hx) hvx⟩
    have hbase : live.support (y i) ⊆ T i := by
      rw [hsupport]
      exact (hself (y i) (Finset.mem_insert_self _ _)).trans
        ((Finset.subset_biUnion_of_mem C (Finset.mem_insert_self (y i) (U i))).trans
          Finset.subset_union_left)
    have hconn : (G.induce (T i : Set (Fin n))).Connected := by
      have hh := old.group_corridors_connected r (carrier y U i) (P i)
        ⟨y i, Finset.mem_insert_self (y i) (U i)⟩
        (hP i hi) (hsourceOld i hi) (hPold i hi) (hreach i hi)
      change (G.induce ((src i ∪ (P i).biUnion live.support : Finset (Fin n)) :
        Set (Fin n))).Connected
      rw [hsupport]
      simpa [src, carrier] using hh
    have hfinalEq : T i ∪ (U i).biUnion live.support = T i := by
      ext v
      constructor
      · intro hv
        rcases Finset.mem_union.mp hv with hvT | hvU
        · exact hvT
        · exact Finset.mem_union_left _ (hsrc hvU)
      · exact Finset.mem_union_left _
    refine ⟨hsourceLive i hi, hrep i hi, hbase, hconn, ?_⟩
    rw [hfinalEq]
    exact hconn
  have hfinal : ∀ i ∈ I,
      T i ∪ (U i).biUnion live.support = groupSupport src P live.support i := by
    intro i hi
    have hsrc : (U i).biUnion live.support ⊆ src i := by
      rw [hsupport]
      intro v hv
      obtain ⟨x, hx, hvx⟩ := Finset.mem_biUnion.mp hv
      apply Finset.mem_biUnion.mpr
      refine ⟨x, Finset.mem_insert_of_mem hx, ?_⟩
      apply (ryo.StableCorridors.mem_corridor_iff _ _ _ _ _).2
      exact ⟨x, ryo.StableTargets.within_mono
        (ryo.StableTargets.within_refl old.auxiliary x) (Nat.zero_le r), hvx⟩
    change (src i ∪ (P i).biUnion live.support) ∪
      (U i).biUnion live.support = src i ∪ (P i).biUnion live.support
    ext v
    constructor
    · intro hv
      rcases Finset.mem_union.mp hv with hvT | hvU
      · exact hvT
      · exact Finset.mem_union_left _ (hsrc hvU)
    · exact Finset.mem_union_left _
  exact simultaneous_groups_supports_for_conflicts live I y U P src T B L
    hL hpair hdata hfinal hB hBaway

end ryo.Planar.BagState.FamilyHistoricalCorridors
end Unit37
section Unit38
-- ryo.ChoiceFamily
open SimpleGraph
open scoped Classical
namespace ryo.Planar.ChoiceFamily

open ryo.Planar.BagState
open ryo.Planar.BagState.FamilyGroup
open ryo.Planar.BagState.FamilyHistoricalCorridors
open ryo.TargetOverlapCount

variable {n : ℕ}

theorem rep_mem (R : Finset (Fin n)) (choice : Fin n → Finset (Fin n))
    {x : Fin n} (hx : x ∈ R) : rep R choice x ∈ R := by
  classical
  have h := Finset.min'_mem (fiber R choice x)
    (⟨x, Finset.mem_filter.mpr ⟨hx, rfl⟩⟩ : (fiber R choice x).Nonempty)
  have hr := (Finset.mem_filter.mp h).1
  simpa [rep, hx, fiber] using hr

theorem rep_choice (R : Finset (Fin n)) (choice : Fin n → Finset (Fin n))
    {x : Fin n} (hx : x ∈ R) : choice (rep R choice x) = choice x := by
  classical
  have h := Finset.min'_mem (fiber R choice x)
    (⟨x, Finset.mem_filter.mpr ⟨hx, rfl⟩⟩ : (fiber R choice x).Nonempty)
  have hc := (Finset.mem_filter.mp h).2
  simpa [rep, hx, fiber] using hc

theorem rep_eq_of_choice_eq (R : Finset (Fin n))
    (choice : Fin n → Finset (Fin n))
    {x z : Fin n} (hx : x ∈ R) (hz : z ∈ R)
    (h : choice x = choice z) : rep R choice x = rep R choice z := by
  classical
  have hfiber : fiber R choice x = fiber R choice z := by
    ext w
    simp [fiber, h]
  simp only [rep, dif_pos hx, dif_pos hz]
  simp only [hfiber]

theorem rep_idempotent (R : Finset (Fin n))
    (choice : Fin n → Finset (Fin n))
    {x : Fin n} (hx : x ∈ R) :
    rep R choice (rep R choice x) = rep R choice x := by
  exact rep_eq_of_choice_eq R choice (rep_mem R choice hx) hx
    (rep_choice R choice hx)

/-- Every selected representative indexes exactly one nonempty choice fiber.
Distinct indexed carriers are disjoint, without choosing an ordering of the
distinct target sets. -/
theorem indexed_fibers
    (R : Finset (Fin n)) (choice : Fin n → Finset (Fin n)) :
    let I := indices R choice
    let U := others R choice
    (∀ i ∈ I, i ∈ R ∧ rep R choice i = i ∧ i ∉ U i) ∧
    (∀ i ∈ I, ∀ x ∈ insert i (U i), x ∈ R ∧ choice x = choice i) ∧
    (∀ i ∈ I, ∀ j ∈ I, i ≠ j →
      Disjoint (insert i (U i)) (insert j (U j))) ∧
    R = I.biUnion (fun i => insert i (U i)) := by
  classical
  let I := indices R choice
  let U := others R choice
  have hI : ∀ i ∈ I, ∃ x ∈ R, rep R choice x = i := by
    intro i hi
    exact Finset.mem_image.mp (show i ∈ R.image (rep R choice) by simpa [I, indices] using hi)
  have hrep : ∀ i ∈ I, i ∈ R ∧ rep R choice i = i := by
    intro i hi
    obtain ⟨x, hx, hxi⟩ := hI i hi
    subst i
    exact ⟨rep_mem R choice hx, rep_idempotent R choice hx⟩
  have hcarrier : ∀ i ∈ I, ∀ x, x ∈ insert i (U i) ↔
      x ∈ R ∧ rep R choice x = i := by
    intro i hi x
    constructor
    · intro hx
      rcases Finset.mem_insert.mp hx with hxi | hxU
      · subst x
        exact hrep i hi
      · change x ∈ (R.filter (fun z => rep R choice z = i)).erase i at hxU
        exact Finset.mem_filter.mp (Finset.mem_erase.mp hxU).2
    · rintro ⟨hxR, hxrep⟩
      by_cases hxi : x = i
      · subst x
        exact Finset.mem_insert_self _ _
      · apply Finset.mem_insert_of_mem
        change x ∈ (R.filter (fun z => rep R choice z = i)).erase i
        exact Finset.mem_erase.mpr ⟨hxi, Finset.mem_filter.mpr ⟨hxR, hxrep⟩⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i hi
    exact ⟨(hrep i hi).1, (hrep i hi).2, by simp [others]⟩
  · intro i hi x hx
    have hxr := (hcarrier i hi x).mp hx
    have hc := rep_choice R choice hxr.1
    rw [hxr.2] at hc
    exact ⟨hxr.1, hc.symm⟩
  · intro i hi j hj hij
    apply Finset.disjoint_left.mpr
    intro x hxi hxj
    have hix := ((hcarrier i hi x).mp hxi).2
    have hjx := ((hcarrier j hj x).mp hxj).2
    exact hij (hix.symm.trans hjx)
  · ext x
    constructor
    · intro hx
      have hi : rep R choice x ∈ I := by
        change rep R choice x ∈ R.image (rep R choice)
        exact Finset.mem_image.mpr ⟨x, hx, rfl⟩
      exact Finset.mem_biUnion.mpr ⟨rep R choice x, hi,
        (hcarrier _ hi x).mpr ⟨hx, rfl⟩⟩
    · intro hx
      obtain ⟨i, hi, hxi⟩ := Finset.mem_biUnion.mp hx
      exact ((hcarrier i hi x).mp hxi).1

/-- The carrier named by a representative is the full equality fiber of its
choice. This identity is independent of which member names that fiber. -/
theorem carrier_eq_fiber (R : Finset (Fin n))
    (choice : Fin n → Finset (Fin n))
    (i : Fin n) (hi : i ∈ indices R choice) :
    insert i (others R choice i) = fiber R choice i := by
  classical
  obtain ⟨_, hrep, _⟩ := (indexed_fibers R choice).1 i hi
  ext x
  constructor
  · intro hx
    obtain ⟨hxR, hchoice⟩ := (indexed_fibers R choice).2.1 i hi x hx
    exact Finset.mem_filter.mpr ⟨hxR, hchoice⟩
  · intro hx
    obtain ⟨hxR, hchoice⟩ := Finset.mem_filter.mp hx
    have hsame : rep R choice x = i := by
      rw [rep_eq_of_choice_eq R choice hxR
        ((indexed_fibers R choice).1 i hi).1 hchoice]
      exact hrep
    by_cases hxi : x = i
    · subst x
      exact Finset.mem_insert_self _ _
    · apply Finset.mem_insert_of_mem
      exact Finset.mem_erase.mpr ⟨hxi,
        Finset.mem_filter.mpr ⟨hxR, hsame⟩⟩

/-- The unlabelled collection of merged bags can be indexed by all sources
instead of by the least-labelled representative of each choice fiber. -/
theorem representative_bag_unions_eq_fiber_bag_unions
    (R : Finset (Fin n)) (choice : Fin n → Finset (Fin n))
    (bag : Fin n → Finset (Fin n)) :
    (indices R choice).image (fun i =>
      (insert i (others R choice i)).biUnion bag) =
    R.image (fun x => (fiber R choice x).biUnion bag) := by
  classical
  ext B
  simp only [Finset.mem_image]
  constructor
  · rintro ⟨i, hi, rfl⟩
    have hiR := ((indexed_fibers R choice).1 i hi).1
    exact ⟨i, hiR, congrArg (fun A : Finset (Fin n) => A.biUnion bag)
      (carrier_eq_fiber R choice i hi).symm⟩
  · rintro ⟨x, hx, rfl⟩
    let i := rep R choice x
    have hi : i ∈ indices R choice :=
      Finset.mem_image.mpr ⟨x, hx, rfl⟩
    have hfiber : fiber R choice i = fiber R choice x := by
      have hchoice : choice i = choice x := rep_choice R choice hx
      ext z
      simp [fiber, hchoice]
    refine ⟨i, hi, ?_⟩
    rw [carrier_eq_fiber R choice i hi, hfiber]

/-- Grouping equal nonempty target choices yields the disjoint selected
family required by the historical corridor transfer. This constructs the
family from a choice function, but the random round still must produce its
choice function and prove the quantitative estimates. -/
theorem group_equal_choices
    {G : SimpleGraph (Fin n)} (old live : State G) (r : ℕ)
    (R B : Finset (Fin n)) (choice : Fin n → Finset (Fin n))
    (L : SimpleGraph (Fin n))
    (hsupport : live.support = old.support)
    (hRold : R ⊆ old.active) (hRlive : R ⊆ live.active)
    (hchoiceNonempty : ∀ x ∈ R, (choice x).Nonempty)
    (hchoiceOld : ∀ x ∈ R, choice x ⊆ old.active)
    (hchoiceReach : ∀ x ∈ R, ∀ t ∈ choice x,
      t ∈ ryo.StableTargets.targets old.auxiliary
        (fun z q => (quotient old.H old.active old.bag).Adj z q) r x)
    (hL : L ≤ quotient live.H live.active live.bag)
    (hB : B ⊆ live.active) (hBaway : Disjoint B R) :
    let I := indices R choice
    let U := others R choice
    let src := fun i => (insert i (U i)).biUnion
      (ryo.StableCorridors.corridor old.auxiliary old.support r)
    ∃ (Q : State G) (f : Fin n → Fin n),
      Q.H = live.H ∧
      Q.active = I ∪ (live.active \ R) ∧
      (∀ i ∈ I,
        Q.support i = groupSupport src choice live.support i ∧
        Q.mass i = live.mass i + ∑ x ∈ U i, live.mass x) ∧
      (∀ b ∈ B, Q.support b = live.support b ∧ Q.mass b = live.mass b) ∧
      (∀ p, p ∉ R → f p = p) ∧
      (∀ i ∈ I, ∀ p ∈ insert i (U i), f p = i) ∧
      (∀ p q, live.marked.Adj p q → f p ≠ f q → Q.marked.Adj (f p) (f q)) ∧
      (∀ p q, L.Adj p q → f p ≠ f q → Q.marked.Adj (f p) (f q)) ∧
      (∀ p ∈ live.active, f p ∈ Q.active ∧ live.bag p ⊆ Q.bag (f p)) ∧
      Q.marked = ryo.Planar.BagState.MarkedPushforward.pushMarked
        (live.marked ⊔ L) f := by
  classical
  let I := indices R choice
  let U := others R choice
  let src := fun i => (insert i (U i)).biUnion
    (ryo.StableCorridors.corridor old.auxiliary old.support r)
  obtain ⟨hrep, hcarrier, hpair, hunion⟩ := indexed_fibers R choice
  have hsourceOld : ∀ i ∈ I, carrier (fun j => j) U i ⊆ old.active := by
    intro i hi x hx
    exact hRold (hcarrier i hi x (by simpa [carrier] using hx)).1
  have hsourceLive : ∀ i ∈ I, carrier (fun j => j) U i ⊆ live.active := by
    intro i hi x hx
    exact hRlive (hcarrier i hi x (by simpa [carrier] using hx)).1
  have hpair' : ∀ i ∈ I, ∀ j ∈ I, i ≠ j →
      Disjoint (carrier (fun j => j) U i) (carrier (fun j => j) U j) := by
    intro i hi j hj hij
    exact hpair i hi j hj hij
  have hreach : ∀ i ∈ I, ∀ x ∈ carrier (fun j => j) U i,
      ∀ t ∈ choice i,
      t ∈ ryo.StableTargets.targets old.auxiliary
        (fun z q => (quotient old.H old.active old.bag).Adj z q) r x := by
    intro i hi x hx t ht
    have hxr := hcarrier i hi x (by simpa [carrier] using hx)
    rw [← hxr.2] at ht
    exact hchoiceReach x hxr.1 t ht
  have hBaway' : Disjoint B (I.biUnion (carrier (fun j => j) U)) := by
    have heq : I.biUnion (carrier (fun j => j) U) = R := by
      change (indices R choice).biUnion
        (fun i => insert i (others R choice i)) = R
      exact hunion.symm
    rw [heq]
    exact hBaway
  obtain ⟨Q, f, hH, hactive, hgroup, hstable, hout, hin, hmark, hselected, hbagmap, hmarkEq⟩ :=
    simultaneous_groups_from_historical_corridors old live r I
      (fun j => j) U choice B L hsupport hL hpair'
      hsourceOld hsourceLive (fun i hi => (hrep i hi).2.2)
      (fun i hi => hchoiceNonempty i (hrep i hi).1)
      (fun i hi => hchoiceOld i (hrep i hi).1)
      hreach hB hBaway'
  refine ⟨Q, f, hH, ?_, ?_, hstable, ?_, ?_, hmark, hselected, hbagmap, hmarkEq⟩
  · have heq : I.biUnion (carrier (fun j => j) U) = R := by
      change (indices R choice).biUnion
        (fun i => insert i (others R choice i)) = R
      exact hunion.symm
    have himage : I.image (fun j => j) = I := by
      ext x; simp
    rw [himage, heq] at hactive
    exact hactive
  · intro i hi
    exact hgroup i hi

  · intro p hp
    have heq : I.biUnion (carrier (fun j => j) U) = R := by
      change (indices R choice).biUnion
        (fun i => insert i (others R choice i)) = R
      exact hunion.symm
    exact hout p (by simpa only [heq] using hp)
  · intro i hi p hp
    exact hin i hi p (by simpa only [carrier] using hp)

end ryo.Planar.ChoiceFamily
end Unit38
section Unit39
-- ryo.BagMassRigidity
open Finset SimpleGraph
open scoped Classical BigOperators
namespace ryo.Planar.BagState.BagMassRigidity

open ryo.Planar.BagState

variable {n : ℕ} {G : SimpleGraph (Fin n)}

/-- Original-degree mass detects every vertex of a bag, since each vertex has
strictly positive weight. -/
theorem bag_eq_of_subset_and_mass (S Q : State G) (x : Fin n)
    (hsub : S.bag x ⊆ Q.bag x) (hmass : S.mass x = Q.mass x) :
    S.bag x = Q.bag x := by
  classical
  by_contra hne
  have hss : S.bag x ⊂ Q.bag x := Finset.ssubset_iff_subset_ne.mpr
    ⟨hsub, hne⟩
  obtain ⟨v, hvQ, hvS⟩ := Finset.exists_of_ssubset hss
  have hlt : S.mass x < Q.mass x := by
    unfold State.mass
    exact Finset.sum_lt_sum_of_subset hsub hvQ hvS (by omega)
      (fun _ _ _ => Nat.zero_le _)
  omega

/-- If the mass of a merged bag is exactly the sum of the source masses,
inclusions of all source bags force the exact union formula. -/
theorem merged_bag_eq_of_mass (S Q : State G) (y : Fin n)
    (U : Finset (Fin n))
    (hy : y ∈ S.active) (hU : U ⊆ S.active) (hyU : y ∉ U)
    (hsubY : S.bag y ⊆ Q.bag y)
    (hsubU : ∀ x ∈ U, S.bag x ⊆ Q.bag y)
    (hmass : Q.mass y = S.mass y + ∑ x ∈ U, S.mass x) :
    Q.bag y = S.bag y ∪ U.biUnion S.bag := by
  classical
  have hsub : S.bag y ∪ U.biUnion S.bag ⊆ Q.bag y := by
    apply Finset.union_subset hsubY
    intro v hv
    obtain ⟨x, hx, hvx⟩ := Finset.mem_biUnion.mp hv
    exact hsubU x hx hvx
  have hdisj : Disjoint (S.bag y) (U.biUnion S.bag) := by
    apply Finset.disjoint_left.mpr
    intro v hv hvU
    obtain ⟨x, hx, hvx⟩ := Finset.mem_biUnion.mp hvU
    exact hyU ((S.bag_unique hy (hU hx) hv hvx) ▸ hx)
  have hpair : (↑U : Set (Fin n)).PairwiseDisjoint S.bag := by
    intro a ha b hb hab
    exact S.disjoint a (hU ha) b (hU hb) hab
  have hsum : (S.bag y ∪ U.biUnion S.bag).sum (fun v => 1 + G.degree v) =
      Q.mass y := by
    rw [Finset.sum_union hdisj, Finset.sum_biUnion hpair]
    simpa only [State.mass] using hmass.symm
  by_contra hne
  have hss : S.bag y ∪ U.biUnion S.bag ⊂ Q.bag y :=
    Finset.ssubset_iff_subset_ne.mpr ⟨hsub, Ne.symm hne⟩
  obtain ⟨v, hvQ, hvS⟩ := Finset.exists_of_ssubset hss
  have hlt : (S.bag y ∪ U.biUnion S.bag).sum (fun v => 1 + G.degree v) <
      (Q.bag y).sum (fun v => 1 + G.degree v) :=
    Finset.sum_lt_sum_of_subset hsub hvQ hvS
      (by omega : 0 < 1 + G.degree v) (fun _ _ _ => Nat.zero_le _)
  change _ < Q.mass y at hlt
  rw [hsum] at hlt
  exact (lt_irrefl _) hlt

/-- The quantitative family interface already determines the exact bags of
the actual final state. No second choice of a merge witness is needed. -/
theorem exact_bags_of_family_mass (S Q : State G)
    (R I : Finset (Fin n)) (U : Fin n → Finset (Fin n))
    (f : Fin n → Fin n)
    (hR : R ⊆ S.active)
    (hI : ∀ i ∈ I, i ∈ R ∧ i ∉ U i)
    (hU : ∀ i ∈ I, U i ⊆ R)
    (hin : ∀ i ∈ I, ∀ p ∈ insert i (U i), f p = i)
    (hmap : ∀ p ∈ S.active, S.bag p ⊆ Q.bag (f p))
    (hmass : ∀ i ∈ I,
      Q.mass i = S.mass i + ∑ p ∈ U i, S.mass p)
    (hstableMass : ∀ b ∈ S.active \ R, Q.mass b = S.mass b)
    (hout : ∀ p, p ∉ R → f p = p) :
    (∀ i ∈ I, Q.bag i = S.bag i ∪ (U i).biUnion S.bag) ∧
    (∀ b ∈ S.active \ R, Q.bag b = S.bag b) := by
  classical
  constructor
  · intro i hi
    have hiR := (hI i hi).1
    apply merged_bag_eq_of_mass S Q i (U i)
      (hR hiR) (fun p hp => hR (hU i hi hp)) (hI i hi).2
    · simpa only [hin i hi i (Finset.mem_insert_self _ _)] using
        hmap i (hR hiR)
    · intro p hp
      simpa only [hin i hi p (Finset.mem_insert_of_mem hp)] using
        hmap p (hR (hU i hi hp))
    · exact hmass i hi
  · intro b hb
    have hbS := (Finset.mem_sdiff.mp hb).1
    have hbR := (Finset.mem_sdiff.mp hb).2
    have hsub : S.bag b ⊆ Q.bag b := by
      simpa only [hout b hbR] using hmap b hbS
    exact (bag_eq_of_subset_and_mass S Q b hsub
      (hstableMass b hb).symm).symm

end ryo.Planar.BagState.BagMassRigidity
end Unit39
section Unit40
-- ryo.ChoicePhysicalBags
open Finset SimpleGraph
open scoped Classical
namespace ryo.Planar.ChoiceFamily

open ryo.Planar.BagState

variable {n : ℕ} {G : SimpleGraph (Fin n)}

/-- Exact bag equations identify the actual merge output with an intrinsically
indexed family of physical bags. -/
theorem physicalBags_eq_actual (S M : State G) (R : Finset (Fin n))
    (choice : Fin n → Finset (Fin n))
    (hactive : M.active = indices R choice ∪ (S.active \ R))
    (hmerged : ∀ i ∈ indices R choice,
      M.bag i = S.bag i ∪ (others R choice i).biUnion S.bag)
    (hstable : ∀ b ∈ S.active \ R, M.bag b = S.bag b) :
    M.active.image M.bag = physicalBags S R choice := by
  classical
  rw [hactive, Finset.image_union]
  unfold physicalBags
  have hleft : (indices R choice).image M.bag =
      R.image (fun x => (fiber R choice x).biUnion S.bag) := by
    calc
      (indices R choice).image M.bag =
          (indices R choice).image (fun i =>
            (insert i (others R choice i)).biUnion S.bag) := by
              apply Finset.image_congr
              intro i hi
              rw [hmerged i hi]
              simp only [Finset.biUnion_insert]
      _ = _ := representative_bag_unions_eq_fiber_bag_unions R choice S.bag
  have hright : (S.active \ R).image M.bag =
      (S.active \ R).image S.bag := by
    apply Finset.image_congr
    intro b hb
    exact hstable b hb
  rw [hleft, hright, Finset.union_comm]

end ryo.Planar.ChoiceFamily
end Unit40
section Unit43
-- ryo.SamplingCount
namespace ryo.SamplingCount

open Finset
open scoped Classical

theorem sample_count {W : Type*} [Fintype W] [DecidableEq W]
    (I J : Finset W) (hij : Disjoint I J) :
    ((Finset.univ.powerset).filter (fun S => I ⊆ S ∧ Disjoint S J)).card =
      2 ^ (Fintype.card W - I.card - J.card) := by
  let A : Finset W := Finset.univ \ (I ∪ J)
  have hA : Disjoint A I := by
    apply Finset.disjoint_left.mpr
    intro v hvA hvI
    exact (Finset.mem_sdiff.mp hvA).2 (Finset.mem_union.mpr (Or.inl hvI))
  have hEq :
      (Finset.univ.powerset).filter (fun S => I ⊆ S ∧ Disjoint S J) =
        A.powerset.image (fun T => T ∪ I) := by
    ext S
    simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_image]
    constructor
    · rintro ⟨_, hIS, hSJ⟩
      refine ⟨S \ I, ?_, ?_⟩
      · intro v hv
        have hvS := (Finset.mem_sdiff.mp hv).1
        have hvI := (Finset.mem_sdiff.mp hv).2
        have hvJ : v ∉ J := Finset.disjoint_left.mp hSJ hvS
        exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, by
          intro hU
          rcases Finset.mem_union.mp hU with h | h
          · exact hvI h
          · exact hvJ h⟩
      · exact Finset.sdiff_union_of_subset hIS
    · rintro ⟨T, hTA, rfl⟩
      refine ⟨Finset.subset_univ _, Finset.subset_union_right, ?_⟩
      apply Finset.disjoint_left.mpr
      intro v hvU hvJ
      rcases Finset.mem_union.mp hvU with hvT | hvI
      · exact (Finset.mem_sdiff.mp (hTA hvT)).2
          (Finset.mem_union.mpr (Or.inr hvJ))
      · exact (Finset.disjoint_left.mp hij hvI hvJ)
  have hinj : Set.InjOn (fun T : Finset W => T ∪ I) (↑A.powerset : Set (Finset W)) := by
    intro T hT T' hT' hEq'
    have hDT : Disjoint T I :=
      Finset.disjoint_of_subset_left (Finset.mem_powerset.mp hT) hA
    have hDT' : Disjoint T' I :=
      Finset.disjoint_of_subset_left (Finset.mem_powerset.mp hT') hA
    calc
      T = (T ∪ I) \ I := (Finset.union_sdiff_cancel_right hDT).symm
      _ = (T' ∪ I) \ I := by simpa only using congrArg (· \ I) hEq'
      _ = T' := Finset.union_sdiff_cancel_right hDT'
  rw [hEq, Finset.card_image_of_injOn hinj, Finset.card_powerset]
  have hAcard : A.card = Fintype.card W - (I.card + J.card) := by
    change (Finset.univ \ (I ∪ J)).card = _
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _)]
    rw [Finset.card_univ, Finset.card_union_of_disjoint hij]
  rw [hAcard]
  congr 1
  omega

/-- Uniform sampling satisfies a denominator-free lower bound for any
prescribed independent set and its forbidden neighbors. -/
theorem sample_count_fraction {W : Type*} [Fintype W] [DecidableEq W]
    (I J : Finset W) (hij : Disjoint I J) (B : ℕ)
    (hB : I.card + J.card ≤ B) :
    2 ^ (Fintype.card W) ≤
      2 ^ B * ((Finset.univ.powerset).filter
        (fun S => I ⊆ S ∧ Disjoint S J)).card := by
  rw [sample_count I J hij]
  have hsize : I.card + J.card ≤ Fintype.card W := by
    have hunion : (I ∪ J).card ≤ Fintype.card W := by
      simpa only [Finset.card_univ] using
        (Finset.card_le_card (Finset.subset_univ (I ∪ J)))
    rwa [Finset.card_union_of_disjoint hij] at hunion
  have hpow : 2 ^ (I.card + J.card) * 2 ^ (Fintype.card W - I.card - J.card) =
      2 ^ (Fintype.card W) := by
    rw [← pow_add]
    congr 1
    omega
  have hmon : 2 ^ (I.card + J.card) ≤ 2 ^ B := pow_le_pow_right₀ (by omega) hB
  rw [← hpow]
  exact Nat.mul_le_mul_right _ hmon

/-- A sampled vertex is retained when no conflict neighbor is sampled. -/
def sampledRetained {W : Type*} [Fintype W] [DecidableEq W]
    (C : SimpleGraph W) (S : Finset W) (x : W) : Prop :=
  x ∈ S ∧ Disjoint S (C.neighborFinset x)

/-- Two nonconflicting vertices survive independent half-sampling together
with probability at least `2 ^ (-2 * (D + 1))`, expressed by counting. -/
theorem pair_retained_fraction {W : Type*} [Fintype W] [DecidableEq W]
    (C : SimpleGraph W) (D : ℕ) (hdeg : ∀ z, C.degree z ≤ D)
    (x y : W) (hxy : ¬ C.Adj x y) :
    2 ^ (Fintype.card W) ≤
      2 ^ (2 * (D + 1)) *
        ((Finset.univ.powerset).filter
          (fun S => sampledRetained C S x ∧ sampledRetained C S y)).card := by
  classical
  let I : Finset W := {x, y}
  let J : Finset W := C.neighborFinset x ∪ C.neighborFinset y
  have hIJ : Disjoint I J := by
    apply Finset.disjoint_left.mpr
    intro z hzI hzJ
    have hzI' : z = x ∨ z = y := by simpa [I] using hzI
    have hzJ' : C.Adj x z ∨ C.Adj y z := by
      simpa [J, SimpleGraph.mem_neighborFinset] using hzJ
    rcases hzI' with hzx | hzy
    · rw [hzx] at hzJ'
      rcases hzJ' with h | h
      · exact C.irrefl h
      · exact hxy h.symm
    · rw [hzy] at hzJ'
      rcases hzJ' with h | h
      · exact hxy h
      · exact C.irrefl h
  have hIcard : I.card ≤ 2 := by
    simp only [I]
    exact (Finset.card_insert_le _ _).trans (by simp)
  have hJcard : J.card ≤ 2 * D := by
    calc
      J.card ≤ (C.neighborFinset x).card + (C.neighborFinset y).card :=
        Finset.card_union_le _ _
      _ ≤ 2 * D := by
        rw [SimpleGraph.card_neighborFinset_eq_degree,
          SimpleGraph.card_neighborFinset_eq_degree]
        have hxdeg := hdeg x
        have hydeg := hdeg y
        omega
  have hB : I.card + J.card ≤ 2 * (D + 1) := by omega
  have hcount := sample_count_fraction I J hIJ (2 * (D + 1)) hB
  have hevent :
      (Finset.univ.powerset).filter
        (fun S => I ⊆ S ∧ Disjoint S J) =
      (Finset.univ.powerset).filter
        (fun S => sampledRetained C S x ∧ sampledRetained C S y) := by
    ext S
    simp only [Finset.mem_filter, Finset.mem_powerset]
    simp [sampledRetained, I, J]
    simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff]
    tauto
  rwa [hevent] at hcount

end ryo.SamplingCount
end Unit43
section Unit46
-- PlaneEuler433.RotationCore
/-
Adapted for Lean 4.33.1 from formal-papers/PaperLib/Combinatorics (Apache-2.0).
StructuralDecomposition/ThomassenPlanarMap.lean 53–61 and
GraphMinor/PlanarClosedWalk/RotationMap.lean 34–1203.
Changes: combine the dart reversal helper and the rotation core, replace imports,
drop later Euler inequality and heredity, use a non-module file.
-/








namespace SimpleGraph
open Equiv in

@[simp]
theorem dartSymmPerm_apply {V : Type*} (G : SimpleGraph V) (d : G.Dart) :
    G.dartSymmPerm d = d.symm := rfl

/-! ### 1. Permutation Cycle-Count Algebra -/

section PermOrbitCount

variable {α : Type*}


lemma permOrbitCount_def (f : Equiv.Perm α) :
    permOrbitCount f = Nat.card (Quotient (Equiv.Perm.SameCycle.setoid f)) := rfl

/-- Orbit count is invariant under conjugation by an equivalence. -/
theorem permOrbitCount_congr {β : Type*} (e : α ≃ β) (f : Equiv.Perm α) :
    permOrbitCount (e.permCongr f) = permOrbitCount f := by
  unfold permOrbitCount
  refine Nat.card_congr ?_
  refine Equiv.ofBijective (Quotient.map' e.symm fun x y h ↦ ?_) ⟨?_, ?_⟩
  · rcases h with ⟨k, rfl⟩
    refine ⟨k, ?_⟩
    have h1 : (e.permCongr f) ^ k = e.permCongr (f ^ k) :=
      (map_zpow (Equiv.permCongrHom e) f k).symm
    rw [h1]; simp [Equiv.permCongr_apply]
  · intro q₁ q₂ hq
    refine Quotient.inductionOn₂ q₁ q₂ (fun x y h ↦ ?_) hq
    apply Quotient.sound
    rcases Quotient.exact h with ⟨k, hk⟩
    refine ⟨k, ?_⟩
    have h1 : (e.permCongr f) ^ k = e.permCongr (f ^ k) :=
      (map_zpow (Equiv.permCongrHom e) f k).symm
    rw [h1]; simp [Equiv.permCongr_apply, hk]
  · intro q
    refine Quotient.inductionOn q fun x ↦ ⟨⟦e x⟧, Quotient.sound (by simp)⟩

/-- Orbit count of the identity permutation equals `Nat.card α`. -/
@[simp] theorem permOrbitCount_one : permOrbitCount (1 : Equiv.Perm α) = Nat.card α := by
  unfold permOrbitCount
  refine Nat.card_congr ?_
  refine Equiv.ofBijective (Quotient.lift id fun _ _ h ↦ Equiv.Perm.sameCycle_one.mp h)
    ⟨?_, fun x ↦ ⟨⟦x⟧, rfl⟩⟩
  intro q₁ q₂ hq
  exact Quotient.inductionOn₂ q₁ q₂
    (fun _ _ h ↦ Quotient.sound (Equiv.Perm.sameCycle_one.mpr h)) hq

/-- Adding a `2`-cycle `{a, b}` disjoint from `S` increases the orbit count by `1`. -/
theorem permOrbitCount_add_twoCycle [Finite α] (f : Equiv.Perm α) {S : Set α}
    (hS : ∀ x, f x ∈ S ↔ x ∈ S) {a b : α} (hab : f a = b) (hba : f b = a)
    (huniv : S = ({a, b} : Set α)ᶜ) :
    permOrbitCount f = permOrbitCount (f.subtypePerm hS) + 1 := by
  classical
  let Q := Quotient (Equiv.Perm.SameCycle.setoid f)
  let QS := Quotient (Equiv.Perm.SameCycle.setoid (f.subtypePerm hS))
  have _ : Finite Q := Quotient.finite _
  have _ : Finite QS := Quotient.finite _
  have haS : a ∉ S := by rw [huniv]; simp
  have hbS : b ∉ S := by rw [huniv]; simp
  have hpow_ab : ∀ k : ℤ, (f ^ k) a = a ∨ (f ^ k) a = b := by
    intro k
    have hnat : ∀ n : ℕ, (f ^ n) a = a ∨ (f ^ n) a = b := by
      intro n; induction n with
      | zero => exact Or.inl rfl
      | succ n ih =>
        rw [pow_succ', Equiv.Perm.mul_apply]
        rcases ih with h | h <;> rw [h]
        · exact Or.inr hab
        · exact Or.inl hba
    have hinv_a : f⁻¹ a = b := (Equiv.Perm.inv_eq_iff_eq).mpr hba.symm
    have hinv_b : f⁻¹ b = a := (Equiv.Perm.inv_eq_iff_eq).mpr hab.symm
    cases k with
    | ofNat n => simpa using hnat n
    | negSucc n =>
      have hneg : ∀ m : ℕ, ((f⁻¹) ^ m) a = a ∨ ((f⁻¹) ^ m) a = b := by
        intro m; induction m with
        | zero => exact Or.inl rfl
        | succ m ih =>
          rw [pow_succ', Equiv.Perm.mul_apply]
          rcases ih with h | h <;> rw [h]
          · exact Or.inr hinv_a
          · exact Or.inl hinv_b
      simpa [zpow_negSucc, inv_pow] using hneg (n + 1)
  let ι : QS ⊕ Unit → Q := Sum.elim
    (Quotient.map' Subtype.val fun _ _ h ↦ Equiv.Perm.sameCycle_subtypePerm.mp h)
    (fun _ ↦ ⟦a⟧)
  have hbij : Function.Bijective ι := by
    refine ⟨?_, ?_⟩
    · rintro (q₁ | ⟨⟩) (q₂ | ⟨⟩) h
      · refine Quotient.inductionOn₂ q₁ q₂ (fun _ _ hxy ↦ ?_) h
        exact congrArg Sum.inl (Quotient.sound (Equiv.Perm.sameCycle_subtypePerm.mpr
          (Quotient.exact hxy)))
      · refine Quotient.inductionOn q₁ (fun x hx ↦ ?_) h
        obtain ⟨k, hk⟩ := (Quotient.exact hx).symm
        rcases hpow_ab k with h1 | h1
        · exact (haS (h1 ▸ hk ▸ x.2)).elim
        · exact (hbS (h1 ▸ hk ▸ x.2)).elim
      · refine Quotient.inductionOn q₂ (fun y hy ↦ ?_) h
        obtain ⟨k, hk⟩ := Quotient.exact hy
        rcases hpow_ab k with h1 | h1
        · exact (haS (h1 ▸ hk ▸ y.2)).elim
        · exact (hbS (h1 ▸ hk ▸ y.2)).elim
      · rfl
    · intro q
      refine Quotient.inductionOn q fun x ↦ ?_
      by_cases hxa : x = a
      · exact ⟨Sum.inr (), by subst hxa; rfl⟩
      · by_cases hxb : x = b
        · exact ⟨Sum.inr (), by subst hxb; exact Quotient.sound ⟨1, by simpa using hab⟩⟩
        · have hxS : x ∈ S := by rw [huniv]; simp [hxa, hxb]
          exact ⟨Sum.inl ⟦⟨x, hxS⟩⟧, rfl⟩
  have hcard := Nat.card_congr (Equiv.ofBijective ι hbij)
  rw [Nat.card_sum, Nat.card_unique (α := Unit)] at hcard
  exact hcard.symm

/-- Minimal positive iterate hitting `y` from `x` in a finite permutation orbit. -/
private lemma exists_min_pos_pow_eq [Finite α] {f : Equiv.Perm α} {x y : α}
    (h : f.SameCycle x y) (hne : x ≠ y) :
    ∃ m : ℕ, 0 < m ∧ (f ^ m) x = y ∧
      ∀ k : ℕ, 0 < k → k < m → (f ^ k) x ≠ x ∧ (f ^ k) x ≠ y := by
  classical
  have hex : ∃ n : ℕ, 0 < n ∧ (f ^ n) x = y := by
    obtain ⟨n, hn⟩ := h.exists_nat_pow_eq
    rcases Nat.eq_zero_or_pos n with rfl | hpos
    · exact (hne hn).elim
    · exact ⟨n, hpos, hn⟩
  let m := Nat.find hex
  obtain ⟨hm_pos, hm_eq⟩ := Nat.find_spec hex
  refine ⟨m, hm_pos, hm_eq, fun k hk_pos hk_lt ↦
    ⟨?_, fun hky ↦ Nat.find_min hex hk_lt ⟨hk_pos, hky⟩⟩⟩
  intro hkx
  have hsub : (f ^ (m - k)) x = y := by
    have hadd : k + (m - k) = m := Nat.add_sub_of_le hk_lt.le
    calc (f ^ (m - k)) x = (f ^ (m - k)) ((f ^ k) x) := by rw [hkx]
      _ = (f ^ (m - k + k)) x := by rw [pow_add, Equiv.Perm.mul_apply]
      _ = (f ^ m) x := by rw [Nat.add_comm, hadd]
      _ = y := hm_eq
  exact Nat.find_min hex (Nat.sub_lt hm_pos hk_pos) ⟨Nat.sub_pos_of_lt hk_lt, hsub⟩

/-- Orbit description of `Equiv.swap a b * f` when `a ≠ b` lie in the same cycle of `f`:
the single `f`-cycle splits cleanly into two disjoint `(swap a b * f)`-cycles. -/
theorem swap_mul_split_orbits [Finite α] [DecidableEq α] {f : Equiv.Perm α} {a b : α}
    (hne : a ≠ b) (hsc : f.SameCycle a b) :
    let f' := Equiv.swap a b * f
    ¬ f'.SameCycle a b ∧
    (∀ x, f.SameCycle a x ↔ f'.SameCycle a x ∨ f'.SameCycle b x) ∧
    (∀ x y, ¬ f.SameCycle a x → (f'.SameCycle x y ↔ f.SameCycle x y)) := by
  intro f'
  obtain ⟨m, hm_pos, hm_eq, hm_min⟩ := exists_min_pos_pow_eq hsc hne
  obtain ⟨n, hn_pos, hn_eq, hn_min⟩ := exists_min_pos_pow_eq hsc.symm hne.symm
  have hiter : ∀ (u v : α) (L : ℕ), 0 < L → (f ^ L) u = v →
      Equiv.swap a b v = u →
      (∀ z, z ≠ u → z ≠ v → Equiv.swap a b z = z) →
      (∀ k, 0 < k → k < L → (f ^ k) u ≠ u ∧ (f ^ k) u ≠ v) →
      (∀ k, (f' ^ k) u = (f ^ (k % L)) u) ∧
        (∀ x, f'.SameCycle u x ↔ ∃ k < L, (f ^ k) u = x) := by
    intro u v L hL_pos hL_eq hsw hfix hL_min
    have hstep : ∀ k, k < L → (f' ^ k) u = (f ^ k) u := by
      intro k; induction k with
      | zero => intro _; rfl
      | succ k ih =>
        intro hkL
        rw [pow_succ', Equiv.Perm.mul_apply, ih (Nat.lt_of_succ_lt hkL)]
        have hne_uv := hL_min (k + 1) (Nat.succ_pos k) hkL
        have hfk : f ((f ^ k) u) = (f ^ (k + 1)) u := by
          rw [pow_succ', Equiv.Perm.mul_apply]
        change Equiv.swap a b (f ((f ^ k) u)) = (f ^ (k + 1)) u
        rw [hfk]
        exact hfix _ hne_uv.1 hne_uv.2
    have hper : (f' ^ L) u = u := by
      cases L with
      | zero => omega
      | succ L' =>
        rw [pow_succ', Equiv.Perm.mul_apply, hstep L' (Nat.lt_succ_self L')]
        have hfk : f ((f ^ L') u) = (f ^ (L' + 1)) u := by
          rw [pow_succ', Equiv.Perm.mul_apply]
        change Equiv.swap a b (f ((f ^ L') u)) = u
        rw [hfk, hL_eq, hsw]
    have hmod : ∀ k : ℕ, (f' ^ k) u = (f ^ (k % L)) u := by
      intro k
      have hmul : ∀ q : ℕ, (f' ^ (L * q)) u = u := by
        intro q; induction q with
        | zero => simp
        | succ q ih =>
          rw [Nat.mul_succ, pow_add, Equiv.Perm.mul_apply, hper, ih]
      have hdiv : k = k % L + L * (k / L) := by
        have := Nat.div_add_mod k L; omega
      conv_lhs => rw [hdiv, pow_add, Equiv.Perm.mul_apply, hmul (k / L)]
      exact hstep (k % L) (Nat.mod_lt k hL_pos)
    refine ⟨hmod, fun x ↦ ⟨fun hx ↦ ?_, ?_⟩⟩
    · obtain ⟨k, hk⟩ := hx.exists_nat_pow_eq
      exact ⟨k % L, Nat.mod_lt k hL_pos, (hmod k).symm.trans hk⟩
    · rintro ⟨k, hkL, rfl⟩
      exact ⟨(k : ℤ), by simpa using hstep k hkL⟩
  have ha_orb := hiter a b m hm_pos hm_eq (Equiv.swap_apply_right a b)
    (fun _ h1 h2 ↦ Equiv.swap_apply_of_ne_of_ne h1 h2) hm_min
  have hb_orb := hiter b a n hn_pos hn_eq (Equiv.swap_apply_left a b)
    (fun _ h1 h2 ↦ Equiv.swap_apply_of_ne_of_ne h2 h1) hn_min
  have hnot_sc : ¬ f'.SameCycle a b := by
    intro h
    obtain ⟨k, hkm, hkeq⟩ := (ha_orb.2 b).mp h
    rcases Nat.eq_zero_or_pos k with rfl | hkpos
    · exact hne hkeq
    · exact (hm_min k hkpos hkm).2 hkeq
  have hmem_iff : ∀ x, f.SameCycle a x ↔ f'.SameCycle a x ∨ f'.SameCycle b x := by
    intro x; constructor
    · intro hax
      obtain ⟨r, hr⟩ := hax.exists_nat_pow_eq
      have hper_f : (f ^ (m + n)) a = a := by
        rw [Nat.add_comm, pow_add, Equiv.Perm.mul_apply, hm_eq, hn_eq]
      have hmul_f : ∀ q : ℕ, (f ^ ((m + n) * q)) a = a := by
        intro q; induction q with
        | zero => simp
        | succ q ih =>
          rw [Nat.mul_succ, pow_add, Equiv.Perm.mul_apply, hper_f, ih]
      have hr' : (f ^ (r % (m + n))) a = x := by
        have hdiv : r = r % (m + n) + (m + n) * (r / (m + n)) := by
          have := Nat.div_add_mod r (m + n); omega
        rw [← hr]; conv_rhs => rw [hdiv, pow_add, Equiv.Perm.mul_apply, hmul_f]
      have hlt : r % (m + n) < m + n := Nat.mod_lt r (by omega)
      by_cases hrm : r % (m + n) < m
      · exact Or.inl ((ha_orb.2 x).mpr ⟨r % (m + n), hrm, hr'⟩)
      · refine Or.inr ((hb_orb.2 x).mpr ⟨r % (m + n) - m, by omega, ?_⟩)
        rw [← hm_eq, ← Equiv.Perm.mul_apply, ← pow_add]
        have : r % (m + n) - m + m = r % (m + n) := by omega
        rwa [this]
    · rintro (hax | hbx)
      · obtain ⟨k, -, rfl⟩ := (ha_orb.2 x).mp hax
        exact ⟨(k : ℤ), by simp⟩
      · obtain ⟨k, -, rfl⟩ := (hb_orb.2 x).mp hbx
        exact hsc.trans ⟨(k : ℤ), by simp⟩
  have houtside : ∀ x y, ¬ f.SameCycle a x → (f'.SameCycle x y ↔ f.SameCycle x y) := by
    intro x y hnot
    have hpow_eq : ∀ k : ℕ, (f' ^ k) x = (f ^ k) x := by
      intro k; induction k with
      | zero => rfl
      | succ k ih =>
        rw [pow_succ', Equiv.Perm.mul_apply, ih]
        have hfk : f ((f ^ k) x) = (f ^ (k + 1)) x := by
          rw [pow_succ', Equiv.Perm.mul_apply]
        change Equiv.swap a b (f ((f ^ k) x)) = (f ^ (k + 1)) x
        rw [hfk]
        have hna : (f ^ (k + 1)) x ≠ a := fun h ↦
          hnot (Equiv.Perm.SameCycle.symm ⟨((k + 1 : ℕ) : ℤ), by rw [zpow_natCast]; exact h⟩)
        have hnb : (f ^ (k + 1)) x ≠ b := fun h ↦
          hnot (hsc.trans
            (Equiv.Perm.SameCycle.symm ⟨((k + 1 : ℕ) : ℤ), by rw [zpow_natCast]; exact h⟩))
        exact Equiv.swap_apply_of_ne_of_ne hna hnb
    constructor
    · intro h; obtain ⟨k, hk⟩ := h.exists_nat_pow_eq
      exact ⟨(k : ℤ), by simpa [hpow_eq k] using hk⟩
    · intro h; obtain ⟨k, hk⟩ := h.exists_nat_pow_eq
      exact ⟨(k : ℤ), by simpa [← hpow_eq k] using hk⟩
  exact ⟨hnot_sc, hmem_iff, houtside⟩

/-- Multiplying a permutation by a transposition of two distinct elements in the same cycle
increases the orbit count by `1`. -/
theorem permOrbitCount_swap_mul_of_sameCycle [Finite α] [DecidableEq α] {f : Equiv.Perm α}
    {a b : α} (hne : a ≠ b) (hsc : f.SameCycle a b) :
    permOrbitCount (Equiv.swap a b * f) = permOrbitCount f + 1 := by
  classical
  let f' := Equiv.swap a b * f
  obtain ⟨hnot_sc, hmem, hout⟩ := swap_mul_split_orbits hne hsc
  let Q := Quotient (Equiv.Perm.SameCycle.setoid f)
  let Q' := Quotient (Equiv.Perm.SameCycle.setoid f')
  have _ : Finite Q := Quotient.finite _
  have _ : Finite Q' := Quotient.finite _
  let mapQ : Q → Q' := Quotient.lift
    (fun x ↦ if f.SameCycle a x then (⟦a⟧ : Q') else (⟦x⟧ : Q'))
    (fun x y hxy ↦ by
      by_cases hx : f.SameCycle a x
      · have hy : f.SameCycle a y := hx.trans hxy
        simp [hx, hy]
      · have hy : ¬ f.SameCycle a y := fun hy ↦ hx (hy.trans hxy.symm)
        simp only [hx, hy, ↓reduceIte]
        exact Quotient.sound ((hout x y hx).mpr hxy))
  let ι : Q ⊕ Unit → Q' := Sum.elim mapQ (fun _ ↦ ⟦b⟧)
  have hbij : Function.Bijective ι := by
    refine ⟨?_, ?_⟩
    · rintro (q₁ | ⟨⟩) (q₂ | ⟨⟩) h
      · refine Quotient.inductionOn₂ q₁ q₂ (fun x y hxy ↦ ?_) h
        simp only [ι, Sum.elim_inl, mapQ, Quotient.lift_mk] at hxy
        by_cases hx : f.SameCycle a x <;> by_cases hy : f.SameCycle a y
        · exact congrArg Sum.inl (Quotient.sound (hx.symm.trans hy))
        · simp only [hx, hy, ↓reduceIte] at hxy
          exact (hy ((hmem y).mpr (Or.inl (Quotient.exact hxy)))).elim
        · simp only [hx, hy, ↓reduceIte] at hxy
          exact (hx ((hmem x).mpr (Or.inl (Quotient.exact hxy).symm))).elim
        · simp only [hx, hy, ↓reduceIte] at hxy
          exact congrArg Sum.inl (Quotient.sound ((hout x y hx).mp (Quotient.exact hxy)))
      · refine Quotient.inductionOn q₁ (fun x hx ↦ ?_) h
        simp only [ι, Sum.elim_inl, Sum.elim_inr, mapQ, Quotient.lift_mk] at hx
        by_cases hax : f.SameCycle a x
        · simp only [hax, ↓reduceIte] at hx
          exact (hnot_sc (Quotient.exact hx)).elim
        · simp only [hax, ↓reduceIte] at hx
          exact (hax ((hmem x).mpr (Or.inr (Quotient.exact hx).symm))).elim
      · refine Quotient.inductionOn q₂ (fun y hy ↦ ?_) h
        simp only [ι, Sum.elim_inl, Sum.elim_inr, mapQ, Quotient.lift_mk] at hy
        by_cases hay : f.SameCycle a y
        · simp only [hay, ↓reduceIte] at hy
          exact (hnot_sc (Quotient.exact hy).symm).elim
        · simp only [hay, ↓reduceIte] at hy
          exact (hay ((hmem y).mpr (Or.inr (Quotient.exact hy)))).elim
      · rfl
    · intro q'
      refine Quotient.inductionOn q' fun x ↦ ?_
      by_cases hax : f.SameCycle a x
      · rcases (hmem x).mp hax with h1 | h2
        · exact ⟨Sum.inl ⟦a⟧, by
            simp only [ι, Sum.elim_inl, mapQ, Quotient.lift_mk, Equiv.Perm.SameCycle.rfl,
              ↓reduceIte]
            exact Quotient.sound h1⟩
        · exact ⟨Sum.inr (), Quotient.sound h2⟩
      · exact ⟨Sum.inl ⟦x⟧, by simp [ι, mapQ, hax]⟩
  have hcard := Nat.card_congr (Equiv.ofBijective ι hbij)
  rw [Nat.card_sum, Nat.card_unique (α := Unit)] at hcard
  exact hcard.symm

/-- Multiplying a permutation by a transposition of two elements in different cycles merges those
two cycles and decreases the orbit count by `1`. -/
theorem permOrbitCount_swap_mul_of_not_sameCycle [Finite α] [DecidableEq α] {f : Equiv.Perm α}
    {a b : α} (hnot : ¬ f.SameCycle a b) :
    permOrbitCount (Equiv.swap a b * f) + 1 = permOrbitCount f ∧
      (Equiv.swap a b * f).SameCycle a b := by
  classical
  have hne : a ≠ b := fun h ↦ hnot (h ▸ Equiv.Perm.SameCycle.rfl)
  let g := Equiv.swap a b * f
  have hfg : Equiv.swap a b * g = f := by
    simp [g, ← mul_assoc]
  have hgab : g.SameCycle a b := by
    have hex : ∃ n : ℕ, 0 < n ∧ (f ^ n) a = a := by
      have hord : 0 < orderOf f := orderOf_pos f
      exact ⟨orderOf f, hord, by rw [pow_orderOf_eq_one]; rfl⟩
    let L := Nat.find hex
    obtain ⟨hL_pos, hL_eq⟩ := Nat.find_spec hex
    have hstep : ∀ k, k < L → (g ^ k) a = (f ^ k) a := by
      intro k; induction k with
      | zero => intro _; rfl
      | succ k ih =>
        intro hkL
        rw [pow_succ', Equiv.Perm.mul_apply, ih (Nat.lt_of_succ_lt hkL)]
        have hfk : f ((f ^ k) a) = (f ^ (k + 1)) a := by
          rw [pow_succ', Equiv.Perm.mul_apply]
        change Equiv.swap a b (f ((f ^ k) a)) = (f ^ (k + 1)) a
        rw [hfk]
        have hna : (f ^ (k + 1)) a ≠ a := fun h ↦ Nat.find_min hex hkL ⟨Nat.succ_pos k, h⟩
        have hnb : (f ^ (k + 1)) a ≠ b := fun h ↦
          hnot ⟨((k + 1 : ℕ) : ℤ), by rw [zpow_natCast]; exact h⟩
        exact Equiv.swap_apply_of_ne_of_ne hna hnb
    refine ⟨(L : ℤ), ?_⟩
    cases hL : L with
    | zero => omega
    | succ L' =>
      change (g ^ (L' + 1)) a = b
      rw [pow_succ', Equiv.Perm.mul_apply, hstep L' (by omega)]
      have hfk : f ((f ^ L') a) = (f ^ (L' + 1)) a := by
        rw [pow_succ', Equiv.Perm.mul_apply]
      change Equiv.swap a b (f ((f ^ L') a)) = b
      rw [hfk, ← hL, hL_eq, Equiv.swap_apply_left]
  have hcnt := permOrbitCount_swap_mul_of_sameCycle hne hgab
  rw [hfg] at hcnt
  exact ⟨hcnt.symm, hgab⟩

end PermOrbitCount

/-! ### 2. Combinatorial Rotation Systems on Simple Graphs -/

section RotationSchemeDefs

variable {V W : Type*}

@[simp] lemma dartSymmPerm_symm (G : SimpleGraph V) :
    (dartSymmPerm G).symm = dartSymmPerm G := rfl



@[simp] lemma RotationScheme.facePerm_apply {G : SimpleGraph V} (R : G.RotationScheme)
    (d : G.Dart) : R.facePerm d = R.rot d.symm := rfl

lemma RotationScheme.fst_facePerm {G : SimpleGraph V} (R : G.RotationScheme)
    (d : G.Dart) : (R.facePerm d).fst = d.snd := R.fst_rot d.symm

@[simp] lemma RotationScheme.fst_rot_symm {G : SimpleGraph V} (R : G.RotationScheme)
    (d : G.Dart) : (R.rot.symm d).fst = d.fst := by
  have h := R.fst_rot (R.rot.symm d)
  rw [Equiv.apply_symm_apply] at h
  exact h.symm

/-- Global reversal `R.rev` of a rotation system (inverting the cyclic order at every vertex). -/
def RotationScheme.rev {G : SimpleGraph V} (R : G.RotationScheme) : G.RotationScheme where
  rot := R.rot⁻¹
  fst_rot d := R.fst_rot_symm d
  sameCycle_of_fst_eq h := Equiv.Perm.sameCycle_inv.mpr (R.sameCycle_of_fst_eq h)

@[simp] lemma RotationScheme.rev_rot {G : SimpleGraph V} (R : G.RotationScheme) :
    R.rev.rot = R.rot⁻¹ := rfl

@[simp] lemma RotationScheme.rev_rev {G : SimpleGraph V} (R : G.RotationScheme) :
    R.rev.rev = R := by
  apply RotationScheme.ext
  exact inv_inv R.rot

/-- Graph isomorphism induced by equality of graphs on the same vertex type. -/
def isoOfEq {G H : SimpleGraph V} (h : G = H) : G ≃g H where
  toEquiv := Equiv.refl V
  map_rel_iff' := by subst h; simp

/-- Dart equivalence induced by a graph isomorphism. -/
def Iso.dartEquiv {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    G.Dart ≃ H.Dart where
  toFun d := ⟨(e d.fst, e d.snd), e.map_adj_iff.mpr d.adj⟩
  invFun d := ⟨(e.symm d.fst, e.symm d.snd), e.symm.map_adj_iff.mpr d.adj⟩
  left_inv d := Dart.ext _ _ (by simp)
  right_inv d := Dart.ext _ _ (by simp)

@[simp] lemma Iso.dartEquiv_fst {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) (d : G.Dart) :
    (e.dartEquiv d).fst = e d.fst := rfl

@[simp] lemma Iso.dartEquiv_snd {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) (d : G.Dart) :
    (e.dartEquiv d).snd = e d.snd := rfl

@[simp] lemma Iso.dartEquiv_symm_dart {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    (d : G.Dart) : (e.dartEquiv d).symm = e.dartEquiv d.symm := rfl

/-- Pushforward of a rotation system along a graph isomorphism. -/
def Iso.mapRotationScheme {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    (R : G.RotationScheme) : H.RotationScheme where
  rot := e.dartEquiv.permCongr R.rot
  fst_rot d := by
    simp only [Equiv.permCongr_apply, Iso.dartEquiv_fst, R.fst_rot]
    exact e.apply_symm_apply d.fst
  sameCycle_of_fst_eq {d₁ d₂} h := by
    have h1 : (e.dartEquiv.symm d₁).fst = (e.dartEquiv.symm d₂).fst := by
      change e.symm d₁.fst = e.symm d₂.fst; rw [h]
    obtain ⟨k, hk⟩ := R.sameCycle_of_fst_eq h1
    refine ⟨k, ?_⟩
    have hpow : (e.dartEquiv.permCongr R.rot) ^ k = e.dartEquiv.permCongr (R.rot ^ k) :=
      (map_zpow (Equiv.permCongrHom e.dartEquiv) R.rot k).symm
    rw [hpow]; simp [Equiv.permCongr_apply, hk]

/-- Face permutation commutes with `Iso.mapRotationScheme`. -/
lemma Iso.facePerm_mapRotationScheme {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    (R : G.RotationScheme) :
    (e.mapRotationScheme R).facePerm = e.dartEquiv.permCongr R.facePerm := by
  apply Equiv.ext; intro d
  simp only [RotationScheme.facePerm_apply, Iso.mapRotationScheme, Equiv.permCongr_apply]
  have hs : e.dartEquiv.symm d.symm = (e.dartEquiv.symm d).symm := rfl
  rw [hs]

/-- Equivalence between darts of `G.deleteEdges {e}` and darts of `G` with `d.edge ≠ e`. -/
def deleteEdgeDartEquiv (G : SimpleGraph V) (e : Sym2 V) :
    (G.deleteEdges {e}).Dart ≃ {d : G.Dart // d.edge ≠ e} where
  toFun d := ⟨⟨d.toProd, (deleteEdges_adj.mp d.adj).1⟩, (deleteEdges_adj.mp d.adj).2⟩
  invFun d := ⟨d.1.toProd, deleteEdges_adj.mpr ⟨d.1.adj, d.2⟩⟩
  left_inv _ := Dart.ext _ _ rfl
  right_inv _ := Subtype.ext (Dart.ext _ _ rfl)

@[simp] lemma deleteEdgeDartEquiv_fst (G : SimpleGraph V) (e : Sym2 V)
    (d : (G.deleteEdges {e}).Dart) : (deleteEdgeDartEquiv G e d).1.fst = d.fst := rfl

@[simp] lemma deleteEdgeDartEquiv_snd (G : SimpleGraph V) (e : Sym2 V)
    (d : (G.deleteEdges {e}).Dart) : (deleteEdgeDartEquiv G e d).1.snd = d.snd := rfl

/-- Removing a single element `x` from a permutation orbit `f` via `Equiv.swap x (f x) * f` fixes
`x` and preserves transitivity on the rest of `x`'s orbit (as well as every other orbit). -/
private lemma swap_apply_mul_orbit {α : Type*} [DecidableEq α]
    (f : Equiv.Perm α) (x : α) :
    let f₁ := Equiv.swap x (f x) * f
    f₁ x = x ∧
    (∀ y, y ≠ x → f₁ y ≠ x) ∧
    (∀ y, f y ≠ x → y ≠ x → f₁ y = f y) ∧
    (∀ y z, y ≠ x → z ≠ x → f.SameCycle y z → f₁.SameCycle y z) := by
  intro f₁
  have hfix : f₁ x = x := by
    change Equiv.swap x (f x) (f x) = x; exact Equiv.swap_apply_right x (f x)
  have hne_x : ∀ y, y ≠ x → f₁ y ≠ x := fun y hy h ↦ hy (f₁.injective (h.trans hfix.symm))
  have hagree : ∀ y, f y ≠ x → y ≠ x → f₁ y = f y := by
    intro y hfy hy
    change Equiv.swap x (f x) (f y) = f y
    exact Equiv.swap_apply_of_ne_of_ne hfy (fun h ↦ hy (f.injective h))
  have hstep : ∀ y, y ≠ x → f y ≠ x → f₁.SameCycle y (f y) := by
    intro y hy hfy
    exact ⟨1, by simpa using hagree y hfy hy⟩
  have hjump : f x ≠ x → f₁.SameCycle (f⁻¹ x) (f x) := by
    intro hfx
    refine ⟨1, ?_⟩
    change Equiv.swap x (f x) (f (f.symm x)) = f x
    rw [f.apply_symm_apply, Equiv.swap_apply_left]
  refine ⟨hfix, hne_x, hagree, fun y z hy hz hyz ↦ ?_⟩
  have hnat_sc : ∀ k : ℕ, ∀ u, u ≠ x → (f ^ k) u ≠ x → f₁.SameCycle u ((f ^ k) u) := by
    intro k
    induction k using Nat.strongRecOn with
    | ind k ih =>
      intro u hu hfk
      cases k with
      | zero => exact Equiv.Perm.SameCycle.rfl
      | succ m =>
        by_cases hprev : (f ^ m) u = x
        · have hfx : f x ≠ x := fun h ↦ hfk (by rw [pow_succ', Equiv.Perm.mul_apply, hprev, h])
          cases m with
          | zero => exact (hu hprev).elim
          | succ m' =>
            have hm' : (f ^ m') u ≠ x := fun h ↦ by
              have hstep' : f ((f ^ m') u) = (f ^ (m' + 1)) u := by
                rw [pow_succ', Equiv.Perm.mul_apply]
              rw [h] at hstep'
              exact hfx (hstep'.trans hprev)
            have hinv : (f ^ m') u = f⁻¹ x := by
              apply f.injective
              change f ((f ^ m') u) = f (f.symm x)
              rw [f.apply_symm_apply]
              have hstep' : f ((f ^ m') u) = (f ^ (m' + 1)) u := by
                rw [pow_succ', Equiv.Perm.mul_apply]
              rw [hstep']; exact hprev
            have h1 := ih m' (by omega) u hu hm'
            have h2 : f₁.SameCycle ((f ^ m') u) (f x) := hinv ▸ hjump hfx
            have h3 : (f ^ (m' + 1 + 1)) u = f x := by
              rw [pow_succ', Equiv.Perm.mul_apply, hprev]
            exact h3 ▸ h1.trans h2
        · have hstep' : f ((f ^ m) u) = (f ^ (m + 1)) u := by
            rw [pow_succ', Equiv.Perm.mul_apply]
          exact hstep' ▸ (ih m (by omega) u hu hprev).trans (hstep _ hprev (hstep'.symm ▸ hfk))
  rcases hyz with ⟨k, rfl⟩
  cases k with
  | ofNat n => exact hnat_sc n y hy hz
  | negSucc n =>
    have hpos : (f ^ (n + 1)) ((f ^ Int.negSucc n) y) = y := by
      change (f ^ ((n + 1 : ℕ) : ℤ)) ((f ^ (-(n + 1 : ℤ))) y) = y
      rw [← Equiv.Perm.mul_apply, ← zpow_add]; simp
    have hsc := (hnat_sc (n + 1) ((f ^ Int.negSucc n) y) hz (hpos.symm ▸ hy)).symm
    rwa [hpos] at hsc

/-- Raw ambient rotation permutation obtained from `R` by detaching dart `d₁` and `d₁.symm`. -/
noncomputable def deleteEdgeAmbientRot [DecidableEq V] {G : SimpleGraph V}
    (R : G.RotationScheme) (d₁ : G.Dart) : Equiv.Perm G.Dart :=
  Equiv.swap d₁.symm (R.rot d₁.symm) * (Equiv.swap d₁ (R.rot d₁) * R.rot)

lemma deleteEdgeAmbientRot_props [DecidableEq V] {G : SimpleGraph V}
    (R : G.RotationScheme) (d₁ : G.Dart) :
    let r₂ := deleteEdgeAmbientRot R d₁
    r₂ d₁ = d₁ ∧ r₂ d₁.symm = d₁.symm ∧
    (∀ d : G.Dart, (r₂ d).fst = d.fst) ∧
    (∀ d : G.Dart, (r₂ d).edge ≠ d₁.edge ↔ d.edge ≠ d₁.edge) ∧
    (∀ {x y : G.Dart}, x.edge ≠ d₁.edge → y.edge ≠ d₁.edge → x.fst = y.fst →
      r₂.SameCycle x y) := by
  intro r₂
  let r₁ := Equiv.swap d₁ (R.rot d₁) * R.rot
  have h1 := swap_apply_mul_orbit R.rot d₁
  have h2 := swap_apply_mul_orbit r₁ d₁.symm
  have hne_symm : d₁.symm ≠ d₁ := d₁.symm_ne
  have hfst_ne : d₁.symm.fst ≠ d₁.fst := d₁.snd_ne_fst
  have hr₁_symm : r₁ d₁.symm = R.rot d₁.symm := by
    apply h1.2.2.1 d₁.symm
    · intro h; exact hfst_ne ((R.fst_rot d₁.symm).symm.trans (congrArg (fun d : G.Dart ↦ d.fst) h))
    · exact hne_symm
  have hr₂_eq : r₂ = Equiv.swap d₁.symm (r₁ d₁.symm) * r₁ := by
    simp only [r₂, deleteEdgeAmbientRot, r₁, hr₁_symm]
  have hr₂_d₁ : r₂ d₁ = d₁ := by
    rw [hr₂_eq]
    have hne1 : r₁ d₁ ≠ d₁.symm := by rw [h1.1]; exact hne_symm.symm
    have := h2.2.2.1 d₁ hne1 hne_symm.symm
    rw [this, h1.1]
  have hr₂_d₂ : r₂ d₁.symm = d₁.symm := by
    rw [hr₂_eq]; exact h2.1
  have hfst_r₁ : ∀ d : G.Dart, (r₁ d).fst = d.fst := by
    intro d
    change (Equiv.swap d₁ (R.rot d₁) (R.rot d)).fst = d.fst
    by_cases h : R.rot d = d₁
    · rw [h, Equiv.swap_apply_left]
      exact (R.fst_rot d₁).trans ((congrArg (fun x : G.Dart ↦ x.fst) h).symm.trans (R.fst_rot d))
    · by_cases h' : R.rot d = R.rot d₁
      · rw [h', Equiv.swap_apply_right]
        exact (R.fst_rot d₁).symm.trans
          ((congrArg (fun x : G.Dart ↦ x.fst) h').symm.trans (R.fst_rot d))
      · rw [Equiv.swap_apply_of_ne_of_ne h h']; exact R.fst_rot d
  have hfst_r₂ : ∀ d : G.Dart, (r₂ d).fst = d.fst := by
    intro d; rw [hr₂_eq]
    change (Equiv.swap d₁.symm (r₁ d₁.symm) (r₁ d)).fst = d.fst
    by_cases h : r₁ d = d₁.symm
    · rw [h, Equiv.swap_apply_left]
      exact (hfst_r₁ d₁.symm).trans
        ((congrArg (fun x : G.Dart ↦ x.fst) h).symm.trans (hfst_r₁ d))
    · by_cases h' : r₁ d = r₁ d₁.symm
      · rw [h', Equiv.swap_apply_right]
        exact (hfst_r₁ d₁.symm).symm.trans
          ((congrArg (fun x : G.Dart ↦ x.fst) h').symm.trans (hfst_r₁ d))
      · rw [Equiv.swap_apply_of_ne_of_ne h h']; exact hfst_r₁ d
  have hpres : ∀ d : G.Dart, (r₂ d).edge ≠ d₁.edge ↔ d.edge ≠ d₁.edge := by
    intro d
    simp only [ne_eq, dart_edge_eq_iff, not_or]
    exact ⟨fun ⟨ha, hb⟩ ↦ ⟨fun h ↦ ha (h ▸ hr₂_d₁), fun h ↦ hb (h ▸ hr₂_d₂)⟩,
      fun ⟨ha, hb⟩ ↦ ⟨fun h ↦ ha (r₂.injective (h.trans hr₂_d₁.symm)),
        fun h ↦ hb (r₂.injective (h.trans hr₂_d₂.symm))⟩⟩
  refine ⟨hr₂_d₁, hr₂_d₂, hfst_r₂, hpres, fun {x y} hx hy hfst ↦ ?_⟩
  have hx' : x ≠ d₁ ∧ x ≠ d₁.symm := not_or.mp (mt (dart_edge_eq_iff x d₁).mpr hx)
  have hy' : y ≠ d₁ ∧ y ≠ d₁.symm := not_or.mp (mt (dart_edge_eq_iff y d₁).mpr hy)
  have hsc₁ : r₁.SameCycle x y := h1.2.2.2 x y hx'.1 hy'.1 (R.sameCycle_of_fst_eq hfst)
  rw [hr₂_eq]
  exact h2.2.2.2 x y hx'.2 hy'.2 hsc₁

/-- Rotation system induced on `G.deleteEdges {d₁.edge}` by detaching the dart `d₁` and `d₁.symm`.
-/
noncomputable def RotationScheme.deleteEdgeDart {G : SimpleGraph V}
    (R : G.RotationScheme) (d₁ : G.Dart) : (G.deleteEdges {d₁.edge}).RotationScheme := by
  classical
  let hP := deleteEdgeAmbientRot_props R d₁
  let subPerm : Equiv.Perm {d : G.Dart // d.edge ≠ d₁.edge} :=
    (deleteEdgeAmbientRot R d₁).subtypePerm hP.2.2.2.1
  let e := deleteEdgeDartEquiv G d₁.edge
  refine ⟨e.symm.permCongr subPerm, fun d ↦ ?_, fun {x y} hfst ↦ ?_⟩
  · change (deleteEdgeAmbientRot R d₁ (e d).1).fst = d.fst
    exact hP.2.2.1 (e d).1
  · have hsc := hP.2.2.2.2 (e x).2 (e y).2 hfst
    have hscSub : subPerm.SameCycle (e x) (e y) := Equiv.Perm.sameCycle_subtypePerm.mpr hsc
    obtain ⟨k, hk⟩ := hscSub
    refine ⟨k, ?_⟩
    have hpow : (e.symm.permCongr subPerm) ^ k = e.symm.permCongr (subPerm ^ k) :=
      (map_zpow (Equiv.permCongrHom e.symm) subPerm k).symm
    rw [hpow]; simp [Equiv.permCongr_apply, hk]

/-- Rotation system induced on `G.deleteEdges {e}` for an arbitrary pair `e : Sym2 V`. -/
noncomputable def RotationScheme.deleteEdge {G : SimpleGraph V}
    (R : G.RotationScheme) (e : Sym2 V) : (G.deleteEdges {e}).RotationScheme := by
  classical
  by_cases he : ∃ d : G.Dart, d.edge = e
  · let d₁ := he.choose
    have hd₁ : d₁.edge = e := he.choose_spec
    exact (isoOfEq (by rw [hd₁])).mapRotationScheme (R.deleteEdgeDart d₁)
  · have hEq : G = G.deleteEdges {e} := by
      ext u v; simp only [deleteEdges_adj, Set.mem_singleton_iff, iff_self_and]
      intro hadj hse; exact he ⟨⟨(u, v), hadj⟩, hse⟩
    exact (isoOfEq hEq).mapRotationScheme R

/-- Face permutation of `R.deleteEdgeDart d₁` matches the restriction of the ambient face
permutation `swap d₁.symm (R.rot d₁.symm) * swap d₁ (R.rot d₁) * R.facePerm`. -/
lemma RotationScheme.facePerm_deleteEdgeDart_eq [DecidableEq V] {G : SimpleGraph V}
    (R : G.RotationScheme) (d₁ : G.Dart) :
    let φ₂ : Equiv.Perm G.Dart :=
      Equiv.swap d₁.symm (R.rot d₁.symm) * (Equiv.swap d₁ (R.rot d₁) * R.facePerm)
    (∀ d : G.Dart, (φ₂ d).edge ≠ d₁.edge ↔ d.edge ≠ d₁.edge) ∧
    φ₂ d₁ = d₁.symm ∧ φ₂ d₁.symm = d₁ ∧
    (R.deleteEdgeDart d₁).facePerm =
      (deleteEdgeDartEquiv G d₁.edge).symm.permCongr
        (φ₂.subtypePerm (by
          intro d
          have hP := deleteEdgeAmbientRot_props R d₁
          have hφ₂ : φ₂ = deleteEdgeAmbientRot R d₁ * dartSymmPerm G := by
            simp only [φ₂, deleteEdgeAmbientRot, RotationScheme.facePerm, mul_assoc]
          rw [hφ₂, Equiv.Perm.mul_apply, dartSymmPerm_apply, hP.2.2.2.1, Dart.edge_symm])) := by
  intro φ₂
  have hP := deleteEdgeAmbientRot_props R d₁
  have hφ₂ : φ₂ = deleteEdgeAmbientRot R d₁ * dartSymmPerm G := by
    simp only [φ₂, deleteEdgeAmbientRot, RotationScheme.facePerm, mul_assoc]
  have hpres : ∀ d : G.Dart, (φ₂ d).edge ≠ d₁.edge ↔ d.edge ≠ d₁.edge := fun d ↦ by
    rw [hφ₂, Equiv.Perm.mul_apply, dartSymmPerm_apply, hP.2.2.2.1, Dart.edge_symm]
  refine ⟨hpres, ?_, ?_, ?_⟩
  · rw [hφ₂, Equiv.Perm.mul_apply, dartSymmPerm_apply]; exact hP.2.1
  · rw [hφ₂, Equiv.Perm.mul_apply, dartSymmPerm_apply, Dart.symm_symm]; exact hP.1
  · apply Equiv.ext; intro d
    simp only [RotationScheme.facePerm_apply, RotationScheme.deleteEdgeDart, Equiv.permCongr_apply,
      Equiv.symm_symm, Equiv.Perm.subtypePerm_apply]
    apply Dart.ext
    change (@deleteEdgeAmbientRot V (Classical.decEq V) G R d₁
        (deleteEdgeDartEquiv G d₁.edge d.symm).1).toProd =
      (φ₂ (deleteEdgeDartEquiv G d₁.edge d).1).toProd
    rw [hφ₂, Equiv.Perm.mul_apply, dartSymmPerm_apply]
    have hdec : @deleteEdgeAmbientRot V (Classical.decEq V) G R d₁ =
        deleteEdgeAmbientRot R d₁ := by
      congr 1; exact Subsingleton.elim _ _
    rw [hdec]
    rfl

end RotationSchemeDefs

/-! ### 3. Finite Euler Characteristic and Edge-Deletion Identities -/

section EulerCharacteristic

variable {V W : Type*}






lemma isPlanarMap_iff {G : SimpleGraph V} (R : G.RotationScheme) :
    R.IsPlanarMap ↔ R.eulerChar = 2 * (compCount G : ℤ) := Iff.rfl

/-- Graph isomorphism invariance of `isoCount`, `compCount`, `faceCount`, `eulerChar`, and
`RotationScheme.IsPlanarMap`. -/
theorem Iso.isoCount_eq {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    isoCount G = isoCount H := by
  unfold isoCount
  refine Nat.card_congr
    { toFun := fun ⟨v, hv⟩ ↦ ⟨e v, fun w h ↦ hv (e.symm w) (by
        have := e.symm.map_adj_iff.mpr h; rwa [e.symm_apply_apply] at this)⟩
      invFun := fun ⟨w, hw⟩ ↦ ⟨e.symm w, fun v h ↦ hw (e v) (by
        have := e.map_adj_iff.mpr h; rwa [e.apply_symm_apply] at this)⟩
      left_inv := fun ⟨v, _⟩ ↦ Subtype.ext (e.symm_apply_apply v)
      right_inv := fun ⟨w, _⟩ ↦ Subtype.ext (e.apply_symm_apply w) }

theorem Iso.compCount_eq {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    compCount G = compCount H := by
  unfold compCount
  refine Nat.card_congr
    { toFun := ConnectedComponent.map e.toHom
      invFun := ConnectedComponent.map e.symm.toHom
      left_inv := fun c ↦ by
        refine ConnectedComponent.ind (fun v ↦ ?_) c
        simp [ConnectedComponent.map_mk]
      right_inv := fun c ↦ by
        refine ConnectedComponent.ind (fun v ↦ ?_) c
        simp [ConnectedComponent.map_mk] }

theorem Iso.faceCount_mapRotationScheme {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    (R : G.RotationScheme) : (e.mapRotationScheme R).faceCount = R.faceCount := by
  unfold RotationScheme.faceCount
  rw [e.facePerm_mapRotationScheme, permOrbitCount_congr, e.isoCount_eq]

theorem Iso.eulerChar_mapRotationScheme {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    (R : G.RotationScheme) : (e.mapRotationScheme R).eulerChar = R.eulerChar := by
  unfold RotationScheme.eulerChar
  have hV : Nat.card W = Nat.card V := Nat.card_congr e.toEquiv.symm
  have hE : Nat.card H.edgeSet = Nat.card G.edgeSet := by
    refine Nat.card_congr
      { toFun := fun ⟨s, hs⟩ ↦ ⟨Sym2.map e.symm s, by
          induction s using Sym2.ind with | _ x y => exact e.symm.map_adj_iff.mpr hs⟩
        invFun := fun ⟨s, hs⟩ ↦ ⟨Sym2.map e s, by
          induction s using Sym2.ind with | _ x y => exact e.map_adj_iff.mpr hs⟩
        left_inv := fun ⟨s, _⟩ ↦ Subtype.ext (by
          induction s using Sym2.ind with | _ x y => simp)
        right_inv := fun ⟨s, _⟩ ↦ Subtype.ext (by
          induction s using Sym2.ind with | _ x y => simp) }
  rw [hV, hE, e.faceCount_mapRotationScheme]

theorem Iso.isPlanarMap_mapRotationScheme {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    {R : G.RotationScheme} : (e.mapRotationScheme R).IsPlanarMap ↔ R.IsPlanarMap := by
  simp only [isPlanarMap_iff, e.eulerChar_mapRotationScheme, e.compCount_eq]

/-- Reversing a rotation system preserves `faceCount`, `eulerChar`, and
`RotationScheme.IsPlanarMap`. -/
theorem RotationScheme.faceCount_rev {G : SimpleGraph V} (R : G.RotationScheme) :
    R.rev.faceCount = R.faceCount := by
  unfold RotationScheme.faceCount
  congr 1
  have hconj : R.rev.facePerm = (dartSymmPerm G).permCongr R.facePerm⁻¹ := by
    apply Equiv.ext; intro d
    simp only [RotationScheme.facePerm, RotationScheme.rev_rot, Equiv.permCongr_apply,
      Equiv.Perm.mul_apply, dartSymmPerm_apply, dartSymmPerm_symm, mul_inv_rev]
    have hinv : (dartSymmPerm G)⁻¹ = dartSymmPerm G := rfl
    rw [hinv]; rfl
  rw [hconj, permOrbitCount_congr]
  unfold permOrbitCount
  refine Nat.card_congr ?_
  refine Equiv.ofBijective
    (Quotient.map' id fun _ _ h ↦ Equiv.Perm.sameCycle_inv.mp h) ⟨?_, ?_⟩
  · intro q₁ q₂ hq
    exact Quotient.inductionOn₂ q₁ q₂
      (fun _ _ h ↦ Quotient.sound (Equiv.Perm.sameCycle_inv.mpr (Quotient.exact h))) hq
  · intro q; exact Quotient.inductionOn q fun x ↦ ⟨⟦x⟧, rfl⟩

theorem RotationScheme.isPlanarMap_rev {G : SimpleGraph V} {R : G.RotationScheme} :
    R.rev.IsPlanarMap ↔ R.IsPlanarMap := by
  simp only [isPlanarMap_iff, RotationScheme.eulerChar, R.faceCount_rev]

/-- On the empty graph `⊥`, every rotation system has `χ = 2 |V| = 2 c(⊥)` and is planar. -/
theorem isPlanarMap_bot (R : (⊥ : SimpleGraph V).RotationScheme) :
    R.IsPlanarMap := by
  classical
  have hD : IsEmpty (⊥ : SimpleGraph V).Dart := ⟨fun d ↦ d.adj⟩
  have hE : IsEmpty (⊥ : SimpleGraph V).edgeSet := ⟨fun e ↦ by
    obtain ⟨s, hs⟩ := e
    induction s using Sym2.ind with | _ x y => exact hs⟩
  have hOrb : permOrbitCount R.facePerm = 0 := by
    unfold permOrbitCount
    have : IsEmpty (Quotient (Equiv.Perm.SameCycle.setoid R.facePerm)) :=
      ⟨fun q ↦ Quotient.inductionOn q hD.false⟩
    exact Nat.card_of_isEmpty
  have hIso : isoCount (⊥ : SimpleGraph V) = Nat.card V :=
    Nat.card_congr ⟨Subtype.val, fun v ↦ ⟨v, fun _ h ↦ h⟩, fun ⟨_, _⟩ ↦ rfl, fun _ ↦ rfl⟩
  have hComp : compCount (⊥ : SimpleGraph V) = Nat.card V := by
    unfold compCount
    refine (Nat.card_congr (Equiv.ofBijective (fun v ↦ (⊥ : SimpleGraph V).connectedComponentMk v)
      ⟨?_, ?_⟩)).symm
    · intro u v h
      obtain ⟨p⟩ := ConnectedComponent.exact h
      cases p with
      | nil => rfl
      | cons hadj _ => exact False.elim hadj
    · intro c; exact ConnectedComponent.ind (fun v ↦ ⟨v, rfl⟩) c
  have hE0 : Nat.card (⊥ : SimpleGraph V).edgeSet = 0 := Nat.card_of_isEmpty
  rw [isPlanarMap_iff, RotationScheme.eulerChar, RotationScheme.faceCount, hOrb, zero_add, hIso,
    hComp, hE0]
  omega

/-- Exact change in `isoCount` when deleting an edge `d₁.edge`: increases by `1` for each endpoint
whose degree in `G` was `1` (equivalently `R.rot d₁ = d₁` or `R.rot d₁.symm = d₁.symm`). -/
private lemma isoCount_deleteEdgeDart [Finite V] [DecidableEq V] {G : SimpleGraph V}
    (R : G.RotationScheme) (d₁ : G.Dart) :
    isoCount (G.deleteEdges {d₁.edge}) =
      isoCount G + (if R.rot d₁ = d₁ then 1 else 0) +
        (if R.rot d₁.symm = d₁.symm then 1 else 0) := by
  classical
  have hiso_iff : ∀ v : V, (∀ w, ¬ (G.deleteEdges {d₁.edge}).Adj v w) ↔
      (∀ w, ¬ G.Adj v w) ∨ (v = d₁.fst ∧ R.rot d₁ = d₁) ∨
        (v = d₁.snd ∧ R.rot d₁.symm = d₁.symm) := by
    intro v; constructor
    · intro hv
      by_cases hG : ∀ w, ¬ G.Adj v w
      · exact Or.inl hG
      · push Not at hG; obtain ⟨w, hvw⟩ := hG
        have hse : s(v, w) = d₁.edge := by
          by_contra hne; exact hv w (deleteEdges_adj.mpr ⟨hvw, hne⟩)
        have hmem : v = d₁.fst ∨ v = d₁.snd := by
          rcases Sym2.eq_iff.mp hse with ⟨rfl, _⟩ | ⟨rfl, _⟩
          · exact Or.inl rfl
          · exact Or.inr rfl
        rcases hmem with rfl | rfl
        · refine Or.inr (Or.inl ⟨rfl, ?_⟩)
          have hwd : (R.rot d₁).snd = d₁.snd := by
            by_contra hne
            have hse' : s(d₁.fst, (R.rot d₁).snd) ≠ d₁.edge := by
              intro heq
              rcases Sym2.eq_iff.mp heq with ⟨_, h2⟩ | ⟨h1, _⟩
              · exact hne h2
              · exact d₁.fst_ne_snd h1
            exact hv (R.rot d₁).snd
              (deleteEdges_adj.mpr ⟨(R.fst_rot d₁) ▸ (R.rot d₁).adj, hse'⟩)
          exact Dart.ext _ _ (Prod.ext (R.fst_rot d₁) hwd)
        · refine Or.inr (Or.inr ⟨rfl, ?_⟩)
          have hwd : (R.rot d₁.symm).snd = d₁.fst := by
            by_contra hne
            have hse' : s(d₁.snd, (R.rot d₁.symm).snd) ≠ d₁.edge := by
              intro heq
              rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨_, h2⟩
              · exact d₁.snd_ne_fst h1
              · exact hne h2
            have hadj : G.Adj d₁.snd (R.rot d₁.symm).snd := by
              have hfst : (R.rot d₁.symm).fst = d₁.snd := R.fst_rot d₁.symm
              rw [← hfst]; exact (R.rot d₁.symm).adj
            exact hv (R.rot d₁.symm).snd (deleteEdges_adj.mpr ⟨hadj, hse'⟩)
          exact Dart.ext _ _ (Prod.ext (R.fst_rot d₁.symm) hwd)
    · rintro (hG | ⟨rfl, hfix⟩ | ⟨rfl, hfix⟩) w hdel
      · exact hG w (deleteEdges_adj.mp hdel).1
      · obtain ⟨hvw, hne⟩ := deleteEdges_adj.mp hdel
        have hsc := R.sameCycle_of_fst_eq (d₁ := d₁) (d₂ := ⟨(d₁.fst, w), hvw⟩) rfl
        have heq := hsc.eq_of_left hfix
        exact hne (congrArg Dart.edge heq.symm)
      · obtain ⟨hvw, hne⟩ := deleteEdges_adj.mp hdel
        have hsc := R.sameCycle_of_fst_eq (d₁ := d₁.symm) (d₂ := ⟨(d₁.snd, w), hvw⟩) rfl
        have heq := hsc.eq_of_left hfix
        exact hne ((congrArg Dart.edge heq.symm).trans d₁.edge_symm)
  let S0 : Set V := {v | ∀ w, ¬ G.Adj v w}
  let S1 : Set V := {v | v = d₁.fst ∧ R.rot d₁ = d₁}
  let S2 : Set V := {v | v = d₁.snd ∧ R.rot d₁.symm = d₁.symm}
  have hU : {v : V | ∀ w, ¬ (G.deleteEdges {d₁.edge}).Adj v w} = (S0 ∪ S1) ∪ S2 := by
    ext v; simp only [S0, S1, S2, Set.mem_union, Set.mem_ofPred_eq, hiso_iff]; tauto
  have hdisj01 : Disjoint S0 S1 :=
    Set.disjoint_left.mpr fun v hv0 hv1 ↦ hv0 d₁.snd (hv1.1.symm ▸ d₁.adj)
  have hdisj012 : Disjoint (S0 ∪ S1) S2 :=
    Set.disjoint_left.mpr fun v hv hv2 ↦
      hv.elim (fun h0 ↦ h0 d₁.fst (hv2.1.symm ▸ d₁.adj.symm))
        (fun h1 ↦ d₁.snd_ne_fst (hv2.1.symm.trans h1.1))
  have hfin0 : S0.Finite := Set.toFinite _
  have hfin1 : S1.Finite := Set.toFinite _
  have hfin2 : S2.Finite := Set.toFinite _
  have hc1 : S1.ncard = if R.rot d₁ = d₁ then 1 else 0 := by
    by_cases h : R.rot d₁ = d₁
    · have hS1 : S1 = {d₁.fst} := by ext v; simp [S1, h]
      simp [hS1, h]
    · have hS1 : S1 = ∅ := by ext v; simp [S1, h]
      simp [hS1, h]
  have hc2 : S2.ncard = if R.rot d₁.symm = d₁.symm then 1 else 0 := by
    by_cases h : R.rot d₁.symm = d₁.symm
    · have hS2 : S2 = {d₁.snd} := by ext v; simp [S2, h]
      simp [hS2, h]
    · have hS2 : S2 = ∅ := by ext v; simp [S2, h]
      simp [hS2, h]
  have hcard_eq : ∀ P : V → Prop, Nat.card {v : V // P v} = ({v : V | P v} : Set V).ncard :=
    fun _ ↦ (Set.ncard_def _).symm
  unfold isoCount
  rw [hcard_eq, hcard_eq, hU, Set.ncard_union_eq hdisj012 (hfin0.union hfin1) hfin2,
    Set.ncard_union_eq hdisj01 hfin0 hfin1, hc1, hc2]

/-- Exact face-count change when deleting an edge `d₁.edge` from `(G, R)`:
deleting an edge whose two darts lie in the same face increases `faceCount` by `1`;
deleting an edge whose two darts lie in distinct faces decreases `faceCount` by `1`. -/
theorem RotationScheme.faceCount_deleteEdgeDart [Finite V] {G : SimpleGraph V}
    (R : G.RotationScheme) (d₁ : G.Dart) :
    (R.facePerm.SameCycle d₁ d₁.symm → (R.deleteEdgeDart d₁).faceCount = R.faceCount + 1) ∧
    (¬ R.facePerm.SameCycle d₁ d₁.symm → (R.deleteEdgeDart d₁).faceCount + 1 = R.faceCount) := by
  classical
  have _ : Finite G.Dart := Finite.of_injective Dart.toProd Dart.toProd_injective
  let φ := R.facePerm
  let φ₁ := Equiv.swap d₁ (R.rot d₁) * φ
  let φ₂ := Equiv.swap d₁.symm (R.rot d₁.symm) * φ₁
  have hF := R.facePerm_deleteEdgeDart_eq d₁
  have hS : ∀ d : G.Dart, (φ₂ d).edge ≠ d₁.edge ↔ d.edge ≠ d₁.edge := hF.1
  have hS_eq : {d : G.Dart | d.edge ≠ d₁.edge} = ({d₁, d₁.symm} : Set G.Dart)ᶜ := by
    ext d; simp [dart_edge_eq_iff, not_or]
  have horb₂ : permOrbitCount φ₂ = permOrbitCount (R.deleteEdgeDart d₁).facePerm + 1 := by
    rw [hF.2.2.2, permOrbitCount_congr]
    exact permOrbitCount_add_twoCycle φ₂ hS hF.2.1 hF.2.2.1 hS_eq
  have hφd₂ : φ d₁.symm = R.rot d₁ := by
    simp [φ, RotationScheme.facePerm_apply]
  have hφd₁ : φ d₁ = R.rot d₁.symm := rfl
  have hφ₁_d₂ : φ₁ d₁.symm = d₁ := by
    change Equiv.swap d₁ (R.rot d₁) (φ d₁.symm) = d₁
    rw [hφd₂, Equiv.swap_apply_right]
  have hφ₁_d₁ : φ₁ d₁ = R.rot d₁.symm := by
    change Equiv.swap d₁ (R.rot d₁) (φ d₁) = R.rot d₁.symm
    rw [hφd₁]
    have h1 : R.rot d₁.symm ≠ d₁ := fun h ↦
      d₁.snd_ne_fst ((R.fst_rot d₁.symm).symm.trans (congrArg (fun x : G.Dart ↦ x.fst) h))
    have h2 : R.rot d₁.symm ≠ R.rot d₁ := fun h ↦
      d₁.snd_ne_fst ((R.fst_rot d₁.symm).symm.trans
        ((congrArg (fun x : G.Dart ↦ x.fst) h).trans (R.fst_rot d₁)))
    exact Equiv.swap_apply_of_ne_of_ne h1 h2
  have hstep2 : permOrbitCount φ₂ + (if R.rot d₁.symm = d₁.symm then 1 else 0) =
      permOrbitCount φ₁ + 1 := by
    by_cases h2 : R.rot d₁.symm = d₁.symm
    · have hsw : Equiv.swap d₁.symm (R.rot d₁.symm) = 1 := by rw [h2, Equiv.swap_self]; rfl
      have hφ₂_eq : φ₂ = φ₁ := by simp only [φ₂, hsw, one_mul]
      simp [h2, hφ₂_eq]
    · have hsc2 : φ₁.SameCycle d₁.symm (R.rot d₁.symm) :=
        ⟨2, by change φ₁ (φ₁ d₁.symm) = R.rot d₁.symm; rw [hφ₁_d₂, hφ₁_d₁]⟩
      have hc := permOrbitCount_swap_mul_of_sameCycle (Ne.symm h2) hsc2
      simp only [h2, ↓reduceIte, add_zero]
      exact hc
  have hiso := isoCount_deleteEdgeDart R d₁
  have hsc_rot : φ.SameCycle d₁ (R.rot d₁) ↔ φ.SameCycle d₁ d₁.symm := by
    rw [← hφd₂, Equiv.Perm.sameCycle_apply_right]
  constructor
  · intro hsc
    have hstep1 : permOrbitCount φ₁ + (if R.rot d₁ = d₁ then 1 else 0) = permOrbitCount φ + 1 := by
      by_cases h1 : R.rot d₁ = d₁
      · have hsw : Equiv.swap d₁ (R.rot d₁) = 1 := by rw [h1, Equiv.swap_self]; rfl
        have hφ₁_eq : φ₁ = φ := by simp only [φ₁, hsw, one_mul]
        simp [h1, hφ₁_eq]
      · have hc := permOrbitCount_swap_mul_of_sameCycle (Ne.symm h1) (hsc_rot.mpr hsc)
        simp only [h1, ↓reduceIte, add_zero]
        exact hc
    unfold RotationScheme.faceCount
    dsimp only [φ] at hstep1
    omega
  · intro hnot
    have h1 : R.rot d₁ ≠ d₁ := fun h ↦ hnot (by
      have hφ_eq : φ d₁.symm = d₁ := hφd₂.trans h
      exact Equiv.Perm.SameCycle.symm ⟨1, by rw [zpow_one]; exact hφ_eq⟩)
    have hstep1 : permOrbitCount φ₁ + 1 = permOrbitCount φ :=
      (permOrbitCount_swap_mul_of_not_sameCycle (mt hsc_rot.mp hnot)).1
    unfold RotationScheme.faceCount
    dsimp only [φ] at hstep1
    simp only [h1, ↓reduceIte, add_zero] at hiso
    omega

/-- Number of edges decreases by `1` when deleting an existing edge `d₁.edge`. -/
lemma card_edgeSet_deleteEdgeDart [Finite V] {G : SimpleGraph V} (d₁ : G.Dart) :
    Nat.card (G.deleteEdges {d₁.edge}).edgeSet + 1 = Nat.card G.edgeSet := by
  classical
  have hfin : G.edgeSet.Finite := Set.toFinite _
  have hsub : (G.deleteEdges {d₁.edge}).edgeSet = G.edgeSet \ {d₁.edge} := by
    ext e; simp [edgeSet_deleteEdges]
  have hcard : ∀ S : Set (Sym2 V), Nat.card S = S.ncard := fun _ ↦ (Set.ncard_def _).symm
  rw [hcard, hcard, hsub]
  exact Set.ncard_sdiff_singleton_add_one d₁.edge_mem hfin

/-- Exact change in `compCount` when deleting an edge `d₁.edge`:
stays unchanged if `d₁.fst` and `d₁.snd` remain reachable in `G \ {d₁.edge}`, and increases by `1`
otherwise. -/
theorem compCount_deleteEdgeDart [Finite V] {G : SimpleGraph V} (d₁ : G.Dart) :
    ((G.deleteEdges {d₁.edge}).Reachable d₁.fst d₁.snd →
      compCount (G.deleteEdges {d₁.edge}) = compCount G) ∧
    (¬ (G.deleteEdges {d₁.edge}).Reachable d₁.fst d₁.snd →
      compCount (G.deleteEdges {d₁.edge}) = compCount G + 1) := by
  classical
  let G' := G.deleteEdges {d₁.edge}
  let ι : G' →g G := Hom.ofLE (deleteEdges_le {d₁.edge})
  let π : G'.ConnectedComponent → G.ConnectedComponent := ConnectedComponent.map ι
  have hsurj : Function.Surjective π := fun c ↦
    ConnectedComponent.ind (fun v ↦ ⟨G'.connectedComponentMk v, rfl⟩) c
  have hwalk_split : ∀ {x y : V} (p : G.Walk x y),
      G'.Reachable x y ∨
      ((G'.Reachable x d₁.fst ∨ G'.Reachable x d₁.snd) ∧
        (G'.Reachable y d₁.fst ∨ G'.Reachable y d₁.snd)) := by
    intro x y p
    induction p with
    | nil => exact Or.inl Reachable.rfl
    | @cons a b c hab rest ih =>
      by_cases he : s(a, b) = d₁.edge
      · have hab_mem : (a = d₁.fst ∧ b = d₁.snd) ∨ (a = d₁.snd ∧ b = d₁.fst) :=
          Sym2.eq_iff.mp he
        have ha : G'.Reachable a d₁.fst ∨ G'.Reachable a d₁.snd :=
          hab_mem.elim (fun h ↦ Or.inl (h.1 ▸ Reachable.rfl))
            (fun h ↦ Or.inr (h.1 ▸ Reachable.rfl))
        have hb : G'.Reachable b d₁.fst ∨ G'.Reachable b d₁.snd :=
          hab_mem.elim (fun h ↦ Or.inr (h.2 ▸ Reachable.rfl))
            (fun h ↦ Or.inl (h.2 ▸ Reachable.rfl))
        rcases ih with hbc | ⟨_, hc⟩
        · exact Or.inr ⟨ha, hb.imp (fun h ↦ hbc.symm.trans h) (fun h ↦ hbc.symm.trans h)⟩
        · exact Or.inr ⟨ha, hc⟩
      · have hab' : G'.Adj a b := deleteEdges_adj.mpr ⟨hab, he⟩
        rcases ih with hbc | ⟨hb, hc⟩
        · exact Or.inl (hab'.reachable.trans hbc)
        · exact Or.inr ⟨hb.imp (fun h ↦ hab'.reachable.trans h)
            (fun h ↦ hab'.reachable.trans h), hc⟩
  constructor
  · intro hreach
    have hinj : Function.Injective π := by
      intro c₁ c₂ h
      refine ConnectedComponent.ind (fun x ↦ ConnectedComponent.ind (fun y hxy ↦ ?_) c₂) c₁ h
      obtain ⟨p⟩ := ConnectedComponent.exact hxy
      apply ConnectedComponent.sound
      rcases hwalk_split p with hxy' | ⟨hx, hy⟩
      · exact hxy'
      · rcases hx with hx1 | hx2 <;> rcases hy with hy1 | hy2
        · exact hx1.trans hy1.symm
        · exact hx1.trans (hreach.trans hy2.symm)
        · exact hx2.trans (hreach.symm.trans hy1.symm)
        · exact hx2.trans hy2.symm
    exact Nat.card_congr (Equiv.ofBijective π ⟨hinj, hsurj⟩)
  · intro hnot
    have _ : Finite G.ConnectedComponent :=
      Finite.of_surjective G.connectedComponentMk Quot.exists_rep
    have _ : Finite G'.ConnectedComponent :=
      Finite.of_surjective G'.connectedComponentMk Quot.exists_rep
    let c₀ : G.ConnectedComponent := G.connectedComponentMk d₁.fst
    let c₁' : G'.ConnectedComponent := G'.connectedComponentMk d₁.fst
    let c₂' : G'.ConnectedComponent := G'.connectedComponentMk d₁.snd
    have hc₁₂' : c₁' ≠ c₂' := fun h ↦ hnot (ConnectedComponent.exact h)
    have hπ₁ : π c₁' = c₀ := rfl
    have hπ₂ : π c₂' = c₀ := ConnectedComponent.sound d₁.adj.symm.reachable
    let f : G.ConnectedComponent ⊕ Unit → G'.ConnectedComponent := Sum.elim
      (fun c ↦ if c = c₀ then c₁' else (hsurj c).choose) (fun _ ↦ c₂')
    have hbij : Function.Bijective f := by
      refine ⟨?_, ?_⟩
      · rintro (a | ⟨⟩) (b | ⟨⟩) h
        · dsimp only [f, Sum.elim_inl] at h
          by_cases ha : a = c₀ <;> by_cases hb : b = c₀
          · exact congrArg Sum.inl (ha.trans hb.symm)
          · simp only [ha, hb, ↓reduceIte] at h
            have := congrArg π h
            rw [hπ₁, (hsurj b).choose_spec] at this
            exact (hb this.symm).elim
          · simp only [ha, hb, ↓reduceIte] at h
            have := congrArg π h
            rw [hπ₁, (hsurj a).choose_spec] at this
            exact (ha this).elim
          · simp only [ha, hb, ↓reduceIte] at h
            have := congrArg π h
            rw [(hsurj a).choose_spec, (hsurj b).choose_spec] at this
            exact congrArg Sum.inl this
        · dsimp only [f, Sum.elim_inl, Sum.elim_inr] at h
          by_cases ha : a = c₀
          · simp only [ha, ↓reduceIte] at h; exact (hc₁₂' h).elim
          · simp only [ha, ↓reduceIte] at h
            have := congrArg π h
            rw [(hsurj a).choose_spec, hπ₂] at this
            exact (ha this).elim
        · dsimp only [f, Sum.elim_inl, Sum.elim_inr] at h
          by_cases hb : b = c₀
          · simp only [hb, ↓reduceIte] at h; exact (hc₁₂' h.symm).elim
          · simp only [hb, ↓reduceIte] at h
            have := congrArg π h
            rw [(hsurj b).choose_spec, hπ₂] at this
            exact (hb this.symm).elim
        · rfl
      · intro c'
        by_cases hπc : π c' = c₀
        · refine ConnectedComponent.ind (fun x hx ↦ ?_) c' hπc
          obtain ⟨p⟩ := ConnectedComponent.exact hx
          rcases hwalk_split p with hxd₁ | ⟨hx', _⟩
          · refine ⟨Sum.inl c₀, ?_⟩
            simp only [f, Sum.elim_inl, ↓reduceIte, c₁']
            exact ConnectedComponent.sound hxd₁.symm
          · rcases hx' with hx1 | hx2
            · refine ⟨Sum.inl c₀, ?_⟩
              simp only [f, Sum.elim_inl, ↓reduceIte, c₁']
              exact ConnectedComponent.sound hx1.symm
            · refine ⟨Sum.inr (), ?_⟩
              simp only [f, Sum.elim_inr, c₂']
              exact ConnectedComponent.sound hx2.symm
        · refine ⟨Sum.inl (π c'), ?_⟩
          dsimp only [f, Sum.elim_inl]
          simp only [hπc, ↓reduceIte]
          have hsame : π (hsurj (π c')).choose = π c' := (hsurj (π c')).choose_spec
          revert hπc hsame
          generalize (hsurj (π c')).choose = a'
          refine ConnectedComponent.ind
            (fun x ↦ ConnectedComponent.ind (fun y hnot0 hsame ↦ ?_) c') a'
          obtain ⟨p⟩ := ConnectedComponent.exact hsame
          rcases hwalk_split p with hxy' | ⟨_, hy⟩
          · exact ConnectedComponent.sound hxy'
          · exfalso; apply hnot0
            rcases hy with hy1 | hy2
            · exact ConnectedComponent.sound (hy1.map ι)
            · exact (ConnectedComponent.sound (hy2.map ι)).trans hπ₂
    have hcard := Nat.card_congr (Equiv.ofBijective f hbij)
    rw [Nat.card_sum, Nat.card_unique (α := Unit)] at hcard
    exact hcard.symm

/-- If `d₁.edge` is a bridge of `G` (deleting it disconnects `d₁.fst` from `d₁.snd`), then both
darts `d₁` and `d₁.symm` lie in the same face of any rotation system `R`. -/
theorem RotationScheme.sameCycle_of_not_reachable_deleteEdge [Finite V] {G : SimpleGraph V}
    (R : G.RotationScheme) (d₁ : G.Dart)
    (hbr : ¬ (G.deleteEdges {d₁.edge}).Reachable d₁.fst d₁.snd) :
    R.facePerm.SameCycle d₁ d₁.symm := by
  classical
  have _ : Finite G.Dart := Finite.of_injective Dart.toProd Dart.toProd_injective
  by_contra hnot
  have hex : ∃ n : ℕ, 0 < n ∧ (R.facePerm ^ n) d₁ = d₁ :=
    ⟨orderOf R.facePerm, orderOf_pos _, by rw [pow_orderOf_eq_one]; rfl⟩
  let L := Nat.find hex
  obtain ⟨hL_pos, hL_eq⟩ := Nat.find_spec hex
  have hreach : ∀ k : ℕ, 1 ≤ k → k ≤ L →
      (G.deleteEdges {d₁.edge}).Reachable d₁.snd ((R.facePerm ^ k) d₁).fst := by
    intro k; induction k with
    | zero => intro h0; omega
    | succ k ih =>
      intro _ hkL
      rcases Nat.eq_zero_or_pos k with rfl | hkpos
      · rw [pow_one, R.fst_facePerm]
      · have ih' := ih hkpos (Nat.le_of_succ_le hkL)
        let d := (R.facePerm ^ k) d₁
        have hd_ne₁ : d ≠ d₁ := fun h ↦ Nat.find_min hex (Nat.lt_of_succ_le hkL) ⟨hkpos, h⟩
        have hd_ne₂ : d ≠ d₁.symm := fun h ↦ hnot ⟨(k : ℤ), by simpa [d] using h⟩
        have hedge : d.edge ≠ d₁.edge :=
          mt (dart_edge_eq_iff d d₁).mp (not_or.mpr ⟨hd_ne₁, hd_ne₂⟩)
        have hadj : (G.deleteEdges {d₁.edge}).Adj d.fst d.snd :=
          deleteEdges_adj.mpr ⟨d.adj, hedge⟩
        have hfst : ((R.facePerm ^ (k + 1)) d₁).fst = d.snd := by
          rw [pow_succ', Equiv.Perm.mul_apply]; exact R.fst_facePerm d
        rw [hfst]
        exact ih'.trans hadj.reachable
  have hdone := hreach L hL_pos le_rfl
  rw [hL_eq] at hdone
  exact hbr hdone.symm

end EulerCharacteristic
end SimpleGraph
end Unit46

section Unit47
-- PlaneEuler433.ContractionCore
namespace SimpleGraph
variable {V : Type*}
/-- The quotient simple graph $G / s$ on `Quotient s` obtained by pushing `G` forward along the
quotient projection `Quotient.mk s`. -/
def quotientGraph (G : SimpleGraph V) (s : Setoid V) : SimpleGraph (Quotient s) :=
  G.map (Quotient.mk s)

/-- Definitional expansion of `SimpleGraph.quotientGraph`. -/
lemma quotientGraph_def (G : SimpleGraph V) (s : Setoid V) :
    G.quotientGraph s = G.map (Quotient.mk s) := rfl

/-- Adjacency characterization for `SimpleGraph.quotientGraph`: distinct equivalence classes
`c₁, c₂ : Quotient s` are adjacent in `G.quotientGraph s` if and only if some edge of `G` connects
a representative of `c₁` to a representative of `c₂`. -/
@[simp]
lemma quotientGraph_adj_iff {G : SimpleGraph V} {s : Setoid V} {c₁ c₂ : Quotient s} :
    (G.quotientGraph s).Adj c₁ c₂ ↔
      c₁ ≠ c₂ ∧ ∃ x y : V, G.Adj x y ∧ Quotient.mk s x = c₁ ∧ Quotient.mk s y = c₂ := Iff.rfl

/-- The equivalence relation $\sim_e$ on `V` identifying the two members of an unordered pair
`e : Sym2 V`, characterized by `x = y ∨ s(x, y) = e`. -/
@[instance_reducible]
def edgeSetoid (e : Sym2 V) : Setoid V where
  r x y := x = y ∨ s(x, y) = e
  iseqv := by
    refine ⟨fun _ ↦ Or.inl rfl, fun h ↦ ?_, fun hxy hyz ↦ ?_⟩
    · exact h.elim (fun h ↦ Or.inl h.symm) fun h ↦ Or.inr (Sym2.eq_swap.trans h)
    · rcases hxy with rfl | hxy
      · exact hyz
      · rcases hyz with rfl | hyz
        · exact Or.inr hxy
        · exact (Sym2.eq_iff.mp (hxy.trans hyz.symm)).elim
            (fun ⟨h, _⟩ ↦ h ▸ Or.inr hyz) fun ⟨h, _⟩ ↦ Or.inl h

/-- Unfolding characterization of the relation `SimpleGraph.edgeSetoid`. -/
@[simp]
lemma edgeSetoid_rel_iff {e : Sym2 V} {x y : V} :
    (edgeSetoid e).r x y ↔ x = y ∨ s(x, y) = e := Iff.rfl

/-- Canonical quotient projection `V → Quotient (edgeSetoid e)` for single-edge contraction along
`e : Sym2 V`. -/
def contractProj (e : Sym2 V) : V → Quotient (edgeSetoid e) := Quotient.mk (edgeSetoid e)

/-- Definitional expansion of `SimpleGraph.contractProj`. -/
lemma contractProj_def (e : Sym2 V) : contractProj e = Quotient.mk (edgeSetoid e) := rfl

/-- Equality characterization for `SimpleGraph.contractProj`: two vertices have the same image under
`contractProj e` if and only if they are equal or form the unordered pair `e`. -/
@[simp]
lemma contractProj_eq_iff {e : Sym2 V} {x y : V} :
    contractProj e x = contractProj e y ↔ x = y ∨ s(x, y) = e := Quotient.eq

/-- The single-edge contraction $G / e$ of a simple graph `G` along an unordered pair
`e : Sym2 V`, defined as the quotient simple graph `G.quotientGraph (edgeSetoid e)`. -/
def contractEdge (G : SimpleGraph V) (e : Sym2 V) : SimpleGraph (Quotient (edgeSetoid e)) :=
  G.quotientGraph (edgeSetoid e)

/-- Definitional expansion of `SimpleGraph.contractEdge`. -/
lemma contractEdge_def (G : SimpleGraph V) (e : Sym2 V) :
    G.contractEdge e = G.quotientGraph (edgeSetoid e) := rfl

/-- Adjacency characterization for `SimpleGraph.contractEdge`: distinct classes `c₁, c₂` are
adjacent in `G.contractEdge e` if and only if some edge of `G` connects a representative of `c₁` to
a representative of `c₂`. -/
@[simp]
lemma contractEdge_adj_iff {G : SimpleGraph V} {e : Sym2 V} {c₁ c₂ : Quotient (edgeSetoid e)} :
    (G.contractEdge e).Adj c₁ c₂ ↔
      c₁ ≠ c₂ ∧ ∃ x y : V, G.Adj x y ∧ contractProj e x = c₁ ∧ contractProj e y = c₂ := Iff.rfl


private noncomputable def complSingletonEquivQuotientEdgeSetoid {u v : V} (hne : u ≠ v) :
    ({v}ᶜ : Set V) ≃ Quotient (edgeSetoid s(u, v)) := by
  refine Equiv.ofBijective (fun x ↦ contractProj s(u, v) x.1) ⟨?_, fun c ↦ ?_⟩
  · rintro ⟨x, hx⟩ ⟨y, hy⟩ hxy
    apply Subtype.ext
    rcases contractProj_eq_iff.mp hxy with h | h
    · exact h
    · rcases Sym2.eq_iff.mp h with ⟨_, hyv⟩ | ⟨hxv, _⟩
      · exact False.elim (hy hyv)
      · exact False.elim (hx hxv)
  · obtain ⟨x, rfl⟩ := Quotient.exists_rep c
    classical
    by_cases hxv : x = v
    · subst hxv; exact ⟨⟨u, hne⟩, contractProj_eq_iff.mpr (Or.inr rfl)⟩
    · exact ⟨⟨x, hxv⟩, rfl⟩

/-- Contracting an edge `G.Adj u v` on a finite vertex type decreases `Nat.card` by exactly `1`:
`Nat.card (Quotient (edgeSetoid s(u, v))) + 1 = Nat.card V`. -/
theorem Adj.natCard_quotient_edgeSetoid_add_one [Finite V] {G : SimpleGraph V} {u v : V}
    (hadj : G.Adj u v) :
    Nat.card (Quotient (edgeSetoid s(u, v))) + 1 = Nat.card V := by
  rw [Nat.card_congr (complSingletonEquivQuotientEdgeSetoid hadj.ne).symm,
    Nat.card_coe_set_eq, Set.ncard_compl]
  have hv : ({v} : Set V).ncard = 1 := Set.ncard_singleton v
  have hle : ({v} : Set V).ncard ≤ Nat.card V := by
    rw [hv, Nat.one_le_iff_ne_zero, Nat.card_ne_zero]; exact ⟨⟨v⟩, inferInstance⟩
  omega

/-- `Fintype.card` version of `SimpleGraph.Adj.natCard_quotient_edgeSetoid_add_one`. -/
theorem Adj.card_quotient_edgeSetoid_add_one [Fintype V] {G : SimpleGraph V} {u v : V}
    [Fintype (Quotient (edgeSetoid s(u, v)))] (hadj : G.Adj u v) :
    Fintype.card (Quotient (edgeSetoid s(u, v))) + 1 = Fintype.card V := by
  simpa [Nat.card_eq_fintype_card] using hadj.natCard_quotient_edgeSetoid_add_one

/-- Exact common-neighbor edge-count formula under single-edge contraction on a finite vertex type:
for `G.Adj u v`, contracting `s(u, v)` removes `s(u, v)` and merges one edge pair for each common
neighbor `w ∈ G.neighborSet u ∩ G.neighborSet v`. -/
theorem Adj.ncard_edgeSet_eq_ncard_contractEdge_add [Finite V] {G : SimpleGraph V} {u v : V}
    (hadj : G.Adj u v) :
    G.edgeSet.ncard =
      (G.contractEdge s(u, v)).edgeSet.ncard + 1 +
        (G.neighborSet u ∩ G.neighborSet v).ncard := by
  let π := contractProj s(u, v)
  let C : Set V := G.neighborSet u ∩ G.neighborSet v
  let A : Set (Sym2 V) := (fun w ↦ s(v, w)) '' C
  let B : Set (Sym2 V) := (G.edgeSet \ {s(u, v)}) \ A
  have heG : s(u, v) ∈ G.edgeSet := G.mem_edgeSet.mpr hadj
  have hA_sub : A ⊆ G.edgeSet \ {s(u, v)} := by
    rintro _ ⟨w, ⟨huw, hvw⟩, rfl⟩
    refine ⟨G.mem_edgeSet.mpr hvw, fun h ↦ ?_⟩
    rcases Sym2.eq_iff.mp h with ⟨hvu, _⟩ | ⟨_, hwu⟩
    · exact hadj.ne hvu.symm
    · exact huw.ne hwu.symm
  have hA_card : A.ncard = C.ncard := by
    refine Set.ncard_image_of_injective C fun w₁ w₂ h ↦ ?_
    rcases Sym2.eq_iff.mp h with ⟨_, hw⟩ | ⟨hvw₂, hvw₁⟩ <;> [exact hw; exact hvw₁.trans hvw₂]
  have hπ_uv : π u = π v := contractProj_eq_iff.mpr (Or.inr rfl)
  have hbij : Set.BijOn (Sym2.map π) B (G.contractEdge s(u, v)).edgeSet := by
    refine ⟨fun f hf ↦ ?_, ?_, fun g hg ↦ ?_⟩
    · rcases hf with ⟨⟨hfG, hfe⟩, _⟩
      induction f with | h x y =>
        have hxy : G.Adj x y := G.mem_edgeSet.mp hfG
        rw [Sym2.map_mk, SimpleGraph.mem_edgeSet, contractEdge_adj_iff]
        exact ⟨fun hp ↦ hfe ((contractProj_eq_iff.mp hp).resolve_left hxy.ne), x, y, hxy, rfl, rfl⟩
    · intro f₁ ⟨⟨hf₁G, hf₁e⟩, hf₁A⟩ f₂ ⟨⟨hf₂G, hf₂e⟩, hf₂A⟩ heq
      induction f₁ with | h x₁ y₁ => induction f₂ with | h x₂ y₂ =>
        have hxy₁ : G.Adj x₁ y₁ := G.mem_edgeSet.mp hf₁G
        have hxy₂ : G.Adj x₂ y₂ := G.mem_edgeSet.mp hf₂G
        rw [Sym2.map_mk, Sym2.map_mk, Sym2.eq_iff] at heq
        have hpair : ∀ {a b c d : V}, G.Adj a b → s(a, b) ≠ s(u, v) → s(a, b) ∉ A →
            G.Adj c d → s(c, d) ≠ s(u, v) → s(c, d) ∉ A →
            π a = π c → π b = π d → s(a, b) = s(c, d) := by
          intro a b c d hab habe habA hcd _ hcdA hac hbd
          rcases contractProj_eq_iff.mp hac with rfl | hac_e
          · rcases contractProj_eq_iff.mp hbd with rfl | hbd_e
            · rfl
            · rcases Sym2.eq_iff.mp hbd_e with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact False.elim (hcdA ⟨a, ⟨hab.symm, hcd.symm⟩, Sym2.eq_swap⟩)
              · exact False.elim (habA ⟨a, ⟨hcd.symm, hab.symm⟩, Sym2.eq_swap⟩)
          · rcases contractProj_eq_iff.mp hbd with rfl | hbd_e
            · rcases Sym2.eq_iff.mp hac_e with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact False.elim (hcdA ⟨b, ⟨hab, hcd⟩, rfl⟩)
              · exact False.elim (habA ⟨b, ⟨hcd, hab⟩, rfl⟩)
            · have ha_uv : a = u ∨ a = v := by
                rcases Sym2.eq_iff.mp hac_e with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;>
                  [exact Or.inl rfl; exact Or.inr rfl]
              have hb_uv : b = u ∨ b = v := by
                rcases Sym2.eq_iff.mp hbd_e with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;>
                  [exact Or.inl rfl; exact Or.inr rfl]
              rcases ha_uv with rfl | rfl <;> rcases hb_uv with rfl | rfl
              · exact False.elim (hab.ne rfl)
              · exact False.elim (habe rfl)
              · exact False.elim (habe Sym2.eq_swap)
              · exact False.elim (hab.ne rfl)
        rcases heq with ⟨hx, hy⟩ | ⟨hx, hy⟩
        · exact hpair hxy₁ hf₁e hf₁A hxy₂ hf₂e hf₂A hx hy
        · exact (hpair hxy₁ hf₁e hf₁A hxy₂.symm (Sym2.eq_swap.trans_ne hf₂e)
            (fun h ↦ hf₂A (Sym2.eq_swap ▸ h)) hx hy).trans Sym2.eq_swap
    · induction g with | h c₁ c₂ =>
        obtain ⟨hcne, x, y, hxy, rfl, rfl⟩ :=
          contractEdge_adj_iff.mp ((G.contractEdge s(u, v)).mem_edgeSet.mp hg)
        have hxye : s(x, y) ≠ s(u, v) := fun h ↦ hcne (contractProj_eq_iff.mpr (Or.inr h))
        classical
        by_cases hA : s(x, y) ∈ A
        · rcases hA with ⟨w, ⟨huw, hvw⟩, heq⟩
          have huw_ne_e : s(u, w) ≠ s(u, v) := fun h ↦ by
            rcases Sym2.eq_iff.mp h with ⟨_, rfl⟩ | ⟨huv, _⟩ <;>
              [exact hvw.ne rfl; exact hadj.ne huv]
          have huw_not_A : s(u, w) ∉ A := by
            rintro ⟨w', ⟨huw', _⟩, h⟩
            rcases Sym2.eq_iff.mp h with ⟨hvu, _⟩ | ⟨_, hw'u⟩ <;>
              [exact hadj.ne hvu.symm; exact huw'.ne hw'u.symm]
          refine ⟨s(u, w), ⟨⟨G.mem_edgeSet.mpr huw, huw_ne_e⟩, huw_not_A⟩, ?_⟩
          have hmap_vw : Sym2.map π s(u, w) = Sym2.map π s(v, w) := by
            rw [Sym2.map_mk, Sym2.map_mk, hπ_uv]
          exact hmap_vw.trans ((congrArg (Sym2.map π) heq).trans (Sym2.map_mk π x y))
        · exact ⟨s(x, y), ⟨⟨G.mem_edgeSet.mpr hxy, hxye⟩, hA⟩, Sym2.map_mk π x y⟩
  have hB_card : B.ncard = (G.contractEdge s(u, v)).edgeSet.ncard := hbij.ncard_eq
  have hdiff1 : B.ncard + A.ncard = (G.edgeSet \ {s(u, v)}).ncard :=
    Set.ncard_sdiff_add_ncard_of_subset hA_sub (Set.toFinite _)
  have hdiff0 : (G.edgeSet \ {s(u, v)}).ncard + 1 = G.edgeSet.ncard := by
    have h :=
      Set.ncard_sdiff_add_ncard_of_subset (Set.singleton_subset_iff.mpr heG) (Set.toFinite _)
    rwa [Set.ncard_singleton] at h
  have hCA : A.ncard = (G.neighborSet u ∩ G.neighborSet v).ncard := hA_card
  omega

/-- Contracting an edge `G.Adj u v` on a finite vertex type strictly decreases the edge count:
`(G.contractEdge s(u, v)).edgeSet.ncard + 1 ≤ G.edgeSet.ncard`. -/
theorem Adj.ncard_edgeSet_contractEdge_add_one_le [Finite V] {G : SimpleGraph V} {u v : V}
    (hadj : G.Adj u v) :
    (G.contractEdge s(u, v)).edgeSet.ncard + 1 ≤ G.edgeSet.ncard := by
  have h := hadj.ncard_edgeSet_eq_ncard_contractEdge_add; omega


end SimpleGraph
end Unit47

section Unit48
-- PlaneEuler433.RotationHereditary
namespace SimpleGraph
section EulerCharacteristic
variable {V W : Type*}
theorem RotationScheme.eulerChar_le_and_even [Finite V] {G : SimpleGraph V}
    (R : G.RotationScheme) :
    R.eulerChar ≤ 2 * (compCount G : ℤ) ∧ Even (2 * (compCount G : ℤ) - R.eulerChar) := by
  classical
  suffices ∀ (n : ℕ) (H : SimpleGraph V) (RH : H.RotationScheme),
      Nat.card H.edgeSet = n →
      RH.eulerChar ≤ 2 * (compCount H : ℤ) ∧ Even (2 * (compCount H : ℤ) - RH.eulerChar) by
    exact this (Nat.card G.edgeSet) G R rfl
  intro n
  induction n with
  | zero =>
    intro H RH hE
    have hbot : H = ⊥ := by
      ext u v; simp only [bot_adj, iff_false]
      intro hadj
      have hne : (H.edgeSet).Nonempty := ⟨s(u, v), hadj⟩
      have hpos : 0 < Nat.card H.edgeSet := Nat.card_pos_iff.mpr ⟨hne.to_subtype, Set.toFinite _⟩
      omega
    subst hbot
    have hp := isPlanarMap_bot RH
    rw [isPlanarMap_iff] at hp
    rw [hp]; exact ⟨le_rfl, by simp⟩
  | succ n ih =>
    intro H RH hE
    have hpos : 0 < Nat.card H.edgeSet := by omega
    obtain ⟨⟨e, he⟩⟩ := (Nat.card_pos_iff.mp hpos).1
    induction e using Sym2.ind with
    | _ u v =>
      let d₁ : H.Dart := ⟨(u, v), he⟩
      let H' := H.deleteEdges {d₁.edge}
      let RH' := RH.deleteEdgeDart d₁
      have hE_rel := card_edgeSet_deleteEdgeDart d₁
      have hE' : Nat.card H'.edgeSet = n := by dsimp only [H']; omega
      obtain ⟨hle', hev'⟩ := ih H' RH' hE'
      have hF := RH.faceCount_deleteEdgeDart d₁
      have hC := compCount_deleteEdgeDart d₁
      by_cases hreach : H'.Reachable d₁.fst d₁.snd
      · have hCeq : compCount H' = compCount H := hC.1 hreach
        by_cases hsc : RH.facePerm.SameCycle d₁ d₁.symm
        · have hFeq : RH'.faceCount = RH.faceCount + 1 := hF.1 hsc
          have hdiff : 2 * (compCount H : ℤ) - RH.eulerChar =
              (2 * (compCount H' : ℤ) - RH'.eulerChar) + 2 := by
            dsimp only [H', RH', RotationScheme.eulerChar] at hE_rel hCeq hFeq ⊢; omega
          rw [hdiff]
          exact ⟨by omega, hev'.add ⟨1, by omega⟩⟩
        · have hFeq : RH'.faceCount + 1 = RH.faceCount := hF.2 hsc
          have hdiff : 2 * (compCount H : ℤ) - RH.eulerChar =
              2 * (compCount H' : ℤ) - RH'.eulerChar := by
            dsimp only [H', RH', RotationScheme.eulerChar] at hE_rel hCeq hFeq ⊢; omega
          rw [hdiff]; exact ⟨by omega, hev'⟩
      · have hCeq : compCount H' = compCount H + 1 := hC.2 hreach
        have hsc : RH.facePerm.SameCycle d₁ d₁.symm :=
          RH.sameCycle_of_not_reachable_deleteEdge d₁ hreach
        have hFeq : RH'.faceCount = RH.faceCount + 1 := hF.1 hsc
        have hdiff : 2 * (compCount H : ℤ) - RH.eulerChar =
            2 * (compCount H' : ℤ) - RH'.eulerChar := by
          dsimp only [H', RH', RotationScheme.eulerChar] at hE_rel hCeq hFeq ⊢; omega
        rw [hdiff]; exact ⟨by omega, hev'⟩

/-- In a finite genus-0 planar map, deleting any edge yields a genus-0 planar map, and an edge's
two darts lie in the same face if and only if the edge is a bridge. -/
theorem RotationScheme.IsPlanarMap.deleteEdgeDart [Finite V] {G : SimpleGraph V}
    {R : G.RotationScheme} (hP : R.IsPlanarMap) (d₁ : G.Dart) :
    (R.deleteEdgeDart d₁).IsPlanarMap ∧
      (R.facePerm.SameCycle d₁ d₁.symm ↔ ¬ (G.deleteEdges {d₁.edge}).Reachable d₁.fst d₁.snd) := by
  let G' := G.deleteEdges {d₁.edge}
  let R' := R.deleteEdgeDart d₁
  have hE := card_edgeSet_deleteEdgeDart d₁
  have hF := R.faceCount_deleteEdgeDart d₁
  have hC := compCount_deleteEdgeDart d₁
  have hle' := R'.eulerChar_le_and_even.1
  rw [isPlanarMap_iff] at hP ⊢
  by_cases hreach : G'.Reachable d₁.fst d₁.snd
  · have hCeq := hC.1 hreach
    have hnot : ¬ R.facePerm.SameCycle d₁ d₁.symm := by
      intro hsc
      have hFeq := hF.1 hsc
      dsimp only [G', R', RotationScheme.eulerChar] at hP hle' hE hCeq hFeq
      omega
    have hFeq := hF.2 hnot
    refine ⟨?_, ⟨fun h ↦ (hnot h).elim, fun h ↦ (h hreach).elim⟩⟩
    dsimp only [G', R', RotationScheme.eulerChar] at hP hE hCeq hFeq ⊢; omega
  · have hCeq := hC.2 hreach
    have hsc := R.sameCycle_of_not_reachable_deleteEdge d₁ hreach
    have hFeq := hF.1 hsc
    refine ⟨?_, ⟨fun _ ↦ hreach, fun _ ↦ hsc⟩⟩
    dsimp only [G', R', RotationScheme.eulerChar] at hP hE hCeq hFeq ⊢; omega

/-- Edge-deletion heredity for `RotationScheme.deleteEdge`. -/
theorem RotationScheme.IsPlanarMap.deleteEdge [Finite V] {G : SimpleGraph V}
    {R : G.RotationScheme} (hP : R.IsPlanarMap) (e : Sym2 V) : (R.deleteEdge e).IsPlanarMap := by
  classical
  unfold RotationScheme.deleteEdge
  split_ifs with he
  · rw [Iso.isPlanarMap_mapRotationScheme]
    exact (hP.deleteEdgeDart he.choose).1
  · rw [Iso.isPlanarMap_mapRotationScheme]; exact hP

/-- Spanning-subgraph heredity: if `H ≤ G` and `G` admits a genus-0 planar map `R`, then `H`
admits a genus-0 planar map obtained by deleting edges of `G \ H` one by one. -/
theorem RotationScheme.IsPlanarMap.exists_of_le [Finite V] {H G : SimpleGraph V} (hle : H ≤ G)
    {R : G.RotationScheme} (hP : R.IsPlanarMap) :
    ∃ RH : H.RotationScheme, RH.IsPlanarMap := by
  classical
  suffices ∀ (n : ℕ) (K : SimpleGraph V) (RK : K.RotationScheme),
      H ≤ K → RK.IsPlanarMap → Nat.card (K.edgeSet \ H.edgeSet : Set (Sym2 V)) = n →
      ∃ RH : H.RotationScheme, RH.IsPlanarMap by
    exact this _ G R hle hP rfl
  intro n
  induction n with
  | zero =>
    intro K RK hHK hPK hdiff
    have hEq : K = H := by
      ext u v; refine ⟨fun hadj ↦ ?_, fun hadj ↦ hHK hadj⟩
      by_contra hnot
      have hne : (K.edgeSet \ H.edgeSet).Nonempty := ⟨s(u, v), hadj, hnot⟩
      have hpos : 0 < Nat.card (K.edgeSet \ H.edgeSet : Set (Sym2 V)) :=
        Nat.card_pos_iff.mpr ⟨hne.to_subtype, Set.toFinite _⟩
      omega
    subst hEq; exact ⟨RK, hPK⟩
  | succ n ih =>
    intro K RK hHK hPK hdiff
    have hpos : 0 < Nat.card (K.edgeSet \ H.edgeSet : Set (Sym2 V)) := by omega
    obtain ⟨⟨e, heK, heH⟩⟩ := (Nat.card_pos_iff.mp hpos).1
    have hHK' : H ≤ K.deleteEdges {e} := fun u v huv ↦
      deleteEdges_adj.mpr ⟨hHK huv, fun heq ↦ heH (heq ▸ huv)⟩
    have hdiff' : Nat.card ((K.deleteEdges {e}).edgeSet \ H.edgeSet : Set (Sym2 V)) = n := by
      have hEq : (K.deleteEdges {e}).edgeSet \ H.edgeSet = (K.edgeSet \ H.edgeSet) \ {e} := by
        ext x; simp only [edgeSet_deleteEdges, Set.mem_sdiff, Set.mem_singleton_iff]; tauto
      have hcard : ∀ S : Set (Sym2 V), Nat.card S = S.ncard := fun _ ↦ (Set.ncard_def _).symm
      rw [hcard, hEq]
      rw [hcard] at hdiff
      have he_mem : e ∈ K.edgeSet \ H.edgeSet := ⟨heK, heH⟩
      have h1 := Set.ncard_sdiff_singleton_add_one he_mem (Set.toFinite _)
      omega
    exact ih (K.deleteEdges {e}) (RK.deleteEdge e) hHK' (hPK.deleteEdge e) hdiff'


end EulerCharacteristic
end SimpleGraph
end Unit48

section Unit49
-- PlaneEuler433.PlanarContract
/-!
# Edge Contraction in Planar Maps

This module establishes **planar edge contraction (`SimpleGraph.exists_isPlanarMap_contractEdge`)**:
contracting any edge `s(x, y)` of a finite genus-0 planar map `(G, R)` yields a genus-0 planar map
`R'` on `G.contractEdge s(x, y)` whose cyclic rotation agrees identically with `R` at every vertex
`z ∉ {x, y}` not adjacent to `y` (in particular, every vertex adjacent to neither `x` nor `y`).
-/

section

namespace SimpleGraph

/-! ### 1. Induced First-Return Permutations and Planar Edge Contraction -/

section FinitePlanarContraction

variable {α V : Type*}

/-- One-step first-return function of a permutation `f` restricted to `{x // x ≠ a ∧ x ≠ b}`. -/
private noncomputable def permSkipTwoFun (f : Equiv.Perm α) (a b : α)
    (x : {x : α // x ≠ a ∧ x ≠ b}) : {x : α // x ≠ a ∧ x ≠ b} := by
  classical
  exact if h1 : f x.1 ≠ a ∧ f x.1 ≠ b then ⟨f x.1, h1⟩
    else if h2 : f (f x.1) ≠ a ∧ f (f x.1) ≠ b then ⟨f (f x.1), h2⟩
    else ⟨f (f (f x.1)), by
      have h1' : f x.1 = a ∨ f x.1 = b := by
        by_contra h; push Not at h; exact h1 h
      have h2' : f (f x.1) = a ∨ f (f x.1) = b := by
        by_contra h; push Not at h; exact h2 h
      constructor <;> intro h3
      · rcases h1' with hfx | hfx <;> rcases h2' with hffx | hffx
        · exact x.2.1 ((f.injective (hfx.trans hffx.symm)).trans hfx)
        · exact x.2.2 ((f.injective (hfx.trans h3.symm)).trans hffx)
        · exact x.2.2 ((f.injective (f.injective (hffx.trans h3.symm))).trans hfx)
        · exact x.2.2 ((f.injective (hfx.trans hffx.symm)).trans hfx)
      · rcases h1' with hfx | hfx <;> rcases h2' with hffx | hffx
        · exact x.2.1 ((f.injective (hfx.trans hffx.symm)).trans hfx)
        · exact x.2.1 ((f.injective (f.injective (hffx.trans h3.symm))).trans hfx)
        · exact x.2.1 ((f.injective (hfx.trans h3.symm)).trans hffx)
        · exact x.2.2 ((f.injective (hfx.trans hffx.symm)).trans hfx)⟩

private lemma permSkipTwoFun_inv (f : Equiv.Perm α) (a b : α)
    (x : {x : α // x ≠ a ∧ x ≠ b}) :
    permSkipTwoFun f⁻¹ a b (permSkipTwoFun f a b x) = x := by
  classical
  have hinv : ∀ z : α, f⁻¹ (f z) = z := fun z ↦ f.symm_apply_apply z
  apply Subtype.ext
  unfold permSkipTwoFun
  by_cases h1 : f x.1 ≠ a ∧ f x.1 ≠ b
  · rw [dif_pos h1]
    have h1' : f⁻¹ (f x.1) ≠ a ∧ f⁻¹ (f x.1) ≠ b := by rw [hinv]; exact x.2
    rw [dif_pos h1']; exact hinv x.1
  · rw [dif_neg h1]
    by_cases h2 : f (f x.1) ≠ a ∧ f (f x.1) ≠ b
    · rw [dif_pos h2]
      have h1' : ¬ (f⁻¹ (f (f x.1)) ≠ a ∧ f⁻¹ (f (f x.1)) ≠ b) := by rw [hinv]; exact h1
      have h2' : f⁻¹ (f⁻¹ (f (f x.1))) ≠ a ∧ f⁻¹ (f⁻¹ (f (f x.1))) ≠ b := by
        rw [hinv, hinv]; exact x.2
      rw [dif_neg h1', dif_pos h2']
      dsimp only; rw [hinv, hinv]
    · rw [dif_neg h2]
      have h1' : ¬ (f⁻¹ (f (f (f x.1))) ≠ a ∧ f⁻¹ (f (f (f x.1))) ≠ b) := by rw [hinv]; exact h2
      have h2' : ¬ (f⁻¹ (f⁻¹ (f (f (f x.1)))) ≠ a ∧ f⁻¹ (f⁻¹ (f (f (f x.1)))) ≠ b) := by
        rw [hinv, hinv]; exact h1
      rw [dif_neg h1', dif_neg h2']
      dsimp only; rw [hinv, hinv, hinv]

/-- First-return permutation of `f` on `{x : α // x ≠ a ∧ x ≠ b}`. -/
private noncomputable def permSkipTwo (f : Equiv.Perm α) (a b : α) :
    Equiv.Perm {x : α // x ≠ a ∧ x ≠ b} where
  toFun := permSkipTwoFun f a b
  invFun := permSkipTwoFun f⁻¹ a b
  left_inv := permSkipTwoFun_inv f a b
  right_inv x := by simpa using permSkipTwoFun_inv f⁻¹ a b x

private lemma permSkipTwo_apply_of_ne (f : Equiv.Perm α) (a b : α)
    {x : {x : α // x ≠ a ∧ x ≠ b}} (h : f x.1 ≠ a ∧ f x.1 ≠ b) :
    (permSkipTwo f a b x).1 = f x.1 := by
  classical
  change (permSkipTwoFun f a b x).1 = f x.1
  unfold permSkipTwoFun
  rw [dif_pos h]

private lemma permSkipTwo_sameCycle_iff (f : Equiv.Perm α) (a b : α)
    (x y : {x : α // x ≠ a ∧ x ≠ b}) :
    (permSkipTwo f a b).SameCycle x y ↔ f.SameCycle x.1 y.1 := by
  classical
  have hstep_fwd : ∀ z : {x : α // x ≠ a ∧ x ≠ b},
      f.SameCycle z.1 (permSkipTwo f a b z).1 := fun z ↦ by
    change f.SameCycle z.1 (permSkipTwoFun f a b z).1
    unfold permSkipTwoFun
    split_ifs
    · exact ⟨1, by simp⟩
    · exact ⟨2, by rw [show (2 : ℤ) = 1 + 1 from rfl, zpow_add, zpow_one, Equiv.Perm.mul_apply]⟩
    · exact ⟨3, by
        rw [show (3 : ℤ) = 1 + (1 + 1) from rfl, zpow_add, zpow_add, zpow_one,
          Equiv.Perm.mul_apply, Equiv.Perm.mul_apply]⟩
  constructor
  · rintro ⟨k, rfl⟩
    induction k using Int.induction_on with
    | zero => exact Equiv.Perm.SameCycle.rfl
    | succ n ih =>
      rw [show (n : ℤ) + 1 = 1 + (n : ℤ) by omega, zpow_add, zpow_one, Equiv.Perm.mul_apply]
      exact ih.trans (hstep_fwd _)
    | pred n ih =>
      have hst := hstep_fwd ((permSkipTwo f a b ^ (-(n : ℤ) - 1)) x)
      have heq : permSkipTwo f a b ((permSkipTwo f a b ^ (-(n : ℤ) - 1)) x) =
          (permSkipTwo f a b ^ (-(n : ℤ))) x := by
        conv_rhs =>
          rw [show -(n : ℤ) = (1 : ℤ) + (-(n : ℤ) - 1) by omega, zpow_add, zpow_one,
            Equiv.Perm.mul_apply]
      rw [heq] at hst
      exact ih.trans hst.symm
  · intro hsc
    have hnat : ∀ (n : ℕ) (u v : {x : α // x ≠ a ∧ x ≠ b}),
        (f ^ n) u.1 = v.1 → (permSkipTwo f a b).SameCycle u v := by
      intro n
      induction n using Nat.strong_induction_on with
      | _ n ih =>
        intro u v hfn
        cases n with
        | zero =>
          have : u = v := Subtype.ext (by simpa using hfn)
          subst this; exact Equiv.Perm.SameCycle.rfl
        | succ m =>
          have h1 : (f ^ (m + 1)) u.1 = (f ^ m) (f u.1) := by
            rw [pow_succ, Equiv.Perm.mul_apply]
          rw [h1] at hfn
          by_cases hc1 : f u.1 ≠ a ∧ f u.1 ≠ b
          · let u1 : {x : α // x ≠ a ∧ x ≠ b} := ⟨f u.1, hc1⟩
            have hu1 : permSkipTwo f a b u = u1 := Subtype.ext (permSkipTwo_apply_of_ne f a b hc1)
            have hsc1 : (permSkipTwo f a b).SameCycle u u1 := ⟨1, by simpa using hu1⟩
            exact hsc1.trans (ih m (by omega) u1 v hfn)
          · cases m with
            | zero =>
              exfalso; simp only [pow_zero, Equiv.Perm.one_apply] at hfn
              exact hc1 (hfn ▸ v.2)
            | succ m' =>
              have h2 : (f ^ (m' + 1)) (f u.1) = (f ^ m') (f (f u.1)) := by
                rw [pow_succ, Equiv.Perm.mul_apply]
              rw [h2] at hfn
              by_cases hc2 : f (f u.1) ≠ a ∧ f (f u.1) ≠ b
              · let u2 : {x : α // x ≠ a ∧ x ≠ b} := ⟨f (f u.1), hc2⟩
                have hu2 : permSkipTwo f a b u = u2 := by
                  apply Subtype.ext; change (permSkipTwoFun f a b u).1 = f (f u.1)
                  unfold permSkipTwoFun
                  rw [dif_neg hc1,
                    dif_pos hc2]
                have hsc2 : (permSkipTwo f a b).SameCycle u u2 := ⟨1, by simpa using hu2⟩
                exact hsc2.trans (ih m' (by omega) u2 v hfn)
              · cases m' with
                | zero =>
                  exfalso; simp only [pow_zero, Equiv.Perm.one_apply] at hfn
                  exact hc2 (hfn ▸ v.2)
                | succ m'' =>
                  have h3 : (f ^ (m'' + 1)) (f (f u.1)) = (f ^ m'') (f (f (f u.1))) := by
                    rw [pow_succ, Equiv.Perm.mul_apply]
                  rw [h3] at hfn
                  let u3 : {x : α // x ≠ a ∧ x ≠ b} := permSkipTwo f a b u
                  have hu3 : u3.1 = f (f (f u.1)) := by
                    change (permSkipTwoFun f a b u).1 = f (f (f u.1))
                    unfold permSkipTwoFun
                    rw [dif_neg hc1,
                      dif_neg hc2]
                  have hsc3 : (permSkipTwo f a b).SameCycle u u3 := ⟨1, by simp [u3]⟩
                  exact hsc3.trans (ih m'' (by omega) u3 v (hu3.symm ▸ hfn))
    rcases hsc with ⟨k, hk⟩
    cases k with
    | ofNat n => exact hnat n x y (by simpa using hk)
    | negSucc n =>
      have hk' : (f ^ (n + 1)) y.1 = x.1 := by
        have h1 : (f ^ ((n + 1 : ℕ) : ℤ)) ((f ^ Int.negSucc n) x.1) = x.1 := by
          rw [← Equiv.Perm.mul_apply, ← zpow_add,
            show ((n + 1 : ℕ) : ℤ) + Int.negSucc n = 0 by omega, zpow_zero, Equiv.Perm.one_apply]
        rw [hk, zpow_natCast] at h1
        exact h1
      exact (hnat (n + 1) y x hk').symm

private lemma permOrbitCount_permSkipTwo_of_twoCycle [Finite α] (f : Equiv.Perm α) {a b : α}
    (h2c : f a = b ∧ f b = a) :
    permOrbitCount (permSkipTwo f a b) + 1 = permOrbitCount f := by
  classical
  let Q₀ := Quotient (Equiv.Perm.SameCycle.setoid (permSkipTwo f a b))
  let Q := Quotient (Equiv.Perm.SameCycle.setoid f)
  let ι : Q₀ → Q := Quotient.map' Subtype.val fun _ _ h ↦ (permSkipTwo_sameCycle_iff f a b _ _).mp h
  have hι_inj : Function.Injective ι := fun q₁ q₂ hq ↦ by
    rcases Quotient.exists_rep q₁ with ⟨x, rfl⟩
    rcases Quotient.exists_rep q₂ with ⟨y, rfl⟩
    exact Quotient.sound ((permSkipTwo_sameCycle_iff f a b x y).mpr (Quotient.exact hq))
  let qa : Q := ⟦a⟧
  have hrange : Set.range ι = {q : Q | q ≠ qa} := by
    ext q
    constructor
    · rintro ⟨q₀, rfl⟩ heq
      rcases Quotient.exists_rep q₀ with ⟨x, rfl⟩
      have hsc : f.SameCycle x.1 a := Quotient.exact heq
      have hclosed : ∀ k : ℤ, (f ^ k) a = a ∨ (f ^ k) a = b := fun k ↦ by
        induction k using Int.induction_on with
        | zero => exact Or.inl rfl
        | succ n ih =>
          rw [show (n : ℤ) + 1 = 1 + (n : ℤ) by omega, zpow_add, zpow_one, Equiv.Perm.mul_apply]
          rcases ih with h | h
          · rw [h, h2c.1]; exact Or.inr rfl
          · rw [h, h2c.2]; exact Or.inl rfl
        | pred n ih =>
          rw [show -(n : ℤ) - 1 = (-1) + -(n : ℤ) by omega, zpow_add, zpow_neg_one,
            Equiv.Perm.mul_apply]
          have hfa_inv : f⁻¹ a = b := f.injective ((f.apply_symm_apply a).trans h2c.2.symm)
          have hfb_inv : f⁻¹ b = a := f.injective ((f.apply_symm_apply b).trans h2c.1.symm)
          rcases ih with h | h
          · rw [h, hfa_inv]; exact Or.inr rfl
          · rw [h, hfb_inv]; exact Or.inl rfl
      rcases hsc.symm with ⟨k, hk⟩
      rcases hclosed k with h | h
      · exact x.2.1 (hk.symm.trans h)
      · exact x.2.2 (hk.symm.trans h)
    · intro hne
      rcases Quotient.exists_rep q with ⟨z, rfl⟩
      have hza : z ≠ a := fun h ↦ hne (h ▸ rfl)
      have hzb : z ≠ b := fun h ↦ hne (Quotient.sound (h ▸ ⟨1, by simpa using h2c.2⟩))
      exact ⟨⟦⟨z, hza, hzb⟩⟧, rfl⟩
  have hcard_range : Nat.card Q₀ = Nat.card {q : Q | q ≠ qa} := by
    rw [← hrange]; exact (Nat.card_range_of_injective hι_inj).symm
  have h1 := Set.ncard_sdiff_singleton_add_one (Set.mem_univ qa) (Set.toFinite _)
  rw [← Set.compl_eq_univ_sdiff] at h1
  rw [permOrbitCount_def, permOrbitCount_def, hcard_range]
  have heqS : ({q : Q | q ≠ qa} : Set Q) = ({qa}ᶜ : Set Q) := by ext x; simp
  rw [heqS]
  simpa [Set.ncard_def, Set.ncard_univ, ENat.card_eq_coe_natCard, ENat.toNat_natCast] using h1

private lemma permOrbitCount_permSkipTwo_of_not_twoCycle (f : Equiv.Perm α) {a b : α}
    (ha_ne : f a ≠ a) (hb_ne : f b ≠ b) (hnot : ¬ (f a = b ∧ f b = a)) :
    permOrbitCount (permSkipTwo f a b) = permOrbitCount f := by
  classical
  let Q₀ := Quotient (Equiv.Perm.SameCycle.setoid (permSkipTwo f a b))
  let Q := Quotient (Equiv.Perm.SameCycle.setoid f)
  let ι : Q₀ → Q := Quotient.map' Subtype.val fun _ _ h ↦ (permSkipTwo_sameCycle_iff f a b _ _).mp h
  have hι_inj : Function.Injective ι := fun q₁ q₂ hq ↦ by
    rcases Quotient.exists_rep q₁ with ⟨x, rfl⟩
    rcases Quotient.exists_rep q₂ with ⟨y, rfl⟩
    exact Quotient.sound ((permSkipTwo_sameCycle_iff f a b x y).mpr (Quotient.exact hq))
  have hι_surj : Function.Surjective ι := fun q ↦ by
    rcases Quotient.exists_rep q with ⟨z, rfl⟩
    by_cases hz : z ≠ a ∧ z ≠ b
    · exact ⟨⟦⟨z, hz⟩⟧, rfl⟩
    · have hzab : z = a ∨ z = b := by by_contra h; push Not at h; exact hz h
      have hex_out : ∃ w : α, (w ≠ a ∧ w ≠ b) ∧ f.SameCycle w z := by
        rcases hzab with hza | hzb
        · rw [hza]
          by_cases hfa : f a = b
          · have hfb : f b ≠ a := fun h ↦ hnot ⟨hfa, h⟩
            exact ⟨f b, ⟨hfb, hb_ne⟩, Equiv.Perm.SameCycle.symm
              ⟨2, by
                rw [show (2 : ℤ) = 1 + 1 from rfl, zpow_add, zpow_one, Equiv.Perm.mul_apply, hfa]⟩⟩
          · exact ⟨f a, ⟨ha_ne, hfa⟩, Equiv.Perm.SameCycle.symm ⟨1, by simp⟩⟩
        · rw [hzb]
          by_cases hfb : f b = a
          · have hfa : f a ≠ b := fun h ↦ hnot ⟨h, hfb⟩
            exact ⟨f a, ⟨ha_ne, hfa⟩, Equiv.Perm.SameCycle.symm
              ⟨2, by
                rw [show (2 : ℤ) = 1 + 1 from rfl, zpow_add, zpow_one, Equiv.Perm.mul_apply, hfb]⟩⟩
          · exact ⟨f b, ⟨hfb, hb_ne⟩, Equiv.Perm.SameCycle.symm ⟨1, by simp⟩⟩
      obtain ⟨w, hw, hsc⟩ := hex_out
      exact ⟨⟦⟨w, hw⟩⟧, Quotient.sound hsc⟩
  rw [permOrbitCount_def, permOrbitCount_def]
  exact Nat.card_congr (Equiv.ofBijective ι ⟨hι_inj, hι_surj⟩)

/-- Single-edge contraction in a finite planar map when the contracted endpoints share no common
neighbor (`G.neighborSet x ∩ G.neighborSet y = ∅`): produces a genus-0 planar map on
`G.contractEdge s(x, y)` whose cyclic rotation is identical to `R` at every vertex `z ∉ {x, y}`. -/
private theorem exists_isPlanarMap_contractEdge_of_disjoint_nbhd [Finite V] {G : SimpleGraph V}
    {R : G.RotationScheme} (hP : R.IsPlanarMap) {x y : V} (hxy : G.Adj x y)
    (hdisj : G.neighborSet x ∩ G.neighborSet y = ∅) :
    ∃ R' : (G.contractEdge s(x, y)).RotationScheme,
      R'.IsPlanarMap ∧
      ∀ (d : G.Dart) (h1 : d.fst ≠ x ∧ d.fst ≠ y) (h2 : d.snd ≠ x ∧ d.snd ≠ y),
        let π := contractProj s(x, y)
        let d' : (G.contractEdge s(x, y)).Dart :=
          ⟨(π d.fst, π d.snd), contractEdge_adj_iff.mpr
            ⟨fun hp ↦ by
              rcases contractProj_eq_iff.mp hp with heq | hpair
              · exact d.adj.ne heq
              · rcases Sym2.eq_iff.mp hpair with ⟨rfl, _⟩ | ⟨rfl, _⟩
                · exact h1.1 rfl
                · exact h1.2 rfl,
              d.fst, d.snd, d.adj, rfl, rfl⟩⟩
        (R'.rot d').fst = π d.fst ∧ (R'.rot d').snd = π (R.rot d).snd := by
  classical
  let e : Sym2 V := s(x, y)
  let H := G.contractEdge e
  let π := contractProj e
  let d₀ : G.Dart := ⟨(x, y), hxy⟩
  have hd₀_ne : d₀ ≠ d₀.symm := fun h ↦ hxy.ne (congrArg (fun z : G.Dart ↦ z.fst) h)
  have hπ_xy : π x = π y := contractProj_eq_iff.mpr (Or.inr rfl)
  have hπ_eq_x : ∀ w : V, π w = π x ↔ w = x ∨ w = y := fun w ↦ by
    rw [contractProj_eq_iff]
    constructor
    · rintro (rfl | hp)
      · exact Or.inl rfl
      · rcases Sym2.eq_iff.mp hp with ⟨rfl, _⟩ | ⟨rfl, _⟩
        · exact Or.inl rfl
        · exact Or.inr rfl
    · rintro (rfl | rfl)
      · exact Or.inl rfl
      · exact Or.inr Sym2.eq_swap
  have hdisj' : ∀ w : V, ¬ (G.Adj x w ∧ G.Adj y w) := fun w hw ↦ by
    have : w ∈ G.neighborSet x ∩ G.neighborSet y := hw
    rw [hdisj] at this; exact this
  -- Bijection `eDart : H.Dart ≃ {d : G.Dart // d ≠ d₀ ∧ d ≠ d₀.symm}`
  have hproj_adj : ∀ d : G.Dart, d ≠ d₀ → d ≠ d₀.symm → H.Adj (π d.fst) (π d.snd) :=
    fun d h1 h2 ↦ contractEdge_adj_iff.mpr ⟨fun hp ↦ by
      rcases contractProj_eq_iff.mp hp with heq | hpair
      · exact d.adj.ne heq
      · rcases Sym2.eq_iff.mp hpair with ⟨hf, hs⟩ | ⟨hf, hs⟩
        · exact h1 (Dart.ext _ _ (Prod.ext hf hs))
        · exact h2 (Dart.ext _ _ (Prod.ext hf hs)),
      d.fst, d.snd, d.adj, rfl, rfl⟩
  have hlift_uniq : ∀ dH : H.Dart,
      ∃! d : {d : G.Dart // d ≠ d₀ ∧ d ≠ d₀.symm},
        π d.1.fst = dH.fst ∧ π d.1.snd = dH.snd := fun dH ↦ by
    obtain ⟨hne, a, b, hab, ha, hb⟩ := contractEdge_adj_iff.mp dH.adj
    have hd_ne1 : (⟨(a, b), hab⟩ : G.Dart) ≠ d₀ := fun h ↦
      hne (ha.symm.trans ((congrArg (fun z : G.Dart ↦ π z.fst) h).trans
        (hπ_xy.trans ((congrArg (fun z : G.Dart ↦ π z.snd) h).symm.trans hb))))
    have hd_ne2 : (⟨(a, b), hab⟩ : G.Dart) ≠ d₀.symm := fun h ↦
      hne (ha.symm.trans ((congrArg (fun z : G.Dart ↦ π z.fst) h).trans
        (hπ_xy.symm.trans ((congrArg (fun z : G.Dart ↦ π z.snd) h).symm.trans hb))))
    refine ⟨⟨⟨(a, b), hab⟩, hd_ne1, hd_ne2⟩, ⟨ha, hb⟩, ?_⟩
    rintro ⟨d', hd1', hd2'⟩ ⟨ha', hb'⟩
    apply Subtype.ext; apply Dart.ext
    have ha_eq : d'.fst = a := by
      rcases contractProj_eq_iff.mp (ha'.trans ha.symm) with h | hp
      · exact h
      · exfalso
        have hbeq : d'.snd = b := by
          rcases contractProj_eq_iff.mp (hb'.trans hb.symm) with h | hpb
          · exact h
          · exfalso
            have h1 : π d'.fst = π x := by
              rcases Sym2.eq_iff.mp hp with ⟨h1', _⟩ | ⟨h1', _⟩
              · rw [h1']
              · rw [h1', hπ_xy]
            have h2 : π d'.snd = π x := by
              rcases Sym2.eq_iff.mp hpb with ⟨h2', _⟩ | ⟨h2', _⟩
              · rw [h2']
              · rw [h2', hπ_xy]
            exact hne (ha'.symm.trans (h1.trans (h2.symm.trans hb')))
        rcases Sym2.eq_iff.mp hp with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact hdisj' b ⟨h1 ▸ hbeq ▸ d'.adj, h2 ▸ hab⟩
        · exact hdisj' b ⟨h2 ▸ hab, h1 ▸ hbeq ▸ d'.adj⟩
    have hb_eq : d'.snd = b := by
      rcases contractProj_eq_iff.mp (hb'.trans hb.symm) with h | hp
      · exact h
      · exfalso
        rcases Sym2.eq_iff.mp hp with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact hdisj' a ⟨(h1 ▸ ha_eq ▸ d'.adj).symm, (h2 ▸ hab).symm⟩
        · exact hdisj' a ⟨(h2 ▸ hab).symm, (h1 ▸ ha_eq ▸ d'.adj).symm⟩
    exact Prod.ext ha_eq hb_eq
  let eDart : H.Dart ≃ {d : G.Dart // d ≠ d₀ ∧ d ≠ d₀.symm} :=
    { toFun := fun dH ↦ (hlift_uniq dH).choose
      invFun := fun d ↦ ⟨(π d.1.fst, π d.1.snd), hproj_adj d.1 d.2.1 d.2.2⟩
      left_inv := fun dH ↦ Dart.ext _ _ (Prod.ext (hlift_uniq dH).choose_spec.1.1
        (hlift_uniq dH).choose_spec.1.2)
      right_inv := fun d ↦ ((hlift_uniq _).choose_spec.2 d ⟨rfl, rfl⟩).symm }
  have heDart_symm : ∀ d : {d : G.Dart // d ≠ d₀ ∧ d ≠ d₀.symm},
      eDart (eDart.symm d).symm = ⟨d.1.symm,
        fun h ↦ d.2.2 (by simpa using congrArg Dart.symm h),
        fun h ↦ d.2.1 (by simpa using congrArg Dart.symm h)⟩ := fun d ↦ by
    apply eDart.symm.injective
    rw [eDart.symm_apply_apply]; rfl
  -- Define spliced rotation permutation `τ := R.rot * swap d₀ d₀.symm` and skip `{d₀, d₀.symm}`
  let τ : Equiv.Perm G.Dart := R.rot * Equiv.swap d₀ d₀.symm
  have hτ_fst : ∀ d : G.Dart, π (τ d).fst = π d.fst := fun d ↦ by
    change π (R.rot (Equiv.swap d₀ d₀.symm d)).fst = π d.fst
    rw [R.fst_rot]
    by_cases h1 : d = d₀
    · subst h1; simp [d₀, hπ_xy]
    · by_cases h2 : d = d₀.symm
      · subst h2; simp [d₀, hπ_xy]
      · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
  let σ : Equiv.Perm {d : G.Dart // d ≠ d₀ ∧ d ≠ d₀.symm} := permSkipTwo τ d₀ d₀.symm
  have hσ_fst : ∀ d : {d : G.Dart // d ≠ d₀ ∧ d ≠ d₀.symm}, π (σ d).1.fst = π d.1.fst := by
    intro d
    change π (permSkipTwoFun τ d₀ d₀.symm d).1.fst = π d.1.fst
    unfold permSkipTwoFun
    split_ifs <;> simp [hτ_fst]
  have hτ_trans : ∀ d₁ d₂ : G.Dart, π d₁.fst = π d₂.fst → τ.SameCycle d₁ d₂ := by
    intro d₁ d₂ hfst
    have hτ_sc_rot : ∀ a b : G.Dart, R.rot.SameCycle a b →
        (a.fst ≠ x ∧ a.fst ≠ y → τ.SameCycle a b) := by
      intro a b hsc hne
      rcases hsc with ⟨k, rfl⟩
      have hpow : ∀ m : ℤ, (τ ^ m) a = (R.rot ^ m) a := fun m ↦ by
        have hfst_rot : ∀ n : ℤ, ((R.rot ^ n) a).fst = a.fst := fun n ↦ by
          induction n using Int.induction_on with
          | zero => rfl
          | succ r ih =>
            rw [show (r : ℤ) + 1 = 1 + (r : ℤ) by omega, zpow_add, zpow_one,
              Equiv.Perm.mul_apply, R.fst_rot, ih]
          | pred r ih =>
            rw [show -(r : ℤ) - 1 = (-1) + -(r : ℤ) by omega, zpow_add, zpow_neg_one,
              Equiv.Perm.mul_apply]
            have h3 := R.fst_rot (R.rot⁻¹ ((R.rot ^ (-(r : ℤ))) a))
            have hri : R.rot (R.rot⁻¹ ((R.rot ^ (-(r : ℤ))) a)) = (R.rot ^ (-(r : ℤ))) a :=
              R.rot.apply_symm_apply _
            rw [hri] at h3
            exact h3.symm.trans ih
        induction m using Int.induction_on with
        | zero => rfl
        | succ r ih =>
          rw [show (r : ℤ) + 1 = 1 + (r : ℤ) by omega, zpow_add, zpow_one, zpow_add, zpow_one]
          change τ ((τ ^ (r : ℤ)) a) = R.rot ((R.rot ^ (r : ℤ)) a)
          rw [ih]
          have h1 : (R.rot ^ (r : ℤ)) a ≠ d₀ := fun h ↦ hne.1 ((hfst_rot r).symm.trans
            (congrArg (fun z : G.Dart ↦ z.fst) h))
          have h2 : (R.rot ^ (r : ℤ)) a ≠ d₀.symm := fun h ↦ hne.2 ((hfst_rot r).symm.trans
            (congrArg (fun z : G.Dart ↦ z.fst) h))
          change R.rot (Equiv.swap d₀ d₀.symm ((R.rot ^ (r : ℤ)) a)) = _
          rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
        | pred r ih =>
          rw [show -(r : ℤ) - 1 = (-1) + -(r : ℤ) by omega, zpow_add, zpow_neg_one, zpow_add,
            zpow_neg_one]
          change τ⁻¹ ((τ ^ (-(r : ℤ))) a) = R.rot⁻¹ ((R.rot ^ (-(r : ℤ))) a)
          rw [ih]
          have hinv : τ⁻¹ = Equiv.swap d₀ d₀.symm * R.rot⁻¹ := by
            simp [τ, mul_inv_rev]
          rw [hinv, Equiv.Perm.mul_apply]
          have hri : R.rot (R.rot⁻¹ ((R.rot ^ (-(r : ℤ))) a)) = (R.rot ^ (-(r : ℤ))) a :=
            R.rot.apply_symm_apply _
          have h1 : R.rot⁻¹ ((R.rot ^ (-(r : ℤ))) a) ≠ d₀ := fun h ↦ by
            have h0 := congrArg (fun z : G.Dart ↦ z.fst) h
            have h3 := R.fst_rot (R.rot⁻¹ ((R.rot ^ (-(r : ℤ))) a))
            rw [hri, hfst_rot] at h3
            exact hne.1 (h3.trans h0)
          have h2 : R.rot⁻¹ ((R.rot ^ (-(r : ℤ))) a) ≠ d₀.symm := fun h ↦ by
            have h0 := congrArg (fun z : G.Dart ↦ z.fst) h
            have h3 := R.fst_rot (R.rot⁻¹ ((R.rot ^ (-(r : ℤ))) a))
            rw [hri, hfst_rot] at h3
            exact hne.2 (h3.trans h0)
          rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
      exact ⟨k, hpow k⟩
    by_cases hx1 : d₁.fst = x ∨ d₁.fst = y
    · have hreach_d0 : ∀ d : G.Dart, d.fst = x ∨ d.fst = y → τ.SameCycle d d₀ := by
        intro d hd
        have hstep_to_d0 : ∀ (u : G.Dart) (hu : u.fst = x ∨ u.fst = y),
            ∃ k : ℕ, (τ ^ k) u = d₀ ∨ (τ ^ k) u = d₀.symm := by
          intro u hu
          have hsc : R.rot.SameCycle u (if u.fst = x then d₀ else d₀.symm) := by
            apply R.sameCycle_of_fst_eq
            split_ifs with h
            · exact h
            · exact hu.resolve_left h
          have hex : ∃ k : ℕ, (R.rot ^ k) u = d₀ ∨ (R.rot ^ k) u = d₀.symm := by
            have _ : Finite G.Dart := Finite.of_injective Dart.toProd Dart.toProd_injective
            obtain ⟨k, hk⟩ := Equiv.Perm.SameCycle.exists_nat_pow_eq hsc
            refine ⟨k, ?_⟩
            split_ifs at hk <;> [exact Or.inl hk; exact Or.inr hk]
          let k₀ := Nat.find hex
          have hk₀ := Nat.find_spec hex
          have heq_pow : ∀ j ≤ k₀, (τ ^ j) u = (R.rot ^ j) u := fun j hj ↦ by
            induction j with
            | zero => rfl
            | succ r ih =>
              have hr_lt : r < k₀ := by omega
              have hnot := Nat.find_min hex hr_lt
              push Not at hnot
              rw [pow_succ' τ r, pow_succ' R.rot r]
              change τ ((τ ^ r) u) = R.rot ((R.rot ^ r) u)
              rw [ih (by omega)]
              change R.rot (Equiv.swap d₀ d₀.symm ((R.rot ^ r) u)) = _
              rw [Equiv.swap_apply_of_ne_of_ne hnot.1 hnot.2]
          exact ⟨k₀, (heq_pow k₀ le_rfl).symm ▸ hk₀⟩
        have hsc_0 : τ.SameCycle d₀ d₀.symm := by
          have hex : ∃ k : ℕ, 0 < k ∧ (R.rot ^ k) d₀.symm = d₀.symm := by
            have _ : Finite G.Dart := Finite.of_injective Dart.toProd Dart.toProd_injective
            exact ⟨orderOf R.rot, orderOf_pos R.rot, by rw [pow_orderOf_eq_one]; rfl⟩
          let m := Nat.find hex
          obtain ⟨hm_pos, hm_eq⟩ := Nat.find_spec hex
          have hpow_m : ∀ j, 1 ≤ j → j ≤ m → (τ ^ j) d₀ = (R.rot ^ j) d₀.symm := fun j hj1 hjm ↦ by
            induction j with
            | zero => omega
            | succ r ih =>
              by_cases hr0 : r = 0
              · subst hr0; simp [τ]
              · have hr_lt : r < m := by omega
                have hne_s : (R.rot ^ r) d₀.symm ≠ d₀.symm := fun h ↦
                  Nat.find_min hex hr_lt ⟨by omega, h⟩
                have hne_0 : (R.rot ^ r) d₀.symm ≠ d₀ := fun h ↦ by
                  have hfst_r : ((R.rot ^ r) d₀.symm).fst = y := by
                    clear ih hne_s h hjm hr_lt hj1 hr0
                    induction r with
                    | zero => rfl
                    | succ s ihs =>
                      rw [pow_succ' R.rot s]
                      change (R.rot ((R.rot ^ s) d₀.symm)).fst = y
                      rw [R.fst_rot, ihs]
                  exact hxy.ne (hfst_r.symm.trans (congrArg (fun z : G.Dart ↦ z.fst) h)).symm
                rw [pow_succ' τ r, pow_succ' R.rot r]
                change τ ((τ ^ r) d₀) = R.rot ((R.rot ^ r) d₀.symm)
                rw [ih (by omega) (by omega)]
                change R.rot (Equiv.swap d₀ d₀.symm ((R.rot ^ r) d₀.symm)) = _
                rw [Equiv.swap_apply_of_ne_of_ne hne_0 hne_s]
          exact ⟨(m : ℤ), by rw [zpow_natCast, hpow_m m hm_pos le_rfl, hm_eq]⟩
        obtain ⟨k, hk | hk⟩ := hstep_to_d0 d hd
        · exact ⟨(k : ℤ), by simpa using hk⟩
        · have hsc' : τ.SameCycle d d₀.symm := ⟨(k : ℤ), by simpa using hk⟩
          exact hsc'.trans hsc_0.symm
      have hx2 : d₂.fst = x ∨ d₂.fst = y :=
        (hπ_eq_x d₂.fst).mp (hfst.symm.trans ((hπ_eq_x d₁.fst).mpr hx1))
      exact (hreach_d0 d₁ hx1).trans (hreach_d0 d₂ hx2).symm
    · push Not at hx1
      have hfst_eq : d₁.fst = d₂.fst := by
        rcases contractProj_eq_iff.mp hfst with h | hp
        · exact h
        · exfalso
          rcases Sym2.eq_iff.mp hp with ⟨rfl, _⟩ | ⟨rfl, _⟩
          · exact hx1.1 rfl
          · exact hx1.2 rfl
      exact hτ_sc_rot d₁ d₂ (R.sameCycle_of_fst_eq hfst_eq) hx1
  let R' : H.RotationScheme :=
    { rot := eDart.symm.permCongr σ
      fst_rot := fun dH ↦ by
        simp only [Equiv.permCongr_apply, Equiv.symm_symm]
        have h1 := hσ_fst (eDart dH)
        change π (σ (eDart dH)).1.fst = dH.fst
        rw [h1]
        exact (hlift_uniq dH).choose_spec.1.1
      sameCycle_of_fst_eq := fun {d₁ d₂} hfst ↦ by
        have hfst' : π (eDart d₁).1.fst = π (eDart d₂).1.fst :=
          (hlift_uniq d₁).choose_spec.1.1.trans (hfst.trans (hlift_uniq d₂).choose_spec.1.1.symm)
        have hsc_σ : σ.SameCycle (eDart d₁) (eDart d₂) :=
          (permSkipTwo_sameCycle_iff τ d₀ d₀.symm _ _).mpr (hτ_trans _ _ hfst')
        rcases hsc_σ with ⟨k, hk⟩
        refine ⟨k, ?_⟩
        have hp : (eDart.symm.permCongr σ) ^ k = eDart.symm.permCongr (σ ^ k) :=
          (map_zpow (Equiv.permCongrHom eDart.symm) σ k).symm
        rw [hp, Equiv.permCongr_apply, Equiv.symm_symm, hk, eDart.symm_apply_apply] }
  -- Key identity: `eDart.permCongr R'.facePerm = permSkipTwo R.facePerm d₀ d₀.symm`
  have hfp_eq : eDart.permCongr R'.facePerm = permSkipTwo R.facePerm d₀ d₀.symm := by
    apply Equiv.ext; intro d; apply Subtype.ext
    have hrot_app : eDart (R'.rot (eDart.symm d).symm) = σ (eDart (eDart.symm d).symm) := by
      simp [R', Equiv.permCongr_apply]
    change (eDart (R'.rot (eDart.symm d).symm)).1 = (permSkipTwo R.facePerm d₀ d₀.symm d).1
    rw [hrot_app, heDart_symm]
    change (permSkipTwoFun τ d₀ d₀.symm _).1 = (permSkipTwoFun R.facePerm d₀ d₀.symm d).1
    unfold permSkipTwoFun
    have hτ1 : τ d.1.symm = R.facePerm d.1 := by
      change R.rot (Equiv.swap d₀ d₀.symm d.1.symm) = R.rot d.1.symm
      rw [Equiv.swap_apply_of_ne_of_ne (fun h ↦ d.2.2 (by simpa using congrArg Dart.symm h))
        (fun h ↦ d.2.1 (by simpa using congrArg Dart.symm h))]
    have hτd0 : τ d₀ = R.facePerm d₀ := by
      change R.rot (Equiv.swap d₀ d₀.symm d₀) = R.rot d₀.symm
      rw [Equiv.swap_apply_left]
    have hτd0s : τ d₀.symm = R.facePerm d₀.symm := by
      change R.rot (Equiv.swap d₀ d₀.symm d₀.symm) = R.rot d₀
      rw [Equiv.swap_apply_right]
    by_cases h1 : R.facePerm d.1 ≠ d₀ ∧ R.facePerm d.1 ≠ d₀.symm
    · have h1L : τ d.1.symm ≠ d₀ ∧ τ d.1.symm ≠ d₀.symm := by rw [hτ1]; exact h1
      rw [dif_pos h1L, dif_pos h1]
      exact hτ1
    · have h1L : ¬ (τ d.1.symm ≠ d₀ ∧ τ d.1.symm ≠ d₀.symm) := by rw [hτ1]; exact h1
      have h1' : R.facePerm d.1 = d₀ ∨ R.facePerm d.1 = d₀.symm := by
        by_contra h; push Not at h; exact h1 h
      have hτ2 : τ (τ d.1.symm) = R.facePerm (R.facePerm d.1) := by
        rw [hτ1]
        rcases h1' with h | h
        · rw [h, hτd0]
        · rw [h, hτd0s]
      by_cases h2 : R.facePerm (R.facePerm d.1) ≠ d₀ ∧ R.facePerm (R.facePerm d.1) ≠ d₀.symm
      · have h2L : τ (τ d.1.symm) ≠ d₀ ∧ τ (τ d.1.symm) ≠ d₀.symm := by rw [hτ2]; exact h2
        rw [dif_neg h1L, dif_pos h2L,
          dif_neg h1, dif_pos h2]
        exact hτ2
      · have h2L : ¬ (τ (τ d.1.symm) ≠ d₀ ∧ τ (τ d.1.symm) ≠ d₀.symm) := by rw [hτ2]; exact h2
        have h2' : R.facePerm (R.facePerm d.1) = d₀ ∨ R.facePerm (R.facePerm d.1) = d₀.symm := by
          by_contra h; push Not at h; exact h2 h
        have hτ3 : τ (τ (τ d.1.symm)) = R.facePerm (R.facePerm (R.facePerm d.1)) := by
          rw [hτ2]
          rcases h2' with h | h
          · rw [h, hτd0]
          · rw [h, hτd0s]
        rw [dif_neg h1L, dif_neg h2L,
          dif_neg h1, dif_neg h2]
        exact hτ3
  -- Euler characteristic preservation: `V' = V - 1`, `E' = E - 1`, `F' = F`, `C' = C`
  have hV : Nat.card (Quotient (edgeSetoid e)) + 1 = Nat.card V :=
    hxy.natCard_quotient_edgeSetoid_add_one
  have hE : Nat.card H.edgeSet + 1 = Nat.card G.edgeSet := by
    have h1 := hxy.ncard_edgeSet_eq_ncard_contractEdge_add
    rw [hdisj, Set.ncard_empty, add_zero] at h1
    simpa only [Set.ncard_def, Nat.card_coe_set_eq] using h1.symm
  have hC : compCount H = compCount G := by
    have hreach_rep : ∀ w (q : Quotient (edgeSetoid e)), π w = q →
        G.Reachable q.exists_rep.choose w := fun w q hq ↦ by
      rcases contractProj_eq_iff.mp (q.exists_rep.choose_spec.trans hq.symm) with h | hp
      · exact h ▸ Reachable.rfl
      · rcases Sym2.eq_iff.mp hp with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [h1, h2]; exact hxy.reachable
        · rw [h1, h2]; exact hxy.symm.reachable
    have hlift_H : ∀ (q₁ q₂ : Quotient (edgeSetoid e)), H.Walk q₁ q₂ →
        G.connectedComponentMk q₁.exists_rep.choose =
          G.connectedComponentMk q₂.exists_rep.choose := by
      intro q₁ q₂ p
      induction p with
      | nil => rfl
      | cons hadj _ ih =>
        obtain ⟨_, a, b, hab, ha, hb⟩ := contractEdge_adj_iff.mp hadj
        exact (ConnectedComponent.eq.mpr
          ((hreach_rep a _ ha).trans (hab.reachable.trans (hreach_rep b _ hb).symm))).trans ih
    have hlift_G : ∀ (a b : V), G.Walk a b →
        H.connectedComponentMk (π a) = H.connectedComponentMk (π b) := by
      intro a b p
      induction p with
      | nil => rfl
      | @cons u v _ hab _ ih =>
        by_cases hp : π u = π v
        · exact (congrArg H.connectedComponentMk hp).trans ih
        · exact (ConnectedComponent.eq.mpr
            (contractEdge_adj_iff.mpr ⟨hp, u, v, hab, rfl, rfl⟩).reachable).trans ih
    refine Nat.card_congr
      { toFun := ConnectedComponent.lift (fun q ↦ G.connectedComponentMk q.exists_rep.choose)
          (fun q₁ q₂ p _ ↦ hlift_H q₁ q₂ p)
        invFun := ConnectedComponent.lift (fun v ↦ H.connectedComponentMk (π v))
          (fun a b p _ ↦ hlift_G a b p)
        left_inv := fun c ↦ ConnectedComponent.ind (fun q ↦ by
          change H.connectedComponentMk (π q.exists_rep.choose) = H.connectedComponentMk q
          rw [show π q.exists_rep.choose = q from q.exists_rep.choose_spec]) c
        right_inv := fun c ↦ ConnectedComponent.ind (fun v ↦ by
          change G.connectedComponentMk (π v).exists_rep.choose = G.connectedComponentMk v
          exact ConnectedComponent.eq.mpr (hreach_rep v (π v) rfl)) c }
  have hface_ne1 : R.facePerm d₀ ≠ d₀ := fun h ↦
    hxy.ne ((congrArg (fun z : G.Dart ↦ z.fst) h).symm.trans (R.fst_rot d₀.symm))
  have hface_ne2 : R.facePerm d₀.symm ≠ d₀.symm := fun h ↦
    hxy.ne ((R.fst_rot d₀).symm.trans (congrArg (fun z : G.Dart ↦ z.fst) h))
  have h2c_iff : (R.facePerm d₀ = d₀.symm ∧ R.facePerm d₀.symm = d₀) ↔
      (∀ w, ¬ H.Adj (π x) w) := by
    constructor
    · rintro ⟨h1, h2⟩ w hadj
      obtain ⟨hne, a, b, hab, ha, hb⟩ := contractEdge_adj_iff.mp hadj
      have ha_xy : a = x ∨ a = y := (hπ_eq_x a).mp ha
      have hb_not : b ≠ x ∧ b ≠ y :=
        ⟨fun h ↦ hne (((hπ_eq_x b).mpr (.inl h)).symm.trans hb),
         fun h ↦ hne (((hπ_eq_x b).mpr (.inr h)).symm.trans hb)⟩
      rcases ha_xy with hax | hay
      · have hab' : G.Adj x b := hax ▸ hab
        have hrot_d0 : R.rot d₀ = d₀ := h2
        have hsc := R.sameCycle_of_fst_eq (show (⟨(x, b), hab'⟩ : G.Dart).fst = d₀.fst from rfl)
        rcases hsc.symm with ⟨k, hk⟩
        have hfix : ∀ n : ℤ, (R.rot ^ n) d₀ = d₀ := fun n ↦ by
          induction n using Int.induction_on with
          | zero => rfl
          | succ r ih =>
            rw [show (r : ℤ) + 1 = 1 + (r : ℤ) by omega, zpow_add, zpow_one,
              Equiv.Perm.mul_apply, ih, hrot_d0]
          | pred r ih =>
            rw [show -(r : ℤ) - 1 = (-1) + -(r : ℤ) by omega, zpow_add, zpow_neg_one,
              Equiv.Perm.mul_apply, ih]
            exact R.rot.injective ((R.rot.apply_symm_apply d₀).trans hrot_d0.symm)
        exact hb_not.2 (congrArg (fun z : G.Dart ↦ z.snd) (hk.symm.trans (hfix k)))
      · have hab' : G.Adj y b := hay ▸ hab
        have hrot_d0s : R.rot d₀.symm = d₀.symm := h1
        have hsc := R.sameCycle_of_fst_eq
          (show (⟨(y, b), hab'⟩ : G.Dart).fst = d₀.symm.fst from rfl)
        rcases hsc.symm with ⟨k, hk⟩
        have hfix : ∀ n : ℤ, (R.rot ^ n) d₀.symm = d₀.symm := fun n ↦ by
          induction n using Int.induction_on with
          | zero => rfl
          | succ r ih =>
            rw [show (r : ℤ) + 1 = 1 + (r : ℤ) by omega, zpow_add, zpow_one,
              Equiv.Perm.mul_apply, ih, hrot_d0s]
          | pred r ih =>
            rw [show -(r : ℤ) - 1 = (-1) + -(r : ℤ) by omega, zpow_add, zpow_neg_one,
              Equiv.Perm.mul_apply, ih]
            exact R.rot.injective ((R.rot.apply_symm_apply d₀.symm).trans hrot_d0s.symm)
        exact hb_not.1 (congrArg (fun z : G.Dart ↦ z.snd) (hk.symm.trans (hfix k)))
    · intro hiso
      have huniq_x : ∀ d : G.Dart, d.fst = x → d = d₀ := fun d hd ↦ by
        by_cases hsy : d.snd = y
        · exact Dart.ext _ _ (Prod.ext hd hsy)
        · exfalso; apply hiso (π d.snd)
          exact contractEdge_adj_iff.mpr ⟨fun hp ↦ by
            rcases (hπ_eq_x d.snd).mp hp.symm with h | h
            · exact d.adj.ne (hd.trans h.symm)
            · exact hsy h, x, d.snd, hd ▸ d.adj, rfl, rfl⟩
      have huniq_y : ∀ d : G.Dart, d.fst = y → d = d₀.symm := fun d hd ↦ by
        by_cases hsx : d.snd = x
        · exact Dart.ext _ _ (Prod.ext hd hsx)
        · exfalso; apply hiso (π d.snd)
          exact contractEdge_adj_iff.mpr ⟨fun hp ↦ by
            rcases (hπ_eq_x d.snd).mp hp.symm with h | h
            · exact hsx h
            · exact d.adj.ne (hd.trans h.symm), y, d.snd, hd ▸ d.adj, hπ_xy.symm, rfl⟩
      exact ⟨huniq_y (R.rot d₀.symm) (R.fst_rot _), huniq_x (R.rot d₀) (R.fst_rot _)⟩
  have hiso_eq : isoCount G + (if ∀ w, ¬ H.Adj (π x) w then 1 else 0) = isoCount H := by
    change Nat.card {v : V // ∀ w, ¬ G.Adj v w} + _ =
      Nat.card {q : Quotient (edgeSetoid e) // ∀ w, ¬ H.Adj q w}
    have hnot_iso_xy : ∀ v : V, (∀ w, ¬ G.Adj v w) → v ≠ x ∧ v ≠ y := fun v hv ↦
      ⟨fun h ↦ hv y (h ▸ hxy), fun h ↦ hv x (h ▸ hxy.symm)⟩
    let IsoG := {v : V // ∀ w, ¬ G.Adj v w}
    let IsoH := {q : Quotient (edgeSetoid e) // ∀ w, ¬ H.Adj q w}
    let emb : IsoG → IsoH := fun ⟨v, hv⟩ ↦ ⟨π v, fun w hadj ↦ by
      obtain ⟨_, a, b, hab, ha, _⟩ := contractEdge_adj_iff.mp hadj
      have hav : a = v := by
        rcases contractProj_eq_iff.mp ha with h | hp
        · exact h
        · exfalso; rcases Sym2.eq_iff.mp hp with ⟨_, h2⟩ | ⟨_, h2⟩
          · exact (hnot_iso_xy v hv).2 h2
          · exact (hnot_iso_xy v hv).1 h2
      exact hv b (hav ▸ hab)⟩
    have hemb_inj : Function.Injective emb := fun ⟨v₁, hv₁⟩ ⟨v₂, hv₂⟩ heq ↦ by
      apply Subtype.ext
      rcases contractProj_eq_iff.mp (congrArg Subtype.val heq) with h | hp
      · exact h
      · exfalso; rcases Sym2.eq_iff.mp hp with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact (hnot_iso_xy v₁ hv₁).1 h1
        · exact (hnot_iso_xy v₁ hv₁).2 h1
    split_ifs with hiso_x
    · let qx : IsoH := ⟨π x, hiso_x⟩
      have hrange : Set.range emb = {q : IsoH | q ≠ qx} := by
        ext ⟨q, hq⟩
        constructor
        · rintro ⟨⟨v, hv⟩, heq⟩ hqx
          have h1 : π v = π x := (congrArg Subtype.val heq).trans (congrArg Subtype.val hqx)
          rcases (hπ_eq_x v).mp h1 with rfl | rfl
          · exact (hnot_iso_xy _ hv).1 rfl
          · exact (hnot_iso_xy _ hv).2 rfl
        · intro hne
          let v := q.exists_rep.choose
          have hvq : π v = q := q.exists_rep.choose_spec
          have hv_not : v ≠ x ∧ v ≠ y :=
            ⟨fun h ↦ hne (Subtype.ext (hvq.symm.trans (congrArg π h))),
             fun h ↦ hne (Subtype.ext (hvq.symm.trans ((congrArg π h).trans hπ_xy.symm)))⟩
          have hv_iso : ∀ w, ¬ G.Adj v w := fun w hvw ↦ by
            apply hq (π w)
            exact contractEdge_adj_iff.mpr ⟨fun hp ↦ by
              rcases contractProj_eq_iff.mp (hvq.trans hp) with h | hp'
              · exact hvw.ne h
              · rcases Sym2.eq_iff.mp hp' with ⟨h1, _⟩ | ⟨h1, _⟩
                · exact hv_not.1 h1
                · exact hv_not.2 h1, v, w, hvw, hvq, rfl⟩
          exact ⟨⟨v, hv_iso⟩, Subtype.ext hvq⟩
      have hcard_r : Nat.card IsoG = Nat.card {q : IsoH | q ≠ qx} := by
        rw [← hrange]; exact (Nat.card_range_of_injective hemb_inj).symm
      have h1 := Set.ncard_sdiff_singleton_add_one (Set.mem_univ qx) (Set.toFinite _)
      rw [← Set.compl_eq_univ_sdiff] at h1
      rw [hcard_r]
      have heqS : ({q : IsoH | q ≠ qx} : Set IsoH) = ({qx}ᶜ : Set IsoH) := by ext z; simp
      rw [heqS]
      simpa [Set.ncard_def, Set.ncard_univ, ENat.card_eq_coe_natCard, ENat.toNat_natCast] using h1
    · rw [add_zero]
      have hemb_surj : Function.Surjective emb := fun ⟨q, hq⟩ ↦ by
        have hqx : q ≠ π x := fun h ↦ hiso_x (h ▸ hq)
        let v := q.exists_rep.choose
        have hvq : π v = q := q.exists_rep.choose_spec
        have hv_not : v ≠ x ∧ v ≠ y :=
          ⟨fun h ↦ hqx (hvq.symm.trans (congrArg π h)),
           fun h ↦ hqx (hvq.symm.trans ((congrArg π h).trans hπ_xy.symm))⟩
        have hv_iso : ∀ w, ¬ G.Adj v w := fun w hvw ↦ by
          apply hq (π w)
          exact contractEdge_adj_iff.mpr ⟨fun hp ↦ by
            rcases contractProj_eq_iff.mp (hvq.trans hp) with h | hp'
            · exact hvw.ne h
            · rcases Sym2.eq_iff.mp hp' with ⟨h1, _⟩ | ⟨h1, _⟩
              · exact hv_not.1 h1
              · exact hv_not.2 h1, v, w, hvw, hvq, rfl⟩
        exact ⟨⟨v, hv_iso⟩, Subtype.ext hvq⟩
      exact Nat.card_congr (Equiv.ofBijective emb ⟨hemb_inj, hemb_surj⟩)
  have hF : R'.faceCount = R.faceCount := by
    have _ : Finite G.Dart := Finite.of_injective Dart.toProd Dart.toProd_injective
    change permOrbitCount R'.facePerm + isoCount H = permOrbitCount R.facePerm + isoCount G
    have horb : permOrbitCount R'.facePerm =
        permOrbitCount (permSkipTwo R.facePerm d₀ d₀.symm) := by
      rw [← hfp_eq, permOrbitCount_congr]
    by_cases h2c : R.facePerm d₀ = d₀.symm ∧ R.facePerm d₀.symm = d₀
    · have hskip := permOrbitCount_permSkipTwo_of_twoCycle R.facePerm h2c
      have hiso_x : ∀ w, ¬ H.Adj (π x) w := h2c_iff.mp h2c
      split_ifs at hiso_eq
      omega
    · have hskip := permOrbitCount_permSkipTwo_of_not_twoCycle R.facePerm hface_ne1 hface_ne2 h2c
      have hnot_iso : ¬ ∀ w, ¬ H.Adj (π x) w := fun h ↦ h2c (h2c_iff.mpr h)
      split_ifs at hiso_eq
      omega
  have hPR' : R'.IsPlanarMap := by
    rw [isPlanarMap_iff]
    change (Nat.card (Quotient (edgeSetoid e)) : ℤ) - (Nat.card H.edgeSet : ℤ) +
      (R'.faceCount : ℤ) = 2 * (compCount H : ℤ)
    rw [hC, hF]
    have hPG' : (Nat.card V : ℤ) - (Nat.card G.edgeSet : ℤ) + (R.faceCount : ℤ) =
        2 * (compCount G : ℤ) := (isPlanarMap_iff R).mp hP
    omega
  refine ⟨R', hPR', fun d h1 h2 ↦ ?_⟩
  let d' : H.Dart := ⟨(π d.fst, π d.snd), hproj_adj d
    (fun h ↦ h1.1 (congrArg (fun z : G.Dart ↦ z.fst) h))
    (fun h ↦ h1.2 (congrArg (fun z : G.Dart ↦ z.fst) h))⟩
  have hed : eDart d' = ⟨d, fun h ↦ h1.1 (congrArg (fun z : G.Dart ↦ z.fst) h),
      fun h ↦ h1.2 (congrArg (fun z : G.Dart ↦ z.fst) h)⟩ := by
    apply eDart.symm.injective; rw [eDart.symm_apply_apply]; rfl
  have hrot_ne1 : R.rot d ≠ d₀ := fun h ↦
    h1.1 ((R.fst_rot d).symm.trans (congrArg (fun z : G.Dart ↦ z.fst) h))
  have hrot_ne2 : R.rot d ≠ d₀.symm := fun h ↦
    h1.2 ((R.fst_rot d).symm.trans (congrArg (fun z : G.Dart ↦ z.fst) h))
  have hτ_d : τ d = R.rot d := by
    change R.rot (Equiv.swap d₀ d₀.symm d) = R.rot d
    rw [Equiv.swap_apply_of_ne_of_ne (fun h ↦ h1.1 (congrArg (fun z : G.Dart ↦ z.fst) h))
      (fun h ↦ h1.2 (congrArg (fun z : G.Dart ↦ z.fst) h))]
  have hσ_d : (σ (eDart d')).1 = R.rot d := by
    rw [hed]
    exact (permSkipTwo_apply_of_ne τ d₀ d₀.symm
      (by rw [hτ_d]; exact ⟨hrot_ne1, hrot_ne2⟩)).trans hτ_d
  have hRd' : R'.rot d' = eDart.symm (σ (eDart d')) := by simp [R', Equiv.permCongr_apply]
  change (R'.rot d').fst = π d.fst ∧ (R'.rot d').snd = π (R.rot d).snd
  rw [hRd']
  exact ⟨by change π (σ (eDart d')).1.fst = π d.fst; rw [hσ_d, R.fst_rot],
    by change π (σ (eDart d')).1.snd = π (R.rot d).snd; rw [hσ_d]⟩

/-- **Planar Edge Contraction**: contracting any edge `s(x, y)` of a finite genus-0 planar map
`(G, R)` yields a genus-0 planar map `R'` on `G.contractEdge s(x, y)` whose cyclic rotation agrees
with `R` at every vertex `z ∉ {x, y}` not adjacent to `y`. -/
theorem exists_isPlanarMap_contractEdge [Finite V] {G : SimpleGraph V}
    {R : G.RotationScheme} (hP : R.IsPlanarMap) {x y : V} (hxy : G.Adj x y) :
    ∃ R' : (G.contractEdge s(x, y)).RotationScheme,
      R'.IsPlanarMap ∧
      ∀ (d : G.Dart) (_h1 : d.fst ≠ x ∧ d.fst ≠ y) (_h2 : d.snd ≠ x ∧ d.snd ≠ y)
        (_hny : ¬ G.Adj y d.fst),
        let π := contractProj s(x, y)
        let d' : (G.contractEdge s(x, y)).Dart :=
          ⟨(π d.fst, π d.snd), contractEdge_adj_iff.mpr
            ⟨fun hp ↦ by
              rcases contractProj_eq_iff.mp hp with heq | hpair
              · exact d.adj.ne heq
              · rcases Sym2.eq_iff.mp hpair with ⟨rfl, _⟩ | ⟨rfl, _⟩
                · exact _h1.1 rfl
                · exact _h1.2 rfl,
              d.fst, d.snd, d.adj, rfl, rfl⟩⟩
        (R'.rot d').fst = π d.fst ∧ (R'.rot d').snd = π (R.rot d).snd := by
  classical
  suffices hdel : ∀ (n : ℕ) (K : SimpleGraph V) (RK : K.RotationScheme),
      RK.IsPlanarMap → K.Adj x y → (K.neighborSet x ∩ K.neighborSet y).ncard = n →
      ∃ (K₀ : SimpleGraph V) (RK₀ : K₀.RotationScheme),
        RK₀.IsPlanarMap ∧ K₀.Adj x y ∧ K₀.neighborSet x ∩ K₀.neighborSet y = ∅ ∧
        K₀.contractEdge s(x, y) = K.contractEdge s(x, y) ∧
        (∀ z : V, z ≠ y → ¬ K.Adj y z → ∀ w : V, K₀.Adj z w ↔ K.Adj z w) ∧
        (∀ (d : K.Dart) (hd0 : K₀.Adj d.fst d.snd), d.fst ≠ y → ¬ K.Adj y d.fst →
          (RK₀.rot ⟨d.toProd, hd0⟩).snd = (RK.rot d).snd) by
    obtain ⟨K₀, RK₀, hPK₀, hxy₀, hdisj₀, hceq, hadj_eq, hrot_eq⟩ := hdel _ G R hP hxy rfl
    obtain ⟨R₀', hPR₀', hrot'⟩ := exists_isPlanarMap_contractEdge_of_disjoint_nbhd hPK₀ hxy₀ hdisj₀
    let iso : K₀.contractEdge s(x, y) ≃g G.contractEdge s(x, y) := isoOfEq hceq
    refine ⟨iso.mapRotationScheme R₀', (iso.isPlanarMap_mapRotationScheme).mpr hPR₀',
      fun d h1 h2 hny ↦ ?_⟩
    have hd0 : K₀.Adj d.fst d.snd := (hadj_eq d.fst h1.2 hny d.snd).mpr d.adj
    let d₀ : K₀.Dart := ⟨d.toProd, hd0⟩
    have hsp := hrot' d₀ h1 h2
    have hrot_snd : (RK₀.rot d₀).snd = (R.rot d).snd := hrot_eq d hd0 h1.2 hny
    refine ⟨?_, ?_⟩
    · change (R₀'.rot _).fst = _; exact hsp.1
    · change (R₀'.rot _).snd = _; exact hsp.2.trans (congrArg (contractProj s(x, y)) hrot_snd)
  intro n
  induction n with
  | zero =>
    intro K RK hPK hKxy hcard0
    refine ⟨K, RK, hPK, hKxy, ?_, rfl, fun _ _ _ _ ↦ Iff.rfl, fun _ _ _ _ ↦ rfl⟩
    exact (Set.ncard_eq_zero (Set.toFinite _)).mp hcard0
  | succ m ih =>
    intro K RK hPK hKxy hcard
    have hne : (K.neighborSet x ∩ K.neighborSet y).Nonempty :=
      Set.nonempty_of_ncard_ne_zero (by omega)
    obtain ⟨w, hxw, hyw⟩ := hne
    let d_yw : K.Dart := ⟨(y, w), hyw⟩
    let K1 := K.deleteEdges {d_yw.edge}
    let RK1 := RK.deleteEdgeDart d_yw
    have hPK1 : RK1.IsPlanarMap := (hPK.deleteEdgeDart d_yw).1
    have hK1xy : K1.Adj x y := by
      rw [deleteEdges_adj]
      refine ⟨hKxy, fun hmem ↦ ?_⟩
      simp only [Set.mem_singleton_iff, d_yw, Dart.edge] at hmem
      rcases Sym2.eq_iff.mp hmem with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact hKxy.ne h1
      · exact hxw.ne h1
    have hsub_nb : K1.neighborSet x ∩ K1.neighborSet y =
        (K.neighborSet x ∩ K.neighborSet y) \ {w} := by
      ext z
      simp only [SimpleGraph.mem_neighborSet, Set.mem_inter_iff, Set.mem_sdiff,
        Set.mem_singleton_iff, K1, deleteEdges_adj, d_yw, Dart.edge]
      constructor
      · rintro ⟨⟨h1, _⟩, ⟨h2, hne2⟩⟩
        exact ⟨⟨h1, h2⟩, fun hzw ↦ hne2 (by subst hzw; rfl)⟩
      · rintro ⟨⟨h1, h2⟩, hzw⟩
        refine ⟨⟨h1, fun hp ↦ ?_⟩, ⟨h2, fun hp ↦ ?_⟩⟩
        · rcases Sym2.eq_iff.mp hp with ⟨h3, _⟩ | ⟨h3, _⟩
          · exact hKxy.ne h3
          · exact hxw.ne h3
        · rcases Sym2.eq_iff.mp hp with ⟨_, h4⟩ | ⟨h3, _⟩
          · exact hzw h4
          · exact hyw.ne h3
    have hcard1 : (K1.neighborSet x ∩ K1.neighborSet y).ncard = m := by
      have hw_mem : w ∈ K.neighborSet x ∩ K.neighborSet y := ⟨hxw, hyw⟩
      have h1 := Set.ncard_sdiff_singleton_add_one hw_mem (Set.toFinite _)
      rw [← hsub_nb] at h1
      omega
    obtain ⟨K₀, RK₀, hPK₀, hxy₀, hdisj₀, hceq1, hadj1, hrot1⟩ := ih K1 RK1 hPK1 hK1xy hcard1
    have hceq : K1.contractEdge s(x, y) = K.contractEdge s(x, y) := by
      ext q₁ q₂
      simp only [contractEdge_adj_iff]
      constructor
      · rintro ⟨hne', a, b, hab, ha, hb⟩
        exact ⟨hne', a, b, hab.1, ha, hb⟩
      · rintro ⟨hne', a, b, hab, ha, hb⟩
        by_cases hdyw : s(a, b) = d_yw.edge
        · rcases Sym2.eq_iff.mp hdyw with ⟨ha_eq, hb_eq⟩ | ⟨ha_eq, hb_eq⟩
          · change a = y at ha_eq; change b = w at hb_eq
            refine ⟨hne', x, w, deleteEdges_adj.mpr ⟨hxw, fun h ↦ ?_⟩, ?_, hb_eq ▸ hb⟩
            · simp only [Set.mem_singleton_iff, d_yw, Dart.edge] at h
              rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩
              · exact hKxy.ne h1
              · exact hxw.ne h1
            · exact (contractProj_eq_iff.mpr (Or.inr rfl)).trans (ha_eq ▸ ha)
          · change a = w at ha_eq; change b = y at hb_eq
            refine ⟨hne', w, x, deleteEdges_adj.mpr ⟨hxw.symm, fun h ↦ ?_⟩, ha_eq ▸ ha, ?_⟩
            · simp only [Set.mem_singleton_iff, d_yw, Dart.edge] at h
              rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨_, h2⟩
              · exact hyw.ne h1.symm
              · exact hKxy.ne h2
            · exact (contractProj_eq_iff.mpr (Or.inr rfl)).trans (hb_eq ▸ hb)
        · exact ⟨hne', a, b, deleteEdges_adj.mpr ⟨hab, hdyw⟩, ha, hb⟩
    have hK1_adj : ∀ z : V, z ≠ y → ¬ K.Adj y z → ∀ u : V, K1.Adj z u ↔ K.Adj z u :=
      fun z hzy hny u ↦ by
        simp only [K1, deleteEdges_adj, Set.mem_singleton_iff, d_yw, Dart.edge,
          and_iff_left_iff_imp]
        intro _ hp
        rcases Sym2.eq_iff.mp hp with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact hzy h1
        · exact hny (h1 ▸ hyw)
    refine ⟨K₀, RK₀, hPK₀, hxy₀, hdisj₀, hceq1.trans hceq, fun z hzy hny u ↦ ?_,
      fun d hd0 hzy hny ↦ ?_⟩
    · have hny1 : ¬ K1.Adj y z := fun h ↦ hny h.1
      exact (hadj1 z hzy hny1 u).trans (hK1_adj z hzy hny u)
    · have hny1 : ¬ K1.Adj y d.fst := fun h ↦ hny h.1
      have hd1 : K1.Adj d.fst d.snd := (hK1_adj d.fst hzy hny d.snd).mpr d.adj
      have h1 := hrot1 ⟨d.toProd, hd1⟩ hd0 hzy hny1
      have hfw : d.fst ≠ w := fun h ↦ hny (h ▸ hyw)
      have hrot_k1 : (RK1.rot ⟨d.toProd, hd1⟩).snd = (RK.rot d).snd := by
        change (Equiv.swap d_yw.symm (RK.rot d_yw.symm)
          (Equiv.swap d_yw (RK.rot d_yw) (RK.rot d))).snd = (RK.rot d).snd
        have hne1 : RK.rot d ≠ d_yw := fun h ↦
          hzy ((RK.fst_rot d).symm.trans (congrArg (fun z : K.Dart ↦ z.fst) h))
        have hne2 : RK.rot d ≠ RK.rot d_yw := fun h ↦
          hzy ((RK.fst_rot d).symm.trans
            ((congrArg (fun z : K.Dart ↦ z.fst) h).trans (RK.fst_rot d_yw)))
        rw [Equiv.swap_apply_of_ne_of_ne hne1 hne2]
        have hne3 : RK.rot d ≠ d_yw.symm := fun h ↦
          hfw ((RK.fst_rot d).symm.trans (congrArg (fun z : K.Dart ↦ z.fst) h))
        have hne4 : RK.rot d ≠ RK.rot d_yw.symm := fun h ↦
          hfw ((RK.fst_rot d).symm.trans
            ((congrArg (fun z : K.Dart ↦ z.fst) h).trans (RK.fst_rot d_yw.symm)))
        rw [Equiv.swap_apply_of_ne_of_ne hne3 hne4]
      exact h1.trans hrot_k1

end FinitePlanarContraction

end SimpleGraph
end
end Unit49

section Unit50
-- PlaneEuler433.CanonicalContract
namespace SimpleGraph
variable {V : Type*}


@[simp] lemma Iso.mapRotationScheme_rot_apply {G : SimpleGraph V} {W : Type*} {H : SimpleGraph W}
    (e : G ≃g H) (R : G.RotationScheme) (d : G.Dart) :
    (e.mapRotationScheme R).rot (e.dartEquiv d) = e.dartEquiv (R.rot d) := by
  change (e.dartEquiv.permCongr R.rot) (e.dartEquiv d) = e.dartEquiv (R.rot d)
  rw [Equiv.permCongr_apply, e.dartEquiv.symm_apply_apply]

/-! ### 1. Finite Planar Quotient Contraction -/

section FinitePlanarQuotient

universe u₁ u₂

/-- **Finite Planar Quotient Contraction**: if `(H₂, R₂)` is a finite genus-0 planar map and
`φ : V₂ → V₁` is a surjection onto a finite graph `H₁` with connected fibers inducing `H₁`'s
adjacency, then there is a genus-0 planar map `R₁` on `H₁` agreeing with `R₂` at every vertex
`x ∈ S` whose closed neighborhood has singleton `φ`-fibers. -/
theorem exists_isPlanarMap_contractPartition {V₁ : Type u₁} {V₂ : Type u₂}
    [Finite V₂]
    {H₂ : SimpleGraph V₂} {R₂ : H₂.RotationScheme} (hP₂ : R₂.IsPlanarMap)
    (H₁ : SimpleGraph V₁) (φ : V₂ → V₁) (hsurj : Function.Surjective φ)
    (hfib : ∀ y : V₁, (H₂.induce (φ ⁻¹' {y})).Connected)
    (hadj : ∀ y₁ y₂ : V₁,
      H₁.Adj y₁ y₂ ↔ y₁ ≠ y₂ ∧ ∃ u v : V₂, φ u = y₁ ∧ φ v = y₂ ∧ H₂.Adj u v)
    (S : Set V₂)
    (hsing : ∀ x ∈ S, (∀ u : V₂, φ u = φ x → u = x) ∧
      ∀ w : V₂, H₂.Adj x w → ∀ u : V₂, φ u = φ w → u = w) :
    ∃ R₁ : H₁.RotationScheme, R₁.IsPlanarMap ∧
      ∀ (d : H₂.Dart) (hx : d.fst ∈ S),
        let d₁ : H₁.Dart := ⟨(φ d.fst, φ d.snd), (hadj _ _).mpr
          ⟨fun h ↦ d.adj.ne ((hsing d.fst hx).1 d.snd h.symm).symm,
            d.fst, d.snd, rfl, rfl, d.adj⟩⟩
        (R₁.rot d₁).fst = φ d.fst ∧ (R₁.rot d₁).snd = φ (R₂.rot d).snd := by
  classical
  suffices hind : ∀ (n : ℕ) (W : Type u₂) [Finite W] (K : SimpleGraph W) (RK : K.RotationScheme),
      RK.IsPlanarMap → Nat.card W = n →
      ∀ (ψ : W → V₁), Function.Surjective ψ →
      (∀ y : V₁, (K.induce (ψ ⁻¹' {y})).Connected) →
      ∀ (hψ_adj : ∀ y₁ y₂ : V₁,
        H₁.Adj y₁ y₂ ↔ y₁ ≠ y₂ ∧ ∃ u v : W, ψ u = y₁ ∧ ψ v = y₂ ∧ K.Adj u v),
      ∀ (T : Set W)
      (hT : ∀ x ∈ T, (∀ u : W, ψ u = ψ x → u = x) ∧
        ∀ w : W, K.Adj x w → ∀ u : W, ψ u = ψ w → u = w),
      ∃ R₁ : H₁.RotationScheme, R₁.IsPlanarMap ∧
        ∀ (d : K.Dart) (hx : d.fst ∈ T),
          let d₁ : H₁.Dart := ⟨(ψ d.fst, ψ d.snd), (hψ_adj _ _).mpr
            ⟨fun h ↦ d.adj.ne ((hT d.fst hx).1 d.snd h.symm).symm,
              d.fst, d.snd, rfl, rfl, d.adj⟩⟩
          (R₁.rot d₁).fst = ψ d.fst ∧ (R₁.rot d₁).snd = ψ (RK.rot d).snd by
    exact hind (Nat.card V₂) V₂ H₂ R₂ hP₂ rfl φ hsurj hfib hadj S hsing
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro W _ K RK hPK hcard ψ hψ_surj hψ_fib hψ_adj T hT
    by_cases hinj : Function.Injective ψ
    · -- `ψ` is a graph isomorphism `K ≃g H₁`.
      let eEquiv : W ≃ V₁ := Equiv.ofBijective ψ ⟨hinj, hψ_surj⟩
      let iso : K ≃g H₁ :=
        { toEquiv := eEquiv
          map_rel_iff' := fun {a b} ↦ by
            change H₁.Adj (ψ a) (ψ b) ↔ K.Adj a b
            rw [hψ_adj]
            constructor
            · rintro ⟨_, u, v, hu, hv, huv⟩
              rw [← hinj hu, ← hinj hv]; exact huv
            · intro hab
              exact ⟨fun h ↦ hab.ne (hinj h), a, b, rfl, rfl, hab⟩ }
      refine ⟨iso.mapRotationScheme RK, (iso.isPlanarMap_mapRotationScheme).mpr hPK,
        fun d hx ↦ ?_⟩
      refine ⟨?_, ?_⟩
      · change (iso.mapRotationScheme RK |>.rot (iso.dartEquiv d)).fst = ψ d.fst
        rw [Iso.mapRotationScheme_rot_apply]
        change ψ (RK.rot d).fst = ψ d.fst
        rw [RK.fst_rot]
      · change (iso.mapRotationScheme RK |>.rot (iso.dartEquiv d)).snd = ψ (RK.rot d).snd
        rw [Iso.mapRotationScheme_rot_apply]; rfl
    · -- Find an edge `K.Adj a b` inside a non-singleton fiber `ψ ⁻¹' {y₀}`.
      have hex_edge : ∃ a b : W, K.Adj a b ∧ ψ a = ψ b := by
        have hnot : ∃ u v : W, u ≠ v ∧ ψ u = ψ v := by
          by_contra h; push Not at h
          exact hinj fun u v huv ↦ by by_contra hne; exact h u v hne huv
        obtain ⟨u, v, huv, hψuv⟩ := hnot
        let y₀ := ψ u
        obtain ⟨p⟩ := hψ_fib y₀ ⟨u, rfl⟩ ⟨v, hψuv.symm⟩
        cases p with
        | nil => exact (huv rfl).elim
        | @cons _ b _ hab _ => exact ⟨u, b.1, hab, b.2.symm⟩
      obtain ⟨a, b, hab, hψab⟩ := hex_edge
      obtain ⟨R', hPR', hrot'⟩ := exists_isPlanarMap_contractEdge hPK hab
      let e := s(a, b)
      let π := contractProj e
      let K' := K.contractEdge e
      -- Factor `ψ` through `π`.
      let ψ' : Quotient (edgeSetoid e) → V₁ := Quotient.lift ψ fun u v hrel ↦ by
        rcases hrel with rfl | hpair
        · rfl
        · rcases Sym2.eq_iff.mp hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact hψab
          · exact hψab.symm
      have hψ'_comp : ∀ u : W, ψ' (π u) = ψ u := fun _ ↦ rfl
      have hψ'_surj : Function.Surjective ψ' := fun y ↦ by
        obtain ⟨u, rfl⟩ := hψ_surj y; exact ⟨π u, rfl⟩
      have hψ'_fib : ∀ y : V₁, (K'.induce (ψ' ⁻¹' {y})).Connected := by
        intro y
        obtain ⟨⟨u₀, hu₀⟩⟩ := (hψ_fib y).nonempty
        refine { preconnected := fun p q ↦ ?_, nonempty := ⟨⟨π u₀, hu₀⟩⟩ }
        obtain ⟨u, hu⟩ := Quotient.exists_rep p.1
        obtain ⟨v, hv⟩ := Quotient.exists_rep q.1
        have huy : ψ u = y := by change ψ' ⟦u⟧ = y; rw [hu]; exact p.2
        have hvy : ψ v = y := by change ψ' ⟦v⟧ = y; rw [hv]; exact q.2
        obtain ⟨w⟩ := hψ_fib y ⟨u, huy⟩ ⟨v, hvy⟩
        have lift_fib : ∀ {x z : (ψ ⁻¹' {y} : Set W)} (r : (K.induce (ψ ⁻¹' {y})).Walk x z),
            (K'.induce (ψ' ⁻¹' {y})).Reachable ⟨π x.1, x.2⟩ ⟨π z.1, z.2⟩ := by
          intro x z r
          induction r with
          | nil => exact Reachable.rfl
          | @cons c d f hcd s ih =>
            by_cases hπcd : π c.1 = π d.1
            · have hsub : (⟨π c.1, c.2⟩ : (ψ' ⁻¹' {y} : Set _)) = ⟨π d.1, d.2⟩ :=
                Subtype.ext hπcd
              rwa [hsub]
            · have hadj' : (K'.induce (ψ' ⁻¹' {y})).Adj ⟨π c.1, c.2⟩ ⟨π d.1, d.2⟩ :=
                contractEdge_adj_iff.mpr ⟨hπcd, c.1, d.1, hcd, rfl, rfl⟩
              exact hadj'.reachable.trans ih
        have hr := lift_fib w
        have hp_eq : (⟨π u, huy⟩ : (ψ' ⁻¹' {y} : Set _)) = p := Subtype.ext hu
        have hq_eq : (⟨π v, hvy⟩ : (ψ' ⁻¹' {y} : Set _)) = q := Subtype.ext hv
        rwa [hp_eq, hq_eq] at hr
      have hψ'_adj : ∀ y₁ y₂ : V₁,
          H₁.Adj y₁ y₂ ↔ y₁ ≠ y₂ ∧ ∃ p q : Quotient (edgeSetoid e),
            ψ' p = y₁ ∧ ψ' q = y₂ ∧ K'.Adj p q := by
        intro y₁ y₂
        rw [hψ_adj]
        constructor
        · rintro ⟨hne, u, v, hu, hv, huv⟩
          refine ⟨hne, π u, π v, hu, hv, contractEdge_adj_iff.mpr
            ⟨fun h ↦ hne (hu.symm.trans ((congrArg ψ' h).trans hv)), u, v, huv, rfl, rfl⟩⟩
        · rintro ⟨hne, p, q, hp, hq, hpq⟩
          obtain ⟨_, u, v, huv, hu, hv⟩ := contractEdge_adj_iff.mp hpq
          exact ⟨hne, u, v, (hψ'_comp u).symm.trans ((congrArg ψ' hu).trans hp),
            (hψ'_comp v).symm.trans ((congrArg ψ' hv).trans hq), huv⟩
      -- `T' := π '' T` preserves singleton fibers of closed neighborhoods.
      let T' : Set (Quotient (edgeSetoid e)) := π '' T
      have hnot_ab : ∀ x ∈ T, (x ≠ a ∧ x ≠ b) ∧ ∀ w : W, K.Adj x w → w ≠ a ∧ w ≠ b := by
        intro x hx
        refine ⟨⟨fun hxa ↦ hab.ne (hxa ▸ (hT x hx).1 b (hxa ▸ hψab.symm)).symm,
          fun hxb ↦ hab.ne (hxb ▸ (hT x hx).1 a (hxb ▸ hψab))⟩, fun w hxw ↦ ?_⟩
        exact ⟨fun hwa ↦ hab.ne (hwa ▸ (hT x hx).2 w hxw b (hwa ▸ hψab.symm)).symm,
          fun hwb ↦ hab.ne (hwb ▸ (hT x hx).2 w hxw a (hwb ▸ hψab))⟩
      have hT' : ∀ p ∈ T', (∀ q, ψ' q = ψ' p → q = p) ∧
          ∀ q, K'.Adj p q → ∀ r, ψ' r = ψ' q → r = q := by
        rintro _ ⟨x, hx, rfl⟩
        refine ⟨fun q hq ↦ ?_, fun q hxq r hr ↦ ?_⟩
        · obtain ⟨u, rfl⟩ := Quotient.exists_rep q
          exact congrArg π ((hT x hx).1 u hq)
        · obtain ⟨_, u, v, huv, hu, hv⟩ := contractEdge_adj_iff.mp hxq
          have hux : u = x := by
            rcases contractProj_eq_iff.mp hu with h | hpair
            · exact h
            · rcases Sym2.eq_iff.mp hpair with ⟨_, hxb⟩ | ⟨_, hxa⟩
              · exact ((hnot_ab x hx).1.2 hxb).elim
              · exact ((hnot_ab x hx).1.1 hxa).elim
          subst hux
          obtain ⟨w, rfl⟩ := Quotient.exists_rep r
          have hvw : w = v := (hT u hx).2 v huv w (by
            change ψ' ⟦w⟧ = ψ' (π v); rw [hr, ← hv])
          change π w = q; rw [hvw]; exact hv
      have hcard_lt : Nat.card (Quotient (edgeSetoid e)) < n := by
        have hsurj_π : Function.Surjective π := Quotient.exists_rep
        have h_ne : a ≠ b := hab.ne
        have hπab : π a = π b := contractProj_eq_iff.mpr (Or.inr rfl)
        let _ : Fintype W := Fintype.ofFinite W
        let _ : Fintype (Quotient (edgeSetoid e)) := Fintype.ofFinite _
        rw [← hcard, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
        have hle : Fintype.card (Quotient (edgeSetoid e)) ≤ Fintype.card {x : W // x ≠ b} := by
          have hsurj' : Function.Surjective (fun x : {x : W // x ≠ b} ↦ π x.1) := by
            intro q
            obtain ⟨u, rfl⟩ := hsurj_π q
            by_cases hub : u = b
            · exact ⟨⟨a, h_ne⟩, hub ▸ hπab⟩
            · exact ⟨⟨u, hub⟩, rfl⟩
          exact Fintype.card_le_of_surjective _ hsurj'
        have hlt : Fintype.card {x : W // x ≠ b} < Fintype.card W := by
          have hcard1 : Fintype.card {x : W // x = b} = 1 := Fintype.card_unique
          rw [Fintype.card_subtype_compl, hcard1]
          exact Nat.sub_lt (Fintype.card_pos_iff.mpr ⟨b⟩) (by omega)
        exact lt_of_le_of_lt hle hlt
      obtain ⟨R₁, hPR₁, hrot₁⟩ :=
        ih (Nat.card (Quotient (edgeSetoid e))) hcard_lt (Quotient (edgeSetoid e)) K' R' hPR' rfl
          ψ' hψ'_surj hψ'_fib hψ'_adj T' hT'
      refine ⟨R₁, hPR₁, fun d hx ↦ ?_⟩
      have h1 := (hnot_ab d.fst hx).1
      have h2 := (hnot_ab d.fst hx).2 d.snd d.adj
      have hnb : ¬ K.Adj b d.fst := fun hbd ↦ (hnot_ab d.fst hx).2 b hbd.symm |>.2 rfl
      have hstep1 := hrot' d h1 h2 hnb
      let d' : K'.Dart := ⟨(π d.fst, π d.snd), contractEdge_adj_iff.mpr
        ⟨fun hp ↦ by
          rcases contractProj_eq_iff.mp hp with heq | hpair
          · exact d.adj.ne heq
          · rcases Sym2.eq_iff.mp hpair with ⟨rfl, _⟩ | ⟨rfl, _⟩
            · exact h1.1 rfl
            · exact h1.2 rfl,
          d.fst, d.snd, d.adj, rfl, rfl⟩⟩
      have hstep2 := hrot₁ d' ⟨d.fst, hx, rfl⟩
      refine ⟨hstep2.1, ?_⟩
      exact hstep2.2.trans (congrArg ψ' hstep1.2)


end FinitePlanarQuotient
end SimpleGraph
end Unit50

section Unit51
-- PlaneEuler433.PlanarInduce
namespace SimpleGraph
variable {V W : Type*}


/-- Restricting a finite genus-0 planar map to a vertex subset `U` when all vertices outside `U`
are isolated preserves `RotationScheme.IsPlanarMap`. -/
lemma exists_isPlanarMap_induce_of_isolated_compl [Finite V] {G : SimpleGraph V}
    {R : G.RotationScheme} (hP : R.IsPlanarMap) {U : Set V}
    (hiso : ∀ v ∉ U, ∀ w : V, ¬ G.Adj v w) :
    ∃ RU : (G.induce U).RotationScheme, RU.IsPlanarMap := by
  classical
  let eD : (G.induce U).Dart ≃ G.Dart :=
    { toFun := fun d ↦ ⟨(d.fst.1, d.snd.1), d.adj⟩
      invFun := fun d ↦
        have h1 : d.fst ∈ U := by by_contra h; exact hiso d.fst h d.snd d.adj
        have h2 : d.snd ∈ U := by by_contra h; exact hiso d.snd h d.fst d.adj.symm
        ⟨(⟨d.fst, h1⟩, ⟨d.snd, h2⟩), d.adj⟩
      left_inv := fun d ↦ Dart.ext _ _ rfl
      right_inv := fun d ↦ Dart.ext _ _ rfl }
  let RU : (G.induce U).RotationScheme :=
    { rot := eD.symm.permCongr R.rot
      fst_rot := fun d ↦ Subtype.ext (R.fst_rot (eD d))
      sameCycle_of_fst_eq := fun {d₁ d₂} hfst ↦ by
        obtain ⟨k, hk⟩ := R.sameCycle_of_fst_eq (d₁ := eD d₁) (d₂ := eD d₂)
          (congrArg Subtype.val hfst)
        refine ⟨k, ?_⟩
        let φ : Equiv.Perm G.Dart →* Equiv.Perm (G.induce U).Dart :=
          ⟨⟨eD.symm.permCongr, Equiv.ext fun d ↦ by simp [Equiv.permCongr_apply]⟩,
            fun σ τ ↦ Equiv.ext fun d ↦ by simp [Equiv.permCongr_apply]⟩
        have hz : (eD.symm.permCongr R.rot) ^ k = eD.symm.permCongr (R.rot ^ k) :=
          (map_zpow φ R.rot k).symm
        rw [hz, Equiv.permCongr_apply]
        simp only [Equiv.symm_symm]
        rw [hk, eD.symm_apply_apply] }
  have hfp_eq : RU.facePerm = eD.symm.permCongr R.facePerm :=
    Equiv.ext fun d ↦ Dart.ext _ _ rfl
  have horb : permOrbitCount RU.facePerm = permOrbitCount R.facePerm := by
    rw [hfp_eq, permOrbitCount_congr]
  -- Biject `edgeSet`, `isoCount`, `compCount`, and vertices!
  have hmemU : ∀ (e : G.edgeSet) (x : V), x ∈ e.1 → x ∈ U := by
    rintro ⟨e, he⟩ x hx
    induction e using Sym2.ind with
    | _ a b =>
      rcases Sym2.mem_iff.mp hx with rfl | rfl
      · by_contra h; exact hiso x h b he
      · by_contra h; exact hiso x h a he.symm
  have hE : Nat.card (G.induce U).edgeSet = Nat.card G.edgeSet := by
    refine Nat.card_congr
      { toFun := fun e ↦ ⟨Sym2.map Subtype.val e.1, by
          rcases e with ⟨e, he⟩
          induction e using Sym2.ind with | _ a b => exact he⟩
        invFun := fun e ↦ ⟨e.1.pmap (fun x hx ↦ ⟨x, hx⟩) (hmemU e), by
          rcases e with ⟨e, he⟩
          induction e using Sym2.ind with | _ a b => exact he⟩
        left_inv := fun ⟨e, he⟩ ↦ Subtype.ext (by
          induction e using Sym2.ind with | _ a b => rfl)
        right_inv := fun ⟨e, he⟩ ↦ Subtype.ext (by
          induction e using Sym2.ind with | _ a b => rfl) }
  have hV : Nat.card V = Nat.card U + Nat.card (Uᶜ : Set V) :=
    (Nat.card_congr (Equiv.Set.sumCompl U)).symm.trans Nat.card_sum
  have hiso_eq : isoCount G = isoCount (G.induce U) + Nat.card (Uᶜ : Set V) := by
    have heqv : {v : V // ∀ w, ¬ G.Adj v w} ≃
        {u : U // ∀ w : U, ¬ (G.induce U).Adj u w} ⊕ (Uᶜ : Set V) :=
      { toFun := fun v ↦
          if hv : v.1 ∈ U then Sum.inl ⟨⟨v.1, hv⟩, fun w ↦ v.2 w.1⟩
          else Sum.inr ⟨v.1, hv⟩
        invFun := fun s ↦ match s with
          | .inl u => ⟨u.1.1, fun w hadj ↦
              have hw : w ∈ U := by by_contra h; exact hiso w h u.1.1 hadj.symm
              u.2 ⟨w, hw⟩ hadj⟩
          | .inr v => ⟨v.1, hiso v.1 v.2⟩
        left_inv := fun v ↦ by
          by_cases hv : v.1 ∈ U <;> simp [hv]
        right_inv := fun s ↦ by
          cases s with
          | inl u => simp [u.1.2]
          | inr v =>
            have hv : v.1 ∉ U := v.2
            simp [hv] }
    exact (Nat.card_congr heqv).trans Nat.card_sum
  have hcomp_eq : compCount G = compCount (G.induce U) + Nat.card (Uᶜ : Set V) := by
    let toF : V → (G.induce U).ConnectedComponent ⊕ (Uᶜ : Set V) := fun v ↦
      if hv : v ∈ U then Sum.inl ((G.induce U).connectedComponentMk ⟨v, hv⟩)
      else Sum.inr ⟨v, hv⟩
    have htoF_adj : ∀ {v w : V}, G.Adj v w → toF v = toF w := fun {v w} hvw ↦ by
      have hv : v ∈ U := by by_contra h; exact hiso v h w hvw
      have hw : w ∈ U := by by_contra h; exact hiso w h v hvw.symm
      dsimp only [toF]
      simp only [hv, hw, ↓reduceDIte]
      exact congrArg Sum.inl (ConnectedComponent.sound
        (show (G.induce U).Adj ⟨v, hv⟩ ⟨w, hw⟩ from hvw).reachable)
    have htoF_walk : ∀ {v w : V} (p : G.Walk v w), toF v = toF w := by
      intro v w p
      induction p with
      | nil => rfl
      | cons h _ ih => exact (htoF_adj h).trans ih
    have heqv : G.ConnectedComponent ≃ (G.induce U).ConnectedComponent ⊕ (Uᶜ : Set V) :=
      { toFun := ConnectedComponent.lift toF (fun _ _ p _ ↦ htoF_walk p)
        invFun := fun s ↦ match s with
          | .inl C => ConnectedComponent.lift (fun u : U ↦ G.connectedComponentMk u.1)
              (fun _ _ p _ ↦ ConnectedComponent.sound
                (p.map (Embedding.induce U).toHom).reachable) C
          | .inr v => G.connectedComponentMk v.1
        left_inv := fun C ↦ by
          induction C using ConnectedComponent.ind with
          | h v =>
            dsimp only
            rw [ConnectedComponent.lift_mk]
            dsimp only [toF]
            by_cases hv : v ∈ U
            · simp only [hv, ↓reduceDIte, ConnectedComponent.lift_mk]
            · simp only [hv, ↓reduceDIte]
        right_inv := fun s ↦ by
          cases s with
          | inl C =>
            induction C using ConnectedComponent.ind with
            | h u =>
              dsimp only
              rw [ConnectedComponent.lift_mk, ConnectedComponent.lift_mk]
              dsimp only [toF]
              simp only [u.2, ↓reduceDIte]
          | inr v =>
            dsimp only
            rw [ConnectedComponent.lift_mk]
            dsimp only [toF]
            have hv : v.1 ∉ U := v.2
            simp only [hv, ↓reduceDIte] }
    exact (Nat.card_congr heqv).trans Nat.card_sum
  refine ⟨RU, ?_⟩
  rw [isPlanarMap_iff] at hP ⊢
  change (Nat.card V : ℤ) - (Nat.card G.edgeSet : ℤ) +
      ((permOrbitCount R.facePerm : ℤ) + (isoCount G : ℤ)) = 2 * (compCount G : ℤ) at hP
  change (Nat.card U : ℤ) - (Nat.card (G.induce U).edgeSet : ℤ) +
      ((permOrbitCount RU.facePerm : ℤ) + (isoCount (G.induce U) : ℤ)) =
      2 * (compCount (G.induce U) : ℤ)
  rw [horb, hE] at ⊢
  omega

end SimpleGraph
end Unit51

section Unit52
-- PlaneEuler433.FaceBound
namespace SimpleGraph.RotationScheme
open Finset
open scoped Classical
noncomputable section
variable {V : Type*} {G : SimpleGraph V} (R : G.RotationScheme)
abbrev Face := Quotient (Equiv.Perm.SameCycle.setoid R.facePerm)
def q (d : G.Dart) : R.Face := Quotient.mk _ d
lemma q_step (d : G.Dart) : R.q (R.facePerm d) = R.q d :=
  Quotient.sound (Equiv.Perm.sameCycle_apply_left.mpr (Equiv.Perm.SameCycle.refl _ _))

lemma fixed_unique (d e : G.Dart) (h : R.rot d = d) (he : d.fst = e.fst) :
    d = e := (R.sameCycle_of_fst_eq he).eq_of_left h

lemma short_inj (d e : G.Dart) (h : R.facePerm (R.facePerm d) = d)
    (hc : G.Reachable d.fst e.fst) : R.q d = R.q e := by
  have hs : R.facePerm d = d.symm := by
    apply Dart.toProd_injective
    apply Prod.ext
    · exact R.fst_facePerm d
    · exact (R.fst_facePerm (R.facePerm d)).symm.trans (congrArg (fun d : G.Dart => d.fst) h)
  rw [hs] at h
  have h1 : R.rot d = d := by simpa using h
  have h2 : R.rot d.symm = d.symm := hs
  have walk : ∀ {x y}, G.Walk x y → (x = d.fst ∨ x = d.snd) → y = d.fst ∨ y = d.snd := by
    intro x y p
    induction p with
    | nil => exact id
    | @cons a b c hab _ ih =>
      intro ha
      apply ih
      let t : G.Dart := ⟨(a,b),hab⟩
      rcases ha with h' | h'
      · exact Or.inr (congrArg (fun d : G.Dart => d.snd) (R.fixed_unique d t h1 h'.symm)).symm
      · exact Or.inl (congrArg (fun d : G.Dart => d.snd) (R.fixed_unique d.symm t h2 h'.symm)).symm
  obtain ⟨p⟩ := hc
  rcases walk p (Or.inl rfl) with hx | hx
  · exact congrArg R.q (R.fixed_unique d e h1 hx.symm)
  · exact (R.q_step d).symm.trans (congrArg R.q (hs.trans (R.fixed_unique d.symm e h2 hx.symm)))

variable [Fintype V]
def fiber (t : R.Face) : Finset G.Dart := univ.filter fun d => R.q d = t

lemma short_fixed (t : R.Face) (h : (R.fiber t).card < 3) :
    R.facePerm (R.facePerm t.out) = t.out := by
  classical
  let d := t.out
  let f := R.facePerm
  have hn (e : G.Dart) : f e ≠ e := fun he =>
    e.fst_ne_snd ((congrArg (fun d : G.Dart => d.fst) he).symm.trans (R.fst_facePerm e))
  by_contra hf
  have hsub : ({d, f d, f (f d)} : Finset G.Dart) ⊆ R.fiber t := by
    have hd : R.q d = t := Quotient.out_eq t
    intro z hz
    simp only [mem_insert, mem_singleton] at hz
    rcases hz with rfl | rfl | rfl <;> simp only [fiber, mem_filter, mem_univ, true_and, f, q_step, hd]
  have he : ({d, f d, f (f d)} : Finset G.Dart).card = 3 := by
    simp [(hn d).symm, (hn (f d)).symm, show d ≠ f (f d) from Ne.symm hf]
  exact (not_le.mpr h) (he ▸ card_le_card hsub)

lemma short_le : Nat.card {t : R.Face // (R.fiber t).card < 3} ≤ compCount G := by
  apply Nat.card_le_card_of_injective (fun t => G.connectedComponentMk t.val.out.fst)
  intro t u h
  apply Subtype.ext
  have he := R.short_inj t.val.out u.val.out (R.short_fixed _ t.property) (ConnectedComponent.exact h)
  exact (Quotient.out_eq t.val).symm.trans (he.trans (Quotient.out_eq u.val))

lemma iso_le (H : SimpleGraph V) : isoCount H ≤ compCount H := by
  apply Nat.card_le_card_of_injective (fun t => H.connectedComponentMk t.val)
  intro t u h
  obtain ⟨p⟩ := ConnectedComponent.exact h
  apply Subtype.ext
  have hh : ∀ {x y}, H.Walk x y → (∀ z, ¬H.Adj x z) → x = y := by
    intro x y p hx
    cases p with
    | nil => rfl
    | cons h _ => exact (hx _ h).elim
  exact hh p t.property

theorem edge_bound (hp : R.IsPlanarMap) : G.edgeSet.ncard ≤ 3 * Fintype.card V := by
  classical
  let : Fintype R.Face := Fintype.ofFinite _
  let B := fun t : R.Face => (R.fiber t).card < 3
  have hf : Fintype.card G.Dart = ∑ t, (R.fiber t).card := by
    rw [← card_univ]
    exact card_eq_sum_card_fiberwise (f := R.q) (fun _ _ => mem_univ _)
  have hc : 3 * Fintype.card R.Face ≤ Fintype.card G.Dart + 3 * Fintype.card {t // B t} := by
    have h : (∑ _t : R.Face, 3 : ℕ) ≤ ∑ t, ((R.fiber t).card + if B t then 3 else 0) := by
      apply sum_le_sum
      intro t _
      dsimp only [B]
      split <;> omega
    rw [sum_add_distrib, ← hf, ← sum_filter] at h
    rw [Fintype.card_subtype]
    simpa [sum_const, mul_comm] using h
  have hs := R.short_le
  change Nat.card {t // B t} ≤ _ at hs
  rw [Nat.card_eq_fintype_card] at hs
  have hi := iso_le G
  have he : Nat.card G.edgeSet = G.edgeSet.ncard := by rw [Nat.card_coe_set_eq]
  have hd : Fintype.card G.Dart = 2 * G.edgeSet.ncard := by
    rw [G.dart_card_eq_twice_card_edges, ← G.coe_edgeFinset, Set.ncard_coe_finset]
  unfold IsPlanarMap eulerChar faceCount at hp
  have ho : permOrbitCount R.facePerm = Fintype.card R.Face := Nat.card_eq_fintype_card
  rw [ho, Nat.card_eq_fintype_card (α := V), he] at hp
  omega


end
end SimpleGraph.RotationScheme
end Unit52

section Unit53
-- PlaneEuler433.MinorBranch
namespace SimpleGraph
variable {V W : Type*}

theorem RotationScheme.IsPlanarMap.exists_of_branchSets [Finite V] [Finite W] {G : SimpleGraph V}
    {H : SimpleGraph W} {R : G.RotationScheme} (hP : R.IsPlanarMap)
    (B : W → Set V)
    (hBne : ∀ w, (B w).Nonempty)
    (hBconn : ∀ w, (G.induce (B w)).Connected)
    (hBdisj : ∀ {w₁ w₂}, w₁ ≠ w₂ → Disjoint (B w₁) (B w₂))
    (hBadj : ∀ {w₁ w₂}, H.Adj w₁ w₂ →
      ∃ u ∈ B w₁, ∃ v ∈ B w₂, G.Adj u v) :
    ∃ RH : H.RotationScheme, RH.IsPlanarMap := by
  classical
  let U : Set V := ⋃ w : W, B w
  let G' : SimpleGraph V :=
    { Adj := fun u v ↦ u ∈ U ∧ v ∈ U ∧ G.Adj u v
      symm := ⟨fun _ _ ⟨h1, h2, h3⟩ ↦ ⟨h2, h1, h3.symm⟩⟩
      loopless := ⟨fun _ ⟨_, _, h⟩ ↦ h.ne rfl⟩ }
  have hle : G' ≤ G := fun _ _ h ↦ h.2.2
  obtain ⟨R', hPR'⟩ := hP.exists_of_le hle
  obtain ⟨RU, hPRU⟩ := exists_isPlanarMap_induce_of_isolated_compl hPR' (U := U)
    (fun v hv _ hadj ↦ hv hadj.1)
  have huniq : ∀ u : U, ∃! w : W, u.1 ∈ B w := fun u ↦ by
    obtain ⟨w, hw⟩ := Set.mem_iUnion.mp u.2
    exact ⟨w, hw, fun w' hw' ↦ by
      by_contra hne; exact Set.disjoint_left.mp (hBdisj hne) hw' hw⟩
  let φ : U → W := fun u ↦ (huniq u).choose
  have hφ_mem : ∀ u : U, u.1 ∈ B (φ u) := fun u ↦ (huniq u).choose_spec.1
  have hφ_eq : ∀ (u : U) (w : W), u.1 ∈ B w → φ u = w := fun u w hw ↦
    ((huniq u).choose_spec.2 w hw).symm
  have hφ_surj : Function.Surjective φ := fun w ↦ by
    obtain ⟨v, hv⟩ := hBne w
    exact ⟨⟨v, Set.mem_iUnion.mpr ⟨w, hv⟩⟩, hφ_eq _ w hv⟩
  have hφ_fib : ∀ w : W, ((G'.induce U).induce (φ ⁻¹' {w})).Connected := by
    intro w
    obtain ⟨v₀, hv₀⟩ := hBne w
    have hpre : ∀ u : U, φ u = w ↔ u.1 ∈ B w := fun u ↦
      ⟨fun h ↦ h ▸ hφ_mem u, hφ_eq u w⟩
    let iso : (G'.induce U).induce (φ ⁻¹' {w}) ≃g G.induce (B w) :=
      { toFun := fun x ↦ ⟨x.1.1, (hpre x.1).mp x.2⟩
        invFun := fun y ↦ ⟨⟨y.1, Set.mem_iUnion.mpr ⟨w, y.2⟩⟩, (hpre _).mpr y.2⟩
        left_inv := fun x ↦ Subtype.ext (Subtype.ext rfl)
        right_inv := fun y ↦ Subtype.ext rfl
        map_rel_iff' := fun {a b} ↦
          ⟨fun h ↦ ⟨a.1.2, b.1.2, h⟩, fun h ↦ h.2.2⟩ }
    exact { preconnected := fun x y ↦ by
              have hr := (hBconn w (iso x) (iso y)).map iso.symm.toHom
              change ((G'.induce U).induce (φ ⁻¹' {w})).Reachable (iso.symm (iso x))
                (iso.symm (iso y)) at hr
              rwa [iso.symm_apply_apply, iso.symm_apply_apply] at hr
            nonempty := ⟨iso.symm ⟨v₀, hv₀⟩⟩ }
  let H' : SimpleGraph W :=
    { Adj := fun w₁ w₂ ↦ w₁ ≠ w₂ ∧ ∃ u v : U, φ u = w₁ ∧ φ v = w₂ ∧ (G'.induce U).Adj u v
      symm := ⟨fun _ _ ⟨hne, u, v, hu, hv, hadj⟩ ↦ ⟨hne.symm, v, u, hv, hu, hadj.symm⟩⟩
      loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩ }
  obtain ⟨RH', hPRH', _⟩ := exists_isPlanarMap_contractPartition hPRU H' φ hφ_surj hφ_fib
    (fun _ _ ↦ Iff.rfl) ∅ (by simp)
  have hH_le : H ≤ H' := fun w₁ w₂ hadj ↦ by
    obtain ⟨u, hu, v, hv, huv⟩ := hBadj hadj
    exact ⟨hadj.ne, ⟨u, Set.mem_iUnion.mpr ⟨w₁, hu⟩⟩, ⟨v, Set.mem_iUnion.mpr ⟨w₂, hv⟩⟩,
      hφ_eq _ w₁ hu, hφ_eq _ w₂ hv,
      ⟨Set.mem_iUnion.mpr ⟨w₁, hu⟩, Set.mem_iUnion.mpr ⟨w₂, hv⟩, huv⟩⟩
  exact hPRH'.exists_of_le hH_le

/-- Branch-set graph minors of planar maps obey a uniform edge bound. -/
theorem RotationScheme.IsPlanarMap.branchSet_edge_bound [Finite V] [Finite W]
    {G : SimpleGraph V} {H : SimpleGraph W} {R : G.RotationScheme}
    (hP : R.IsPlanarMap) (B : W → Set V)
    (hBne : ∀ w, (B w).Nonempty)
    (hBconn : ∀ w, (G.induce (B w)).Connected)
    (hBdisj : ∀ {w₁ w₂}, w₁ ≠ w₂ → Disjoint (B w₁) (B w₂))
    (hBadj : ∀ {w₁ w₂}, H.Adj w₁ w₂ →
      ∃ u ∈ B w₁, ∃ v ∈ B w₂, G.Adj u v) :
    H.edgeSet.ncard ≤ 3 * Nat.card W := by
  classical
  obtain ⟨RH, hRH⟩ := hP.exists_of_branchSets B hBne hBconn hBdisj hBadj
  letI : Fintype W := Fintype.ofFinite W
  simpa only [Nat.card_eq_fintype_card] using RH.edge_bound hRH

end SimpleGraph
end Unit53

section Unit54
-- PlaneEuler433.StraightLineRotation
/- Adapted for Lean 4.33.1 from formal-papers/PaperLib/Combinatorics/PlanarIncidence/StraightLineRotation.lean lines 1–572 (Apache-2.0). Trimmed unrelated results, redirected imports and switched to non-module layout. -/





/-!
# Straight-Line Planar Drawings and Geometric Counterclockwise Rotation Schemes

This module defines straight-line planar drawings of simple graphs in the complex plane `ℂ`,
constructs the canonical counterclockwise angular `RotationScheme` induced by a straight-line
planar drawing of a finite graph, and establishes its cyclic angular characterization,
edge-deletion compatibility, and degree-4 crossing alternation under standard Lean axioms.

## Main definitions

* `SimpleGraph.IsStraightLinePlanarDrawing`: a drawing `pos : V → ℂ` of `G` with injective
  vertex positions, no vertex in the open segment of any edge, and disjoint open segments for
  distinct edges.
* `SimpleGraph.geomCCWRotationScheme`: the counterclockwise angular rotation system on a finite
  simple graph with a straight-line planar drawing.

## Main results

* `SimpleGraph.geomCCWRotationScheme_rot_characterization`: no neighbor ray lies strictly
  counterclockwise between a dart and its image under `rot`.
* `SimpleGraph.geomCCWRotationScheme_deleteEdgeDart`: compatibility of the geometric rotation
  scheme with edge deletion.
* `SimpleGraph.geomCCWRotationScheme_crossing_four`: cyclic alternation at a degree-4 vertex
  formed by two transversely crossing straight-line segments.
-/

universe u

namespace SimpleGraph

section

/-- A straight-line planar drawing of a simple graph `G` in `ℂ`: vertices map injectively to
points, no vertex lies on the open segment of any edge, and distinct edges have disjoint open
segments. -/
def IsStraightLinePlanarDrawing {V : Type u} (G : SimpleGraph V) (pos : V → ℂ) : Prop :=
  Function.Injective pos ∧
    (∀ ⦃u v : V⦄, G.Adj u v → ∀ w : V, pos w ∉ openSegment ℝ (pos u) (pos v)) ∧
    (∀ ⦃u v u' v' : V⦄, G.Adj u v → G.Adj u' v' → s(u, v) ≠ s(u', v') →
      Disjoint (openSegment ℝ (pos u) (pos v)) (openSegment ℝ (pos u') (pos v')))

/-- Definitional unfolding of `IsStraightLinePlanarDrawing`. -/
theorem isStraightLinePlanarDrawing_def {V : Type u} (G : SimpleGraph V) (pos : V → ℂ) :
    G.IsStraightLinePlanarDrawing pos =
      (Function.Injective pos ∧
        (∀ ⦃u v : V⦄, G.Adj u v → ∀ w : V, pos w ∉ openSegment ℝ (pos u) (pos v)) ∧
        (∀ ⦃u v u' v' : V⦄, G.Adj u v → G.Adj u' v' → s(u, v) ≠ s(u', v') →
          Disjoint (openSegment ℝ (pos u) (pos v)) (openSegment ℝ (pos u') (pos v')))) := by
  rfl

/-- Characterization of `IsStraightLinePlanarDrawing`. -/
@[simp]
theorem isStraightLinePlanarDrawing_iff {V : Type u} (G : SimpleGraph V) (pos : V → ℂ) :
    G.IsStraightLinePlanarDrawing pos ↔
      Function.Injective pos ∧
        (∀ ⦃u v : V⦄, G.Adj u v → ∀ w : V, pos w ∉ openSegment ℝ (pos u) (pos v)) ∧
        (∀ ⦃u v u' v' : V⦄, G.Adj u v → G.Adj u' v' → s(u, v) ≠ s(u', v') →
          Disjoint (openSegment ℝ (pos u) (pos v)) (openSegment ℝ (pos u') (pos v'))) := by
  rfl

/-- Passing to a subgraph preserves straight-line planarity. -/
theorem IsStraightLinePlanarDrawing.mono {V : Type u} {H G : SimpleGraph V} {pos : V → ℂ}
    (hle : H ≤ G) (hP : G.IsStraightLinePlanarDrawing pos) :
    H.IsStraightLinePlanarDrawing pos :=
  ⟨hP.1, fun _ _ huv ↦ hP.2.1 (hle huv), fun _ _ _ _ huv huv' hne ↦
    hP.2.2 (hle huv) (hle huv') hne⟩

/-! ### Angular injectivity and cyclic successor on finite sets -/

private lemma finite_dart_u54 {V : Type u} [Finite V] (G : SimpleGraph V) : Finite G.Dart :=
  Finite.of_injective (fun d : G.Dart ↦ d.toProd)
    (fun d₁ d₂ h ↦ by cases d₁; cases d₂; cases h; rfl)

private lemma set_finite_exists_min_image {α : Type*} {S : Set α} (hfin : S.Finite)
    (φ : α → ℝ) (hne : S.Nonempty) : ∃ y ∈ S, ∀ z ∈ S, φ y ≤ φ z := by
  classical
  have hne' : hfin.toFinset.Nonempty := by
    obtain ⟨x, hx⟩ := hne
    exact ⟨x, hfin.mem_toFinset.mpr hx⟩
  obtain ⟨y, hy, hymin⟩ := hfin.toFinset.exists_min_image φ hne'
  exact ⟨y, hfin.mem_toFinset.mp hy, fun z hz ↦ hymin z (hfin.mem_toFinset.mpr hz)⟩

private lemma pos_sub_ne_zero_u54 {V : Type u} {G : SimpleGraph V} {pos : V → ℂ}
    (hP : G.IsStraightLinePlanarDrawing pos) {u v : V} (huv : G.Adj u v) :
    pos v - pos u ≠ 0 :=
  sub_ne_zero.mpr (fun h ↦ huv.ne (hP.1 h).symm)

private lemma mem_openSegment_of_arg_eq_of_norm_lt {a b c : ℂ}
    (hb : b - a ≠ 0) (hc : c - a ≠ 0)
    (harg : Complex.arg (b - a) = Complex.arg (c - a)) (hlt : ‖b - a‖ < ‖c - a‖) :
    b ∈ openSegment ℝ a c := by
  set z₁ : ℂ := b - a
  set z₂ : ℂ := c - a
  have hn₁ : 0 < ‖z₁‖ := norm_pos_iff.mpr hb
  have hn₂ : 0 < ‖z₂‖ := norm_pos_iff.mpr hc
  have hscale : (‖z₂‖ : ℂ) * z₁ = (‖z₁‖ : ℂ) * z₂ := by
    calc
      (‖z₂‖ : ℂ) * z₁
          = (‖z₂‖ : ℂ) * ((‖z₁‖ : ℂ) * Complex.exp ((Complex.arg z₁ : ℂ) * Complex.I)) := by
        rw [Complex.norm_mul_exp_arg_mul_I z₁]
      _ = (‖z₁‖ : ℂ) * ((‖z₂‖ : ℂ) * Complex.exp ((Complex.arg z₂ : ℂ) * Complex.I)) := by
        rw [harg]; ring
      _ = (‖z₁‖ : ℂ) * z₂ := by rw [Complex.norm_mul_exp_arg_mul_I z₂]
  refine ⟨1 - ‖z₁‖ / ‖z₂‖, ‖z₁‖ / ‖z₂‖, ?_, div_pos hn₁ hn₂, by ring, ?_⟩
  · rw [sub_pos, div_lt_one hn₂]; exact hlt
  · simp only [Complex.real_smul, Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_div]
    have hnz : (‖z₂‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hn₂.ne'
    have hz₁_eq : z₁ = ((‖z₁‖ : ℂ) / (‖z₂‖ : ℂ)) * z₂ := by
      field_simp [hnz]
      linear_combination hscale
    calc
      (1 - (‖z₁‖ : ℂ) / (‖z₂‖ : ℂ)) * a + ((‖z₁‖ : ℂ) / (‖z₂‖ : ℂ)) * c
          = a + ((‖z₁‖ : ℂ) / (‖z₂‖ : ℂ)) * z₂ := by simp only [z₂]; ring
      _ = a + z₁ := by rw [← hz₁_eq]
      _ = b := by simp only [z₁]; ring

private lemma arg_injOn_neighbor {V : Type u} {G : SimpleGraph V} {pos : V → ℂ}
    (hP : G.IsStraightLinePlanarDrawing pos) (u : V) :
    Set.InjOn (fun w : V ↦ Complex.arg (pos w - pos u)) {w : V | G.Adj u w} := by
  intro w₁ hw₁ w₂ hw₂ harg
  dsimp only at harg
  by_contra hne
  have hz₁ : pos w₁ - pos u ≠ 0 := pos_sub_ne_zero_u54 hP hw₁
  have hz₂ : pos w₂ - pos u ≠ 0 := pos_sub_ne_zero_u54 hP hw₂
  have hn_ne : ‖pos w₁ - pos u‖ ≠ ‖pos w₂ - pos u‖ := by
    intro heq
    have hzeq : pos w₁ - pos u = pos w₂ - pos u := by
      rw [← Complex.norm_mul_exp_arg_mul_I (pos w₁ - pos u),
        ← Complex.norm_mul_exp_arg_mul_I (pos w₂ - pos u), heq, harg]
    exact hne (hP.1 (sub_left_inj.mp hzeq))
  rcases lt_or_gt_of_ne hn_ne with hlt | hgt
  · exact hP.2.1 hw₂ w₁ (mem_openSegment_of_arg_eq_of_norm_lt hz₁ hz₂ harg hlt)
  · exact hP.2.1 hw₁ w₂ (mem_openSegment_of_arg_eq_of_norm_lt hz₂ hz₁ harg.symm hgt)

/-- `IsCycNext S φ x y` asserts that `y` is the immediate cyclic successor of `x` in `S`
with respect to the strictly ordered real key `φ`. -/
private def IsCycNext {α : Type*} (S : Set α) (φ : α → ℝ) (x y : α) : Prop :=
  y ∈ S ∧
    ((∃ z ∈ S, φ x < φ z) → φ x < φ y ∧ ∀ z ∈ S, φ x < φ z → φ y ≤ φ z) ∧
    ((∀ z ∈ S, φ z ≤ φ x) → ∀ z ∈ S, φ y ≤ φ z)

private lemma existsUnique_isCycNext {α : Type*} {S : Set α} (hfin : S.Finite)
    {φ : α → ℝ} (hinj : Set.InjOn φ S) {x : α} (hx : x ∈ S) :
    ∃! y : α, IsCycNext S φ x y := by
  have hex : ∃ y, IsCycNext S φ x y := by
    by_cases hab : ∃ z ∈ S, φ x < φ z
    · set T : Set α := {z ∈ S | φ x < φ z}
      have hTfin : T.Finite := hfin.subset (fun z hz ↦ hz.1)
      have hTne : T.Nonempty := by obtain ⟨z, hzS, hxz⟩ := hab; exact ⟨z, hzS, hxz⟩
      obtain ⟨y, hyT, hymin⟩ := set_finite_exists_min_image hTfin φ hTne
      refine ⟨y, hyT.1, fun _ ↦ ⟨hyT.2, fun z hzS hxz ↦ hymin z ⟨hzS, hxz⟩⟩, fun hall ↦ ?_⟩
      obtain ⟨z, hzS, hxz⟩ := hab
      exact absurd (hall z hzS) (not_le_of_gt hxz)
    · have hall : ∀ z ∈ S, φ z ≤ φ x := fun z hzS ↦
        le_of_not_gt (fun hlt ↦ hab ⟨z, hzS, hlt⟩)
      obtain ⟨y, hyS, hymin⟩ := set_finite_exists_min_image hfin φ ⟨x, hx⟩
      exact ⟨y, hyS, fun h ↦ absurd h hab, fun _ z hzS ↦ hymin z hzS⟩
  obtain ⟨y, hy⟩ := hex
  refine ⟨y, hy, fun y' hy' ↦ ?_⟩
  apply hinj hy'.1 hy.1
  by_cases hab : ∃ z ∈ S, φ x < φ z
  · have h1 := hy.2.1 hab
    have h2 := hy'.2.1 hab
    exact le_antisymm (h2.2 y hy.1 h1.1) (h1.2 y' hy'.1 h2.1)
  · have hall : ∀ z ∈ S, φ z ≤ φ x := fun z hzS ↦
      le_of_not_gt (fun hlt ↦ hab ⟨z, hzS, hlt⟩)
    exact le_antisymm (hy'.2.2 hall y hy.1) (hy.2.2 hall y' hy'.1)

private lemma isCycNext_neg_of_isCycNext {α : Type*} {S : Set α} {φ : α → ℝ}
    {x y : α} (hx : x ∈ S) (hxy : IsCycNext S φ x y) :
    IsCycNext S (fun z ↦ -φ z) y x := by
  refine ⟨hx, fun hab ↦ ?_, fun hall ↦ ?_⟩
  · by_cases hxab : ∃ z ∈ S, φ x < φ z
    · obtain ⟨hxy_lt, hmin⟩ := hxy.2.1 hxab
      refine ⟨neg_lt_neg hxy_lt, fun z hzS hzy ↦ ?_⟩
      have hzy' : φ z < φ y := neg_lt_neg_iff.mp hzy
      have hzx : φ z ≤ φ x := by
        by_contra hlt
        exact not_le_of_gt hzy' (hmin z hzS (lt_of_not_ge hlt))
      exact neg_le_neg hzx
    · have hxall : ∀ z ∈ S, φ z ≤ φ x := fun z hzS ↦
        le_of_not_gt (fun hlt ↦ hxab ⟨z, hzS, hlt⟩)
      have hymin : ∀ z ∈ S, φ y ≤ φ z := hxy.2.2 hxall
      obtain ⟨z, hzS, hzy⟩ := hab
      exact absurd (hymin z hzS) (not_le_of_gt (neg_lt_neg_iff.mp hzy))
  · have hymin : ∀ z ∈ S, φ y ≤ φ z := fun z hzS ↦ neg_le_neg_iff.mp (hall z hzS)
    by_cases hxab : ∃ z ∈ S, φ x < φ z
    · exact absurd (hymin x hx) (not_le_of_gt (hxy.2.1 hxab).1)
    · intro z hzS
      exact neg_le_neg (le_of_not_gt (fun hlt ↦ hxab ⟨z, hzS, hlt⟩))

private lemma isCycNext_neg_iff {α : Type*} {S : Set α} {φ : α → ℝ}
    {x y : α} (hx : x ∈ S) (hy : y ∈ S) :
    IsCycNext S φ x y ↔ IsCycNext S (fun z ↦ -φ z) y x :=
  ⟨isCycNext_neg_of_isCycNext hx, fun h ↦ by simpa [neg_neg] using isCycNext_neg_of_isCycNext hy h⟩

private lemma isCycNext_diff_of_ne {α : Type*} {S : Set α} {φ : α → ℝ}
    {x y x₀ : α} (hxy : IsCycNext S φ x y) (hy : y ≠ x₀) :
    IsCycNext (S \ {x₀}) φ x y := by
  refine ⟨⟨hxy.1, hy⟩, fun hab ↦ ?_, fun hall ↦ ?_⟩
  · obtain ⟨w, ⟨hwS, _⟩, hxw⟩ := hab
    obtain ⟨hxy_lt, hmin⟩ := hxy.2.1 ⟨w, hwS, hxw⟩
    exact ⟨hxy_lt, fun z hz hxz ↦ hmin z hz.1 hxz⟩
  · by_cases hab : ∃ z ∈ S, φ x < φ z
    · exact absurd (hall y ⟨hxy.1, hy⟩) (not_le_of_gt (hxy.2.1 hab).1)
    · have hallS : ∀ z ∈ S, φ z ≤ φ x := fun z hzS ↦
        le_of_not_gt (fun hlt ↦ hab ⟨z, hzS, hlt⟩)
      intro z hz
      exact hxy.2.2 hallS z hz.1

private lemma isCycNext_diff_of_eq {α : Type*} {S : Set α} {φ : α → ℝ} (hinj : Set.InjOn φ S)
    {x x₀ z : α} (hx : x ∈ S) (hxne : x ≠ x₀)
    (h1 : IsCycNext S φ x x₀) (h2 : IsCycNext S φ x₀ z) :
    IsCycNext (S \ {x₀}) φ x z := by
  have hzne : z ≠ x₀ := by
    intro hzeq
    subst hzeq
    by_cases hab : ∃ w ∈ S, φ z < φ w
    · exact lt_irrefl _ (h2.2.1 hab).1
    · have hmax : ∀ w ∈ S, φ w ≤ φ z := fun w hwS ↦
        le_of_not_gt (fun hlt ↦ hab ⟨w, hwS, hlt⟩)
      exact hxne (hinj hx h2.1 (le_antisymm (hmax x hx) (h2.2.2 hmax x hx)))
  refine ⟨⟨h2.1, hzne⟩, fun hab ↦ ?_, fun hall ↦ ?_⟩
  · obtain ⟨w, ⟨hwS, hwne⟩, hxw⟩ := hab
    obtain ⟨hxx₀, hmin₁⟩ := h1.2.1 ⟨w, hwS, hxw⟩
    have hx₀w : φ x₀ < φ w :=
      lt_of_le_of_ne (hmin₁ w hwS hxw) (fun heq ↦ hwne (hinj h1.1 hwS heq).symm)
    obtain ⟨hx₀z, hmin₂⟩ := h2.2.1 ⟨w, hwS, hx₀w⟩
    refine ⟨hxx₀.trans hx₀z, fun u hu hxu ↦ ?_⟩
    have hx₀u : φ x₀ < φ u :=
      lt_of_le_of_ne (hmin₁ u hu.1 hxu) (fun heq ↦ hu.2 (hinj h1.1 hu.1 heq).symm)
    exact hmin₂ u hu.1 hx₀u
  · by_cases hxx₀ : φ x < φ x₀
    · have hx₀max : ∀ w ∈ S, φ w ≤ φ x₀ := by
        intro w hwS
        by_cases hwx₀ : w = x₀
        · rw [hwx₀]
        · exact (hall w ⟨hwS, hwx₀⟩).trans hxx₀.le
      intro w hw
      exact h2.2.2 hx₀max w hw.1
    · have hxmax : ∀ w ∈ S, φ w ≤ φ x := by
        intro w hwS
        by_cases hwx₀ : w = x₀
        · rw [hwx₀]; exact le_of_not_gt hxx₀
        · exact hall w ⟨hwS, hwx₀⟩
      have hx₀min : ∀ w ∈ S, φ x₀ ≤ φ w := h1.2.2 hxmax
      have hx₀lt : φ x₀ < φ x :=
        lt_of_le_of_ne (hx₀min x hx) (fun heq ↦ hxne (hinj h1.1 hx heq).symm)
      obtain ⟨_, hmin₂⟩ := h2.2.1 ⟨x, hx, hx₀lt⟩
      intro w hw
      have hx₀w : φ x₀ < φ w :=
        lt_of_le_of_ne (hx₀min w hw.1) (fun heq ↦ hw.2 (hinj h1.1 hw.1 heq).symm)
      exact hmin₂ w hw.1 hx₀w

private noncomputable def dartArg_u54 {V : Type u} {G : SimpleGraph V}
    (pos : V → ℂ) (d : G.Dart) : ℝ :=
  Complex.arg (pos d.snd - pos d.fst)

private lemma dartArg_injOn_out {V : Type u} {G : SimpleGraph V} {pos : V → ℂ}
    (hP : G.IsStraightLinePlanarDrawing pos) (v : V) :
    Set.InjOn (dartArg_u54 pos) {d : G.Dart | d.fst = v} := by
  intro d₁ hd₁ d₂ hd₂ harg
  have hd₁' : d₁.fst = v := hd₁
  have hd₂' : d₂.fst = v := hd₂
  have hw₁ : G.Adj v d₁.snd := hd₁' ▸ d₁.adj
  have hw₂ : G.Adj v d₂.snd := hd₂' ▸ d₂.adj
  have harg' : Complex.arg (pos d₁.snd - pos v) = Complex.arg (pos d₂.snd - pos v) := by
    simpa [dartArg_u54, hd₁', hd₂'] using harg
  have hsnd : d₁.snd = d₂.snd := arg_injOn_neighbor hP v hw₁ hw₂ harg'
  ext
  · exact hd₁'.trans hd₂'.symm
  · exact hsnd

private lemma existsUnique_dartCycNext {V : Type u} [Finite V]
    {G : SimpleGraph V} {pos : V → ℂ} (hP : G.IsStraightLinePlanarDrawing pos) (d : G.Dart) :
    ∃! d' : G.Dart, IsCycNext {e : G.Dart | e.fst = d.fst} (dartArg_u54 pos) d d' := by
  have : Finite G.Dart := finite_dart_u54 G
  exact existsUnique_isCycNext (Set.toFinite _) (dartArg_injOn_out hP d.fst) rfl

private noncomputable def dartCycNext {V : Type u} [Finite V]
    {G : SimpleGraph V} (pos : V → ℂ) (hP : G.IsStraightLinePlanarDrawing pos)
    (d : G.Dart) : G.Dart :=
  (existsUnique_dartCycNext hP d).choose

private lemma isCycNext_dartCycNext {V : Type u} [Finite V]
    {G : SimpleGraph V} (pos : V → ℂ) (hP : G.IsStraightLinePlanarDrawing pos)
    (d : G.Dart) :
    IsCycNext {e : G.Dart | e.fst = d.fst} (dartArg_u54 pos) d (dartCycNext pos hP d) :=
  (existsUnique_dartCycNext hP d).choose_spec.1

private lemma dartCycNext_eq_of_isCycNext {V : Type u} [Finite V]
    {G : SimpleGraph V} {pos : V → ℂ} (hP : G.IsStraightLinePlanarDrawing pos)
    {d d' : G.Dart} (h : IsCycNext {e : G.Dart | e.fst = d.fst} (dartArg_u54 pos) d d') :
    dartCycNext pos hP d = d' :=
  ((existsUnique_dartCycNext hP d).choose_spec.2 d' h).symm

private lemma dartCycPrev_existsUnique {V : Type u} [Finite V]
    {G : SimpleGraph V} {pos : V → ℂ} (hP : G.IsStraightLinePlanarDrawing pos) (d : G.Dart) :
    ∃! d' : G.Dart, IsCycNext {e : G.Dart | e.fst = d.fst} (fun e ↦ -dartArg_u54 pos e) d d' := by
  have : Finite G.Dart := finite_dart_u54 G
  refine existsUnique_isCycNext (Set.toFinite _) ?_ rfl
  intro e₁ he₁ e₂ he₂ heq
  exact dartArg_injOn_out hP d.fst he₁ he₂ (neg_inj.mp heq)

private noncomputable def dartCycPrev {V : Type u} [Finite V]
    {G : SimpleGraph V} (pos : V → ℂ) (hP : G.IsStraightLinePlanarDrawing pos)
    (d : G.Dart) : G.Dart :=
  (dartCycPrev_existsUnique hP d).choose

private lemma dartCycPrev_dartCycNext {V : Type u} [Finite V]
    {G : SimpleGraph V} (pos : V → ℂ) (hP : G.IsStraightLinePlanarDrawing pos)
    (d : G.Dart) :
    dartCycPrev pos hP (dartCycNext pos hP d) = d := by
  have hnext := isCycNext_dartCycNext pos hP d
  have hfst : (dartCycNext pos hP d).fst = d.fst := hnext.1
  have hprev : IsCycNext {e : G.Dart | e.fst = (dartCycNext pos hP d).fst}
      (fun e ↦ -dartArg_u54 pos e) (dartCycNext pos hP d) d := by
    rw [hfst]
    exact isCycNext_neg_of_isCycNext rfl hnext
  exact ((dartCycPrev_existsUnique hP (dartCycNext pos hP d)).choose_spec.2 d hprev).symm

private lemma dartCycNext_dartCycPrev {V : Type u} [Finite V]
    {G : SimpleGraph V} (pos : V → ℂ) (hP : G.IsStraightLinePlanarDrawing pos)
    (d : G.Dart) :
    dartCycNext pos hP (dartCycPrev pos hP d) = d := by
  have hprev := (dartCycPrev_existsUnique hP d).choose_spec.1
  have hfst : (dartCycPrev pos hP d).fst = d.fst := hprev.1
  have hnext : IsCycNext {e : G.Dart | e.fst = (dartCycPrev pos hP d).fst}
      (dartArg_u54 pos) (dartCycPrev pos hP d) d := by
    rw [hfst]
    exact (isCycNext_neg_iff hprev.1 rfl).mpr hprev
  exact dartCycNext_eq_of_isCycNext hP hnext

private noncomputable def dartCycPerm {V : Type u} [Finite V]
    {G : SimpleGraph V} (pos : V → ℂ) (hP : G.IsStraightLinePlanarDrawing pos) :
    Equiv.Perm G.Dart where
  toFun := dartCycNext pos hP
  invFun := dartCycPrev pos hP
  left_inv := dartCycPrev_dartCycNext pos hP
  right_inv := dartCycNext_dartCycPrev pos hP

private lemma dartCycPerm_sameCycle {V : Type u} [Finite V]
    {G : SimpleGraph V} (pos : V → ℂ) (hP : G.IsStraightLinePlanarDrawing pos)
    {d₁ d₂ : G.Dart} (hfst : d₁.fst = d₂.fst) :
    (dartCycPerm pos hP).SameCycle d₁ d₂ := by
  classical
  have : Finite G.Dart := finite_dart_u54 G
  let _ : Fintype G.Dart := Fintype.ofFinite G.Dart
  set v : V := d₁.fst
  set S : Set G.Dart := {e : G.Dart | e.fst = v}
  obtain ⟨m, hmS, hmmin⟩ := set_finite_exists_min_image (Set.toFinite S) (dartArg_u54 pos) ⟨d₁, rfl⟩
  have hreach : ∀ k : ℕ, ∀ w : G.Dart, w.fst = v →
      (Finset.univ.filter (fun e : G.Dart ↦ e.fst = v ∧ dartArg_u54 pos e < dartArg_u54 pos w)).card = k →
      (dartCycPerm pos hP).SameCycle m w := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro w hw hcard
      by_cases hwm : w = m
      · rw [hwm]
      · set w' : G.Dart := (dartCycPerm pos hP).symm w
        have hw'fst : w'.fst = v :=
          (dartCycPrev_existsUnique hP w).choose_spec.1.1.trans hw
        have hw'next : IsCycNext S (dartArg_u54 pos) w' w := by
          have h1 := isCycNext_dartCycNext pos hP w'
          have h2 : dartCycNext pos hP w' = w := (dartCycPerm pos hP).apply_symm_apply w
          simpa [S, h2, hw'fst] using h1
        have hneg : IsCycNext S (fun e ↦ -dartArg_u54 pos e) w w' :=
          isCycNext_neg_of_isCycNext hw'fst hw'next
        have hm_lt : dartArg_u54 pos m < dartArg_u54 pos w :=
          lt_of_le_of_ne (hmmin w hw) (fun heq ↦ hwm (dartArg_injOn_out hP v hw hmS heq.symm))
        have hw'_lt : dartArg_u54 pos w' < dartArg_u54 pos w :=
          neg_lt_neg_iff.mp (hneg.2.1 ⟨m, hmS, neg_lt_neg hm_lt⟩).1
        have hss : Finset.univ.filter (fun e : G.Dart ↦ e.fst = v ∧ dartArg_u54 pos e < dartArg_u54 pos w')
            ⊂ Finset.univ.filter (fun e : G.Dart ↦ e.fst = v ∧ dartArg_u54 pos e < dartArg_u54 pos w) := by
          rw [Finset.ssubset_iff_subset_ne]
          refine ⟨fun e he ↦ ?_, fun heq ↦ ?_⟩
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
            exact ⟨he.1, he.2.trans hw'_lt⟩
          · have hmem : w' ∈ Finset.univ.filter
                (fun e : G.Dart ↦ e.fst = v ∧ dartArg_u54 pos e < dartArg_u54 pos w) := by
              simp only [Finset.mem_filter, Finset.mem_univ, true_and]
              exact ⟨hw'fst, hw'_lt⟩
            rw [← heq] at hmem
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hmem
            exact lt_irrefl _ hmem.2
        have hsc' := ih _ (hcard ▸ Finset.card_lt_card hss) w' hw'fst rfl
        have hstep : (dartCycPerm pos hP).SameCycle w' w :=
          ⟨1, by rw [zpow_one]; exact (dartCycPerm pos hP).apply_symm_apply w⟩
        exact hsc'.trans hstep
  exact (hreach _ d₁ rfl rfl).symm.trans (hreach _ d₂ hfst.symm rfl)

/-- The canonical counterclockwise angular rotation scheme induced by a straight-line planar
drawing `pos : V → ℂ` of a finite simple graph `G`. -/
noncomputable def geomCCWRotationScheme {V : Type u} [Finite V]
    (G : SimpleGraph V) (pos : V → ℂ) (hP : G.IsStraightLinePlanarDrawing pos) :
    G.RotationScheme where
  rot := dartCycPerm pos hP
  fst_rot d := (isCycNext_dartCycNext pos hP d).1
  sameCycle_of_fst_eq hfst := dartCycPerm_sameCycle pos hP hfst

/-- Cyclic angular characterization of `geomCCWRotationScheme`: no neighbor ray lies strictly
counterclockwise between a dart and its image under `rot`. -/
theorem geomCCWRotationScheme_rot_characterization {V : Type u} [Finite V]
    (G : SimpleGraph V) (pos : V → ℂ) (hP : G.IsStraightLinePlanarDrawing pos) (d : G.Dart) :
    let d' := (geomCCWRotationScheme G pos hP).rot d
    (Complex.arg (pos d.snd - pos d.fst) < Complex.arg (pos d'.snd - pos d.fst) →
      ∀ w : V, G.Adj d.fst w →
        ¬ (Complex.arg (pos d.snd - pos d.fst) < Complex.arg (pos w - pos d.fst) ∧
           Complex.arg (pos w - pos d.fst) < Complex.arg (pos d'.snd - pos d.fst))) ∧
    (Complex.arg (pos d'.snd - pos d.fst) ≤ Complex.arg (pos d.snd - pos d.fst) →
      ∀ w : V, G.Adj d.fst w →
        ¬ (Complex.arg (pos d.snd - pos d.fst) < Complex.arg (pos w - pos d.fst) ∨
           Complex.arg (pos w - pos d.fst) < Complex.arg (pos d'.snd - pos d.fst))) := by
  intro d'
  have hcyc : IsCycNext {e : G.Dart | e.fst = d.fst} (dartArg_u54 pos) d d' :=
    isCycNext_dartCycNext pos hP d
  have hfst' : d'.fst = d.fst := hcyc.1
  constructor
  · intro hlt w hw ⟨h1, h2⟩
    let dw : G.Dart := ⟨(d.fst, w), hw⟩
    have hle := (hcyc.2.1 ⟨dw, rfl, h1⟩).2 dw rfl h1
    exact not_le_of_gt h2 (by simpa [dartArg_u54, hfst', dw] using hle)
  · intro hle w hw hor
    let dw : G.Dart := ⟨(d.fst, w), hw⟩
    have hno : ¬ ∃ z ∈ {e : G.Dart | e.fst = d.fst}, dartArg_u54 pos d < dartArg_u54 pos z := by
      intro hab
      exact not_le_of_gt (by simpa [dartArg_u54, hfst'] using (hcyc.2.1 hab).1) hle
    have hall : ∀ z ∈ {e : G.Dart | e.fst = d.fst}, dartArg_u54 pos z ≤ dartArg_u54 pos d := fun z hz ↦
      le_of_not_gt (fun hgt ↦ hno ⟨z, hz, hgt⟩)
    rcases hor with hgt | hlt
    · exact not_le_of_gt hgt (by simpa [dartArg_u54, dw] using hall dw rfl)
    · exact not_le_of_gt hlt (by simpa [dartArg_u54, hfst', dw] using hcyc.2.2 hall dw rfl)

/-- Deleting an edge from the geometric counterclockwise rotation scheme yields the geometric
counterclockwise rotation scheme of the edge-deleted subgraph. -/
theorem geomCCWRotationScheme_deleteEdgeDart {V : Type u} [Finite V]
    (G : SimpleGraph V) (pos : V → ℂ) (hP : G.IsStraightLinePlanarDrawing pos) (d₁ : G.Dart) :
    (geomCCWRotationScheme G pos hP).deleteEdgeDart d₁ =
      geomCCWRotationScheme (G.deleteEdges {d₁.edge}) pos
        (hP.mono (SimpleGraph.deleteEdges_le {d₁.edge})) := by
  classical
  have : Finite G.Dart := finite_dart_u54 G
  let R := geomCCWRotationScheme G pos hP
  let H := G.deleteEdges {d₁.edge}
  let hPH := hP.mono (SimpleGraph.deleteEdges_le {d₁.edge} : H ≤ G)
  let RH := geomCCWRotationScheme H pos hPH
  let e := deleteEdgeDartEquiv G d₁.edge
  apply RotationScheme.ext
  ext1 d
  suffices h : (e ((R.deleteEdgeDart d₁).rot d)).1 = (e (RH.rot d)).1 by
    exact e.injective (Subtype.ext h)
  have hLHS : (e ((R.deleteEdgeDart d₁).rot d)).1 = deleteEdgeAmbientRot R d₁ (e d).1 := by
    change (e (e.symm ⟨deleteEdgeAmbientRot R d₁ (e d).1, _⟩)).1 = _
    rw [Equiv.apply_symm_apply]
  rw [hLHS]
  set x : G.Dart := (e d).1
  set y : G.Dart := (e (RH.rot d)).1
  have hxne : x.edge ≠ d₁.edge := (e d).2
  have hx_ne₁ : x ≠ d₁ := fun heq ↦ hxne (by simp [heq])
  have hx_ne₂ : x ≠ d₁.symm := fun heq ↦ hxne (by simp [heq])
  have hRH : IsCycNext {z : H.Dart | z.fst = d.fst} (dartArg_u54 pos) d (RH.rot d) :=
    isCycNext_dartCycNext pos hPH d
  have hxfst : x.fst = d.fst := deleteEdgeDartEquiv_fst G d₁.edge d
  have hyfst : y.fst = x.fst :=
    (deleteEdgeDartEquiv_fst G d₁.edge (RH.rot d)).trans (hRH.1.trans hxfst.symm)
  have harg_e : ∀ z : H.Dart, dartArg_u54 pos (e z).1 = dartArg_u54 pos z := fun z ↦ by
    simp [dartArg_u54, e, deleteEdgeDartEquiv_fst, deleteEdgeDartEquiv_snd]
  have hmem_iff : ∀ z : G.Dart,
      (z.fst = x.fst ∧ z.edge ≠ d₁.edge) ↔ ∃ w : H.Dart, w.fst = d.fst ∧ (e w).1 = z := by
    intro z
    constructor
    · rintro ⟨hzf, hze⟩
      refine ⟨e.symm ⟨z, hze⟩, ?_, by simp⟩
      simpa [hxfst] using (deleteEdgeDartEquiv_fst G d₁.edge (e.symm ⟨z, hze⟩)).symm.trans hzf
    · rintro ⟨w, hwf, rfl⟩
      exact ⟨(deleteEdgeDartEquiv_fst G d₁.edge w).trans (hwf.trans hxfst.symm), (e w).2⟩
  have hy_cyc : IsCycNext {z : G.Dart | z.fst = x.fst ∧ z.edge ≠ d₁.edge} (dartArg_u54 pos) x y := by
    refine ⟨⟨hyfst, (e (RH.rot d)).2⟩, fun hab ↦ ?_, fun hall ↦ ?_⟩
    · obtain ⟨z, hz, hxz⟩ := hab
      obtain ⟨w, hwf, rfl⟩ := (hmem_iff z).mp hz
      obtain ⟨hltH, hminH⟩ := hRH.2.1 ⟨w, hwf, by simpa [x, harg_e] using hxz⟩
      refine ⟨by simpa [x, y, harg_e] using hltH, fun u hu hxu ↦ ?_⟩
      obtain ⟨w', hw'f, rfl⟩ := (hmem_iff u).mp hu
      simpa [y, harg_e] using hminH w' hw'f (by simpa [x, harg_e] using hxu)
    · have hallH : ∀ w ∈ {w : H.Dart | w.fst = d.fst}, dartArg_u54 pos w ≤ dartArg_u54 pos d := by
        intro w hwf
        simpa [x, harg_e] using hall (e w).1 ((hmem_iff (e w).1).mpr ⟨w, hwf, rfl⟩)
      intro u hu
      obtain ⟨w', hw'f, rfl⟩ := (hmem_iff u).mp hu
      simpa [y, harg_e] using hRH.2.2 hallH w' hw'f
  have hr_cyc : IsCycNext {z : G.Dart | z.fst = x.fst ∧ z.edge ≠ d₁.edge} (dartArg_u54 pos) x
      (deleteEdgeAmbientRot R d₁ x) := by
    have hstep1 : (Equiv.swap d₁ (R.rot d₁) * R.rot) x =
        if R.rot x = d₁ then R.rot d₁ else R.rot x := by
      change Equiv.swap d₁ (R.rot d₁) (R.rot x) = _
      split_ifs with h
      · rw [h, Equiv.swap_apply_left]
      · exact Equiv.swap_apply_of_ne_of_ne h (fun heq ↦ hx_ne₁ (R.rot.injective heq))
    have hx_amb : deleteEdgeAmbientRot R d₁ x =
        if R.rot x = d₁ then R.rot d₁
        else if R.rot x = d₁.symm then R.rot d₁.symm
        else R.rot x := by
      change Equiv.swap d₁.symm (R.rot d₁.symm) ((Equiv.swap d₁ (R.rot d₁) * R.rot) x) = _
      by_cases h1 : R.rot x = d₁
      · rw [hstep1, ite_eq_left_iff.mpr (fun h ↦ absurd h1 h)]
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd h1 h)]
        exact Equiv.swap_apply_of_ne_of_ne
          (fun h ↦ d₁.fst_ne_snd ((R.fst_rot d₁).symm.trans (congrArg (fun d ↦ d.fst) h)))
          (fun h ↦ d₁.symm_ne (R.rot.injective h).symm)
      · rw [hstep1, ite_eq_right_iff.mpr (fun h ↦ absurd h h1)]
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h1)]
        split_ifs with h2
        · rw [h2, Equiv.swap_apply_left]
        · exact Equiv.swap_apply_of_ne_of_ne h2 (fun heq ↦ hx_ne₂ (R.rot.injective heq))
    rw [hx_amb]
    have hskip : ∀ {x₀ : G.Dart}, x₀.fst = x.fst → x ≠ x₀ →
        {z : G.Dart | z.fst = x.fst ∧ z.edge ≠ d₁.edge} =
          {z : G.Dart | z.fst = x.fst} \ {x₀} →
        IsCycNext {z : G.Dart | z.fst = x.fst ∧ z.edge ≠ d₁.edge} (dartArg_u54 pos) x
          (if R.rot x = x₀ then R.rot x₀ else R.rot x) := by
      intro x₀ hx₀f hne hset
      rw [hset]
      split_ifs with h
      · exact isCycNext_diff_of_eq (dartArg_injOn_out hP x.fst) rfl hne
          (by rw [← h]; exact isCycNext_dartCycNext pos hP x)
          (by rw [← hx₀f]; exact isCycNext_dartCycNext pos hP x₀)
      · exact isCycNext_diff_of_ne (isCycNext_dartCycNext pos hP x) h
    by_cases hxf1 : x.fst = d₁.fst
    · have hne2 : R.rot x ≠ d₁.symm := fun heq ↦
        d₁.fst_ne_snd (hxf1.symm.trans ((R.fst_rot x).symm.trans (congrArg (fun d ↦ d.fst) heq)))
      simp only [hne2, ↓reduceIte]
      refine hskip hxf1.symm hx_ne₁ ?_
      ext z
      simp only [Set.mem_ofPred_eq, Set.mem_sdiff, Set.mem_singleton_iff,
        ne_eq, dart_edge_eq_iff, not_or]
      exact ⟨fun ⟨hzf, h1, _⟩ ↦ ⟨hzf, h1⟩, fun ⟨hzf, h1⟩ ↦ ⟨hzf, h1, fun heq ↦
        d₁.fst_ne_snd (hxf1.symm.trans (hzf.symm.trans (congrArg (fun d ↦ d.fst) heq)))⟩⟩
    · by_cases hxf2 : x.fst = d₁.snd
      · have hne1 : R.rot x ≠ d₁ := fun heq ↦
          hxf1 ((R.fst_rot x).symm.trans (congrArg (fun d ↦ d.fst) heq))
        simp only [hne1, ↓reduceIte]
        refine hskip hxf2.symm hx_ne₂ ?_
        ext z
        simp only [Set.mem_ofPred_eq, Set.mem_sdiff, Set.mem_singleton_iff,
          ne_eq, dart_edge_eq_iff, not_or]
        exact ⟨fun ⟨hzf, _, h2⟩ ↦ ⟨hzf, h2⟩, fun ⟨hzf, h2⟩ ↦ ⟨hzf, fun heq ↦
          hxf1 (hzf.symm.trans (congrArg (fun d ↦ d.fst) heq)), h2⟩⟩
      · have hne1 : R.rot x ≠ d₁ := fun heq ↦
          hxf1 ((R.fst_rot x).symm.trans (congrArg (fun d ↦ d.fst) heq))
        have hne2 : R.rot x ≠ d₁.symm := fun heq ↦
          hxf2 ((R.fst_rot x).symm.trans (congrArg (fun d ↦ d.fst) heq))
        simp only [hne1, hne2, ↓reduceIte]
        have hset : {z : G.Dart | z.fst = x.fst ∧ z.edge ≠ d₁.edge} =
            {z : G.Dart | z.fst = x.fst} := by
          ext z
          simp only [Set.mem_ofPred_eq, and_iff_left_iff_imp, ne_eq, dart_edge_eq_iff, not_or]
          intro hzf
          exact ⟨fun heq ↦ hxf1 (hzf.symm.trans (congrArg (fun d ↦ d.fst) heq)),
            fun heq ↦ hxf2 (hzf.symm.trans (congrArg (fun d ↦ d.fst) heq))⟩
        rw [hset]
        exact isCycNext_dartCycNext pos hP x
  have hinj : Set.InjOn (dartArg_u54 pos) {z : G.Dart | z.fst = x.fst ∧ z.edge ≠ d₁.edge} :=
    (dartArg_injOn_out hP x.fst).mono (fun _ hz ↦ hz.1)
  exact (existsUnique_isCycNext (Set.toFinite _) hinj ⟨rfl, hxne⟩).unique hr_cyc hy_cyc


end
end SimpleGraph
end Unit54

section Unit55
-- PlaneEuler433.PolygonalWinding
/- Adapted for Lean 4.33.1 from formal-papers/PaperLib/Combinatorics/PlanarIncidence/PolygonalWinding.lean lines 1–484 (Apache-2.0). Trimmed unrelated results, redirected imports and switched to non-module layout. -/







/-!
# Polygonal Winding Numbers and Edge-Midpoint Jordan Separation

This module defines the locus of a closed polygonal curve in `ℂ` and its polygonal winding
number (as a sum of signed turning angles), establishes that the winding number is a locally
constant integer multiple of `2π` on the complement of the polygon, and proves an elementary
edge-midpoint Jordan separation theorem showing that points on opposite sides of any simple
edge have distinct winding numbers. All results are proved under standard Lean axioms.

## Main definitions

* `Complex.polygonLocus`: the union of the closed line segments joining consecutive vertices
  of a closed polygon `w : Fin n → ℂ`.
* `Complex.polygonalWinding`: the sum of `Complex.arg ((w (i + 1) - z) / (w i - z))` over
  all edges `i : Fin n`.

## Main results

* `Complex.div_sub_mem_slitPlane_of_notMem_segment`: for `z` outside the segment `[a, b]`,
  the quotient `(b - z) / (a - z)` lies in `Complex.slitPlane`.
* `Complex.exists_int_mul_two_pi_eq_polygonalWinding`: outside `polygonLocus w`, the polygonal
  winding number is an integer multiple of `2 * Real.pi`.
* `Complex.continuousOn_polygonalWinding`: `polygonalWinding w` is continuous on the
  complement of `polygonLocus w`.
* `Complex.polygonalWinding_eq_of_path`: `polygonalWinding w` is invariant along paths in
  the complement of `polygonLocus w`.
* `Complex.exists_pos_polygonalWinding_ne_across_edge`: points sufficiently close to the
  midpoint of an edge missed by all other edges, displaced along the two opposite unit normals,
  lie outside `polygonLocus w` and have distinct polygonal winding numbers.
-/

section

namespace Complex

/-- The closed polygonal locus in `ℂ` formed by joining consecutive vertices `w i` and
`w (i + 1)` (with cyclic indexing on `Fin n`). -/
noncomputable def polygonLocus {n : ℕ} [NeZero n] (w : Fin n → ℂ) : Set ℂ :=
  ⋃ i : Fin n, segment ℝ (w i) (w (i + 1))

/-- Unfolding identity for `polygonLocus`. -/
theorem polygonLocus_def {n : ℕ} [NeZero n] (w : Fin n → ℂ) :
    polygonLocus w = ⋃ i : Fin n, segment ℝ (w i) (w (i + 1)) := by
  rfl

/-- Membership characterization for `polygonLocus`. -/
@[simp]
theorem mem_polygonLocus_iff {n : ℕ} [NeZero n] (w : Fin n → ℂ) {z : ℂ} :
    z ∈ polygonLocus w ↔ ∃ i : Fin n, z ∈ segment ℝ (w i) (w (i + 1)) := by
  simp [polygonLocus_def]

/-- The polygonal winding number of a closed polygon `w : Fin n → ℂ` around `z : ℂ`,
defined as the sum of the principal signed turning angles across all edges. -/
noncomputable def polygonalWinding {n : ℕ} [NeZero n] (w : Fin n → ℂ) (z : ℂ) : ℝ :=
  ∑ i : Fin n, Complex.arg ((w (i + 1) - z) / (w i - z))

/-- Unfolding identity for `polygonalWinding`. -/
theorem polygonalWinding_def {n : ℕ} [NeZero n] (w : Fin n → ℂ) (z : ℂ) :
    polygonalWinding w z = ∑ i : Fin n, Complex.arg ((w (i + 1) - z) / (w i - z)) := by
  rfl

/-- If `z` does not lie on the closed segment between `a` and `b`, then `(b - z) / (a - z)`
lies in the slit plane `ℂ \ (-∞, 0]`. -/
theorem div_sub_mem_slitPlane_of_notMem_segment {a b z : ℂ} (hz : z ∉ segment ℝ a b) :
    (b - z) / (a - z) ∈ Complex.slitPlane := by
  have haz : a - z ≠ 0 := by
    intro h
    have hza : z = a := (sub_eq_zero.mp h).symm
    exact hz (hza ▸ left_mem_segment ℝ a b)
  rw [Complex.mem_slitPlane_iff]
  by_contra h
  push Not at h
  rcases h with ⟨hre, him⟩
  set c : ℂ := (b - z) / (a - z)
  set r : ℝ := -c.re
  have hr : 0 ≤ r := neg_nonneg.mpr hre
  have hc : c = (-r : ℂ) := by
    apply Complex.ext
    · simp [r]
    · simp [him]
  have hbz : b - z = (-r : ℂ) * (a - z) := by
    calc
      b - z = c * (a - z) := (div_mul_cancel₀ (b - z) haz).symm
      _ = (-r : ℂ) * (a - z) := by rw [hc]
  have h1r : (0 : ℝ) < 1 + r := by linarith
  have h1r_ne : (1 + r : ℝ) ≠ 0 := ne_of_gt h1r
  have h1rC : (1 : ℂ) + (r : ℂ) ≠ 0 := by exact_mod_cast h1r_ne
  have hcomb : ((1 : ℂ) + (r : ℂ)) * z = (r : ℂ) * a + b := by
    linear_combination -hbz
  refine hz ⟨r / (1 + r), 1 / (1 + r), div_nonneg hr h1r.le, div_nonneg zero_le_one h1r.le, ?_, ?_⟩
  · field_simp [h1r_ne]
    ring
  · simp only [Complex.real_smul]
    apply mul_left_cancel₀ h1rC
    calc
      ((1 : ℂ) + (r : ℂ)) * (((r / (1 + r) : ℝ) : ℂ) * a + ((1 / (1 + r) : ℝ) : ℂ) * b)
          = (r : ℂ) * a + b := by
            push_cast
            field_simp [h1rC]
      _ = ((1 : ℂ) + (r : ℂ)) * z := hcomb.symm

private lemma vertex_sub_ne_zero_of_notMem_polygonLocus {n : ℕ} [NeZero n]
    {w : Fin n → ℂ} {z : ℂ} (hz : z ∉ polygonLocus w) (i : Fin n) :
    w i - z ≠ 0 := by
  intro h
  have hzw : z = w i := (sub_eq_zero.mp h).symm
  exact hz (mem_polygonLocus_iff w |>.mpr ⟨i, hzw ▸ left_mem_segment ℝ (w i) (w (i + 1))⟩)

private lemma prod_div_succ_eq_one {n : ℕ} [NeZero n] {α : Type*} [CommGroupWithZero α]
    (f : Fin n → α) (hf : ∀ i : Fin n, f i ≠ 0) :
    ∏ i : Fin n, f (i + 1) / f i = 1 := by
  rw [Finset.prod_div_distrib]
  have hshift : ∏ i : Fin n, f (i + 1) = ∏ i : Fin n, f i :=
    Fintype.prod_equiv (Equiv.addRight (1 : Fin n)) (fun i => f (i + 1)) f (fun _ => rfl)
  rw [hshift]
  exact div_self (Finset.prod_ne_zero_iff.mpr fun i _ => hf i)

/-- At every point outside `polygonLocus w`, the polygonal winding number is an integer
multiple of `2 * Real.pi`. -/
theorem exists_int_mul_two_pi_eq_polygonalWinding {n : ℕ} [NeZero n] (w : Fin n → ℂ)
    {z : ℂ} (hz : z ∉ polygonLocus w) :
    ∃ m : ℤ, polygonalWinding w z = (m : ℝ) * (2 * Real.pi) := by
  let c : Fin n → ℂ := fun i => (w (i + 1) - z) / (w i - z)
  have hne : ∀ i : Fin n, w i - z ≠ 0 := vertex_sub_ne_zero_of_notMem_polygonLocus hz
  have hprod_c : ∏ i : Fin n, c i = 1 :=
    prod_div_succ_eq_one (fun i => w i - z) hne
  have hprod_norm : ∏ i : Fin n, ‖c i‖ = 1 := by
    have hnorm_eq : (fun i => ‖c i‖) = fun i => ‖w (i + 1) - z‖ / ‖w i - z‖ := by
      ext i
      exact norm_div _ _
    rw [hnorm_eq]
    exact prod_div_succ_eq_one (fun i => ‖w i - z‖) fun i => norm_ne_zero_iff.mpr (hne i)
  have hpolar :
      (∏ i : Fin n, (‖c i‖ : ℂ)) *
        (∏ i : Fin n, Complex.exp ((Complex.arg (c i) : ℂ) * Complex.I)) =
      ∏ i : Fin n, c i := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    exact Complex.norm_mul_exp_arg_mul_I (c i)
  have hexp : Complex.exp ((polygonalWinding w z : ℂ) * Complex.I) = 1 := by
    have h1 : (∏ i : Fin n, (‖c i‖ : ℂ)) = 1 := by
      rw [← Complex.ofReal_prod, hprod_norm, Complex.ofReal_one]
    have h2 :
        (∏ i : Fin n, Complex.exp ((Complex.arg (c i) : ℂ) * Complex.I)) =
          Complex.exp ((polygonalWinding w z : ℂ) * Complex.I) := by
      rw [← Complex.exp_sum, ← Finset.sum_mul, ← Complex.ofReal_sum, polygonalWinding_def]
    rw [h1, one_mul, h2, hprod_c] at hpolar
    exact hpolar
  rcases Complex.exp_eq_one_iff.mp hexp with ⟨m, hm⟩
  refine ⟨m, Complex.ofReal_injective ?_⟩
  apply mul_right_cancel₀ Complex.I_ne_zero
  calc
    (polygonalWinding w z : ℂ) * Complex.I = (m : ℂ) * (2 * Real.pi * Complex.I) := hm
    _ = (((m : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I := by push_cast; ring

private lemma continuousAt_finset_sum_aux {ι : Type*} (s : Finset ι) (f : ι → ℂ → ℝ) (z : ℂ)
    (hf : ∀ i ∈ s, ContinuousAt (f i) z) :
    ContinuousAt (fun ζ => ∑ i ∈ s, f i ζ) z := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa using (continuousAt_const (y := (0 : ℝ)))
  | @insert a s ha ih =>
    have hsum : (fun ζ => ∑ i ∈ insert a s, f i ζ) = fun ζ => f a ζ + ∑ i ∈ s, f i ζ := by
      ext ζ
      exact Finset.sum_insert ha
    rw [hsum]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma continuousAt_arg_edge {a b z : ℂ} (hz : z ∉ segment ℝ a b) :
    ContinuousAt (fun ζ : ℂ => Complex.arg ((b - ζ) / (a - ζ))) z := by
  have haz : a - z ≠ 0 := by
    intro h
    exact hz ((sub_eq_zero.mp h).symm ▸ left_mem_segment ℝ a b)
  have hdiv : ContinuousAt (fun ζ : ℂ => (b - ζ) / (a - ζ)) z :=
    (continuousAt_const.sub continuousAt_id).div (continuousAt_const.sub continuousAt_id) haz
  have harg : ContinuousAt Complex.arg ((b - z) / (a - z)) :=
    Complex.continuousAt_arg (div_sub_mem_slitPlane_of_notMem_segment hz)
  exact ContinuousAt.comp (g := Complex.arg) (f := fun ζ : ℂ => (b - ζ) / (a - ζ)) harg hdiv

/-- The polygonal winding number is continuous on the complement of `polygonLocus w`. -/
theorem continuousOn_polygonalWinding {n : ℕ} [NeZero n] (w : Fin n → ℂ) :
    ContinuousOn (polygonalWinding w) (polygonLocus w)ᶜ := by
  intro z hz
  refine ContinuousAt.continuousWithinAt ?_
  have hfun : polygonalWinding w =
      fun ζ => ∑ i : Fin n, Complex.arg ((w (i + 1) - ζ) / (w i - ζ)) := by
    ext ζ
    exact polygonalWinding_def w ζ
  rw [hfun]
  refine continuousAt_finset_sum_aux Finset.univ _ z fun i _ => continuousAt_arg_edge ?_
  intro hmem
  exact hz (mem_polygonLocus_iff w |>.mpr ⟨i, hmem⟩)

/-- The polygonal winding number is constant along any continuous path that avoids
`polygonLocus w`. -/
theorem polygonalWinding_eq_of_path {n : ℕ} [NeZero n] (w : Fin n → ℂ) {z₁ z₂ : ℂ}
    (γ : Path z₁ z₂) (hγ : ∀ t, γ t ∉ polygonLocus w) :
    polygonalWinding w z₁ = polygonalWinding w z₂ := by
  let f : unitInterval → ℝ := fun t => polygonalWinding w (γ t) / (2 * Real.pi)
  have hf_cont : Continuous f := by
    have hcomp : Continuous (fun t : unitInterval => polygonalWinding w (γ t)) :=
      (continuousOn_polygonalWinding w).comp_continuous γ.continuous hγ
    exact hcomp.div_const (2 * Real.pi)
  have hf_int : ∀ t : unitInterval, ∃ m : ℤ, f t = (m : ℝ) := by
    intro t
    rcases exists_int_mul_two_pi_eq_polygonalWinding w (hγ t) with ⟨m, hm⟩
    refine ⟨m, ?_⟩
    simp only [f, hm]
    have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
    exact mul_div_cancel_right₀ (m : ℝ) hpi
  let g : unitInterval → ℤ := fun t => Classical.choose (hf_int t)
  have hg_spec : ∀ t : unitInterval, f t = (g t : ℝ) := fun t => Classical.choose_spec (hf_int t)
  have hg_cont : Continuous g := by
    rw [continuous_discrete_rng]
    intro m
    have hpre : g ⁻¹' {m} = f ⁻¹' Metric.ball (m : ℝ) (1 / 2) := by
      ext t
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Metric.mem_ball, Real.dist_eq, hg_spec t]
      constructor
      · intro h
        rw [h, sub_self, abs_zero]
        norm_num
      · intro h
        rcases abs_lt.mp h with ⟨hlo, hhi⟩
        have hlt1 : g t - m < (1 : ℤ) := by
          apply Int.cast_lt (R := ℝ) |>.mp
          push_cast
          linarith
        have hgt1 : (-1 : ℤ) < g t - m := by
          apply Int.cast_lt (R := ℝ) |>.mp
          push_cast
          linarith
        omega
    rw [hpre]
    exact Metric.isOpen_ball.preimage hf_cont
  have hg_eq : g 0 = g 1 := (isPreconnected_range hg_cont).subsingleton (Set.mem_range_self 0) (Set.mem_range_self 1)
  have hf_eq : f 0 = f 1 := by rw [hg_spec 0, hg_spec 1, hg_eq]
  have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  have hwind : polygonalWinding w (γ 0) = polygonalWinding w (γ 1) := by
    dsimp only [f] at hf_eq
    simpa only [div_mul_cancel₀ _ hpi] using congrArg (fun z => z * (2 * Real.pi)) hf_eq
  simpa using hwind

private lemma midpoint_normal_notMem_segment {a b : ℂ} (hne : a ≠ b) {s : ℝ} (hs : s ≠ 0) :
    (a + b) / 2 + (s : ℂ) * Complex.I * ((b - a) / (‖b - a‖ : ℂ)) ∉ segment ℝ a b := by
  intro hmem
  rcases hmem with ⟨x, y, _, _, hxy, hcomb⟩
  have hd : b - a ≠ 0 := sub_ne_zero.mpr hne.symm
  have hL : (‖b - a‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hd)
  set u : ℂ := (b - a) / (‖b - a‖ : ℂ)
  have hu : u ≠ 0 := div_ne_zero hd hL
  have hmid_diff :
      (x • a + y • b) - (a + b) / 2 = (((y - x) * (‖b - a‖ / 2) : ℝ) : ℂ) * u := by
    simp only [Complex.real_smul, u]
    have hxyC : (x : ℂ) + (y : ℂ) = 1 := by exact_mod_cast hxy
    have hyC : (y : ℂ) = 1 - (x : ℂ) := by linear_combination hxyC
    push_cast
    rw [hyC]
    field_simp [hL]
    ring
  have hdiff : (x • a + y • b) - (a + b) / 2 = (s : ℂ) * Complex.I * u := by
    rw [hcomb]
    ring
  have heq : (((y - x) * (‖b - a‖ / 2) : ℝ) : ℂ) = (s : ℂ) * Complex.I :=
    mul_right_cancel₀ hu (hmid_diff.symm.trans hdiff)
  have him := congr_arg Complex.im heq
  simp at him
  exact hs him.symm

private lemma pi_div_two_lt_arg_of_re_neg_im_pos {c : ℂ} (hre : c.re < 0) (him : 0 < c.im) :
    Real.pi / 2 < Complex.arg c := by
  have hc : c ≠ 0 := fun h => by simp [h] at him
  have hnorm : 0 < ‖c‖ := norm_pos_iff.mpr hc
  have hcos_neg : Real.cos (Complex.arg c) < 0 := by
    rw [Complex.cos_arg hc]
    exact div_neg_of_neg_of_pos hre hnorm
  have harg_nonneg : 0 ≤ Complex.arg c :=
    not_lt.mp fun h => not_lt.mpr him.le (Complex.arg_neg_iff.mp h)
  by_contra hle
  push Not at hle
  have hcos_nonneg : 0 ≤ Real.cos (Complex.arg c) :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hle⟩
  linarith

private lemma arg_lt_neg_pi_div_two_of_re_neg_im_neg {c : ℂ} (hre : c.re < 0) (him : c.im < 0) :
    Complex.arg c < -(Real.pi / 2) := by
  have hc : c ≠ 0 := fun h => by simp [h] at him
  have hnorm : 0 < ‖c‖ := norm_pos_iff.mpr hc
  have hcos_neg : Real.cos (Complex.arg c) < 0 := by
    rw [Complex.cos_arg hc]
    exact div_neg_of_neg_of_pos hre hnorm
  have harg_neg : Complex.arg c < 0 := Complex.arg_neg_iff.mpr him
  by_contra hle
  push Not at hle
  have hcos_nonneg : 0 ≤ Real.cos (Complex.arg c) :=
    Real.cos_nonneg_of_mem_Icc ⟨hle, by linarith [Real.pi_pos]⟩
  linarith

private lemma edge_ratio_midpoint_normal {a b : ℂ} (hne : a ≠ b) (s : ℝ) :
    let m := (a + b) / 2
    let u := (b - a) / (‖b - a‖ : ℂ)
    let r := ‖b - a‖ / 2
    let z := m + (s : ℂ) * Complex.I * u
    (b - z) / (a - z) =
      (((s ^ 2 - r ^ 2) / (r ^ 2 + s ^ 2) : ℝ) : ℂ) +
        (((2 * r * s) / (r ^ 2 + s ^ 2) : ℝ) : ℂ) * Complex.I := by
  intro m u r z
  have hd : b - a ≠ 0 := sub_ne_zero.mpr hne.symm
  have hL_pos : 0 < ‖b - a‖ := norm_pos_iff.mpr hd
  have hr_pos : 0 < r := half_pos hL_pos
  have hL : (‖b - a‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hL_pos)
  have hu : u ≠ 0 := div_ne_zero hd hL
  have hden_pos : 0 < r ^ 2 + s ^ 2 := by positivity
  have hden_ne : (r ^ 2 + s ^ 2 : ℝ) ≠ 0 := ne_of_gt hden_pos
  have hdenC : (r : ℂ) ^ 2 + (s : ℂ) ^ 2 ≠ 0 := by exact_mod_cast hden_ne
  have hnum : b - z = ((r : ℂ) - (s : ℂ) * Complex.I) * u := by
    simp only [z, m, u, r]
    push_cast
    field_simp [hL]
    ring
  have hden : a - z = (-(r : ℂ) - (s : ℂ) * Complex.I) * u := by
    simp only [z, m, u, r]
    push_cast
    field_simp [hL]
    ring
  have hqden_ne : (-(r : ℂ) - (s : ℂ) * Complex.I) ≠ 0 := by
    intro h
    have hre := congr_arg Complex.re h
    simp at hre
    linarith
  rw [hnum, hden, mul_div_mul_right _ _ hu]
  rw [div_eq_iff hqden_ne]
  push_cast
  field_simp [hdenC]
  ring_nf
  simp [Complex.I_sq]
  ring

/-- Edge-midpoint Jordan separation for polygons: if the midpoint of a nondegenerate edge `i₀`
does not lie on any other edge of `w`, then for all sufficiently small `ε > 0`, the two points
displaced by `± ε` along the unit normal at the midpoint both avoid `polygonLocus w` and have
distinct polygonal winding numbers. -/
theorem exists_pos_polygonalWinding_ne_across_edge {n : ℕ} [NeZero n] (w : Fin n → ℂ)
    (i₀ : Fin n) (hne : w i₀ ≠ w (i₀ + 1))
    (hmid : ∀ i : Fin n, i ≠ i₀ →
      (w i₀ + w (i₀ + 1)) / 2 ∉ segment ℝ (w i) (w (i + 1))) :
    ∃ δ > 0, ∀ ε : ℝ, 0 < ε → ε < δ →
      let m := (w i₀ + w (i₀ + 1)) / 2
      let u := (w (i₀ + 1) - w i₀) / (‖w (i₀ + 1) - w i₀‖ : ℂ)
      let zPos := m + (ε : ℂ) * Complex.I * u
      let zNeg := m - (ε : ℂ) * Complex.I * u
      zPos ∉ polygonLocus w ∧ zNeg ∉ polygonLocus w ∧
        polygonalWinding w zPos ≠ polygonalWinding w zNeg := by
  set m : ℂ := (w i₀ + w (i₀ + 1)) / 2
  set d : ℂ := w (i₀ + 1) - w i₀
  have hd : d ≠ 0 := sub_ne_zero.mpr hne.symm
  have hL_pos : 0 < ‖d‖ := norm_pos_iff.mpr hd
  set u : ℂ := d / (‖d‖ : ℂ)
  have hu_norm : ‖u‖ = 1 := by
    simp only [u, norm_div, Complex.norm_real, Real.norm_of_nonneg hL_pos.le]
    exact div_self (ne_of_gt hL_pos)
  set r : ℝ := ‖d‖ / 2
  have hr_pos : 0 < r := half_pos hL_pos
  set otherEdges : Set ℂ := ⋃ i ∈ Finset.univ.erase i₀, segment ℝ (w i) (w (i + 1))
  have hother_closed : IsClosed otherEdges :=
    (Finset.finite_toSet (Finset.univ.erase i₀)).isClosed_biUnion fun i _ => by
      have hcomp : IsCompact (segment ℝ (w i) (w (i + 1))) := by
        rw [segment_eq_image]
        exact isCompact_Icc.image (by fun_prop)
      exact hcomp.isClosed
  have hm_notMem_other : m ∉ otherEdges := by
    simp only [otherEdges, Set.mem_iUnion, Finset.mem_erase, Finset.mem_univ, and_true]
    rintro ⟨i, hi, hmem⟩
    exact hmid i hi hmem
  rcases Metric.isOpen_iff.mp hother_closed.isOpen_compl m hm_notMem_other with ⟨r₁, hr₁_pos, hr₁⟩
  let g : ℂ → ℝ :=
    fun ζ => ∑ i ∈ Finset.univ.erase i₀, Complex.arg ((w (i + 1) - ζ) / (w i - ζ))
  have hg_cont : ContinuousAt g m :=
    continuousAt_finset_sum_aux (Finset.univ.erase i₀) _ m fun i hi =>
      continuousAt_arg_edge (hmid i (Finset.mem_erase.mp hi).1)
  rcases Metric.continuousAt_iff.mp hg_cont (Real.pi / 4) (by positivity) with ⟨r₂, hr₂_pos, hr₂⟩
  refine ⟨min (min r₁ r₂) r, lt_min (lt_min hr₁_pos hr₂_pos) hr_pos, fun ε hε_pos hε_lt => ?_⟩
  have hε_r₁ : ε < r₁ := lt_of_lt_of_le hε_lt (le_trans (min_le_left _ _) (min_le_left _ _))
  have hε_r₂ : ε < r₂ := lt_of_lt_of_le hε_lt (le_trans (min_le_left _ _) (min_le_right _ _))
  have hε_r : ε < r := lt_of_lt_of_le hε_lt (min_le_right _ _)
  dsimp only
  set zPos : ℂ := m + (ε : ℂ) * Complex.I * u
  set zNeg : ℂ := m - (ε : ℂ) * Complex.I * u
  have hzNeg_eq : zNeg = m + ((-ε : ℝ) : ℂ) * Complex.I * u := by
    simp only [zNeg, Complex.ofReal_neg]
    ring
  have hdist_pos : dist zPos m = ε := by
    rw [dist_eq_norm]
    have hsub : zPos - m = (ε : ℂ) * Complex.I * u := by simp [zPos]
    rw [hsub, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hε_pos.le,
      Complex.norm_I, hu_norm, mul_one, mul_one]
  have hdist_neg : dist zNeg m = ε := by
    rw [dist_eq_norm]
    have hsub : zNeg - m = -((ε : ℂ) * Complex.I * u) := by simp [zNeg]
    rw [hsub, norm_neg, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hε_pos.le,
      Complex.norm_I, hu_norm, mul_one, mul_one]
  have hzPos_notMem : zPos ∉ polygonLocus w := by
    rw [mem_polygonLocus_iff]
    rintro ⟨i, hi⟩
    by_cases h : i = i₀
    · subst h
      exact midpoint_normal_notMem_segment hne (ne_of_gt hε_pos) hi
    · have hball : zPos ∈ Metric.ball m r₁ := by
        rw [Metric.mem_ball, hdist_pos]
        exact hε_r₁
      have hnot : zPos ∉ otherEdges := hr₁ hball
      exact hnot (Set.mem_biUnion (Finset.mem_erase.mpr ⟨h, Finset.mem_univ i⟩) hi)
  have hzNeg_notMem : zNeg ∉ polygonLocus w := by
    rw [mem_polygonLocus_iff]
    rintro ⟨i, hi⟩
    by_cases h : i = i₀
    · subst h
      rw [hzNeg_eq] at hi
      exact midpoint_normal_notMem_segment hne (neg_ne_zero.mpr (ne_of_gt hε_pos)) hi
    · have hball : zNeg ∈ Metric.ball m r₁ := by
        rw [Metric.mem_ball, hdist_neg]
        exact hε_r₁
      have hnot : zNeg ∉ otherEdges := hr₁ hball
      exact hnot (Set.mem_biUnion (Finset.mem_erase.mpr ⟨h, Finset.mem_univ i⟩) hi)
  refine ⟨hzPos_notMem, hzNeg_notMem, ?_⟩
  have hsplit : ∀ ζ : ℂ,
      polygonalWinding w ζ = Complex.arg ((w (i₀ + 1) - ζ) / (w i₀ - ζ)) + g ζ := by
    intro ζ
    rw [polygonalWinding_def]
    exact (Finset.add_sum_erase Finset.univ
      (fun i => Complex.arg ((w (i + 1) - ζ) / (w i - ζ))) (Finset.mem_univ i₀)).symm
  have hratio_pos := edge_ratio_midpoint_normal hne ε
  have hratio_neg := edge_ratio_midpoint_normal hne (-ε)
  have hden_pos : 0 < r ^ 2 + ε ^ 2 := by positivity
  have hsq_neg : ε ^ 2 - r ^ 2 < 0 := by nlinarith
  have harg_pos : Real.pi / 2 < Complex.arg ((w (i₀ + 1) - zPos) / (w i₀ - zPos)) := by
    apply pi_div_two_lt_arg_of_re_neg_im_pos
    · rw [show (w (i₀ + 1) - zPos) / (w i₀ - zPos) = _ from hratio_pos]
      simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
        add_zero]
      exact div_neg_of_neg_of_pos hsq_neg hden_pos
    · rw [show (w (i₀ + 1) - zPos) / (w i₀ - zPos) = _ from hratio_pos]
      simp only [add_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one, I_re, mul_zero, add_zero,
        zero_add]
      exact div_pos (by positivity) hden_pos
  have harg_neg : Complex.arg ((w (i₀ + 1) - zNeg) / (w i₀ - zNeg)) < -(Real.pi / 2) := by
    apply arg_lt_neg_pi_div_two_of_re_neg_im_neg
    · rw [hzNeg_eq, show (w (i₀ + 1) - (m + ((-ε : ℝ) : ℂ) * Complex.I * u)) /
        (w i₀ - (m + ((-ε : ℝ) : ℂ) * Complex.I * u)) = _ from hratio_neg]
      simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
        add_zero, neg_sq]
      exact div_neg_of_neg_of_pos hsq_neg hden_pos
    · rw [hzNeg_eq, show (w (i₀ + 1) - (m + ((-ε : ℝ) : ℂ) * Complex.I * u)) /
        (w i₀ - (m + ((-ε : ℝ) : ℂ) * Complex.I * u)) = _ from hratio_neg]
      simp only [add_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one, I_re, mul_zero, add_zero,
        zero_add, neg_sq]
      exact div_neg_of_neg_of_pos (by nlinarith) hden_pos
  have hg_pos : |g zPos - g m| < Real.pi / 4 := by
    simpa [Real.dist_eq] using hr₂ (by rw [hdist_pos]; exact hε_r₂)
  have hg_neg : |g zNeg - g m| < Real.pi / 4 := by
    simpa [Real.dist_eq] using hr₂ (by rw [hdist_neg]; exact hε_r₂)
  have hg_diff : |g zPos - g zNeg| < Real.pi / 2 := by
    have htri : |g zPos - g zNeg| ≤ |g zPos - g m| + |g zNeg - g m| := by
      have h1 : g zPos - g zNeg = (g zPos - g m) - (g zNeg - g m) := by ring
      rw [h1]
      exact abs_sub _ _
    linarith
  have hgt : Real.pi / 2 < polygonalWinding w zPos - polygonalWinding w zNeg := by
    rw [hsplit zPos, hsplit zNeg]
    have hlow : -(Real.pi / 2) < g zPos - g zNeg := (abs_lt.mp hg_diff).1
    linarith
  have hpi_pos : (0 : ℝ) < Real.pi / 2 := by positivity
  linarith


end Complex
end
end Unit55

section Unit56
-- PlaneEuler433.StraightLineEuler
/- Adapted for Lean 4.33.1 from formal-papers/PaperLib/Combinatorics/PlanarIncidence/StraightLineEuler.lean lines 1–815 (Apache-2.0). Trimmed unrelated results, redirected imports and switched to non-module layout. -/








/-!
# Euler's Formula for Straight-Line Planar Rotation Schemes

This module proves under standard Lean axioms that the canonical counterclockwise angular
`RotationScheme` (`SimpleGraph.geomCCWRotationScheme`) induced by any straight-line planar
drawing of a finite simple graph in `ℂ` is a genus-0 planar map
(`SimpleGraph.RotationScheme.IsPlanarMap`).

The proof proceeds by strong induction on the number of edges: deleting a bridge preserves
planarity algebraically, while deleting a chord uses a simple cycle in the edge-deleted graph,
edge-midpoint polygonal winding separation (`Complex.exists_pos_polygonalWinding_ne_across_edge`),
and compactly separated ε-offset facial paths to prove that the two darts of the deleted chord
belong to distinct facial cycles.

## Main results

* `SimpleGraph.isPlanarMap_geomCCWRotationScheme`: every straight-line planar drawing of a finite
  graph induces a genus-0 planar map.
-/

universe u

namespace SimpleGraph

section

private lemma finite_dart_u56 {V : Type u} [Finite V] (G : SimpleGraph V) : Finite G.Dart :=
  Finite.of_injective (fun d : G.Dart ↦ d.toProd)
    (fun d₁ d₂ h ↦ by cases d₁; cases d₂; cases h; rfl)

private lemma pos_sub_ne_zero_u56 {V : Type u} {G : SimpleGraph V} {pos : V → ℂ}
    (hP : G.IsStraightLinePlanarDrawing pos) {u v : V} (huv : G.Adj u v) :
    pos v - pos u ≠ 0 :=
  sub_ne_zero.mpr (fun h ↦ huv.ne (((isStraightLinePlanarDrawing_iff G pos).mp hP).1 h).symm)

private noncomputable def dartArg_u56 {V : Type u} {G : SimpleGraph V}
    (pos : V → ℂ) (d : G.Dart) : ℝ :=
  Complex.arg (pos d.snd - pos d.fst)

/-! ### Offset facial paths and Euler's formula -/

private noncomputable def unitVec {V : Type u} {G : SimpleGraph V}
    (pos : V → ℂ) (d : G.Dart) : ℂ :=
  (pos d.snd - pos d.fst) / (‖pos d.snd - pos d.fst‖ : ℂ)

private lemma norm_unitVec {V : Type u} {G : SimpleGraph V} {pos : V → ℂ}
    (hP : G.IsStraightLinePlanarDrawing pos) (d : G.Dart) :
    ‖unitVec pos d‖ = 1 := by
  have hne : pos d.snd - pos d.fst ≠ 0 := pos_sub_ne_zero_u56 hP d.adj
  have hpos : 0 < ‖pos d.snd - pos d.fst‖ := norm_pos_iff.mpr hne
  simp only [unitVec, norm_div, Complex.norm_real, Real.norm_of_nonneg hpos.le]
  exact div_self hpos.ne'

private lemma unitVec_symm {V : Type u} {G : SimpleGraph V}
    (pos : V → ℂ) (d : G.Dart) :
    unitVec pos d.symm = -unitVec pos d := by
  change (pos d.fst - pos d.snd) / (‖pos d.fst - pos d.snd‖ : ℂ) = -unitVec pos d
  simp only [unitVec]
  rw [show pos d.fst - pos d.snd = -(pos d.snd - pos d.fst) by ring, norm_neg, neg_div]

private lemma arg_unitVec {V : Type u} {G : SimpleGraph V} {pos : V → ℂ}
    (hP : G.IsStraightLinePlanarDrawing pos) (d : G.Dart) :
    Complex.arg (unitVec pos d) = dartArg_u56 pos d := by
  have hpos : 0 < ‖pos d.snd - pos d.fst‖ := norm_pos_iff.mpr (pos_sub_ne_zero_u56 hP d.adj)
  have hrew : unitVec pos d = ((‖pos d.snd - pos d.fst‖⁻¹ : ℝ) : ℂ) * (pos d.snd - pos d.fst) := by
    simp only [unitVec, Complex.ofReal_inv, div_eq_inv_mul]
  rw [hrew, Complex.arg_real_mul _ (inv_pos.mpr hpos)]
  rfl

private lemma exp_arg_unitVec {V : Type u} {G : SimpleGraph V} {pos : V → ℂ}
    (hP : G.IsStraightLinePlanarDrawing pos) (d : G.Dart) :
    Complex.exp ((dartArg_u56 pos d : ℂ) * Complex.I) = unitVec pos d := by
  have h := Complex.norm_mul_exp_arg_mul_I (unitVec pos d)
  rw [norm_unitVec hP d, arg_unitVec hP d] at h
  simpa using h

private noncomputable def graphLocus {V : Type u} (G : SimpleGraph V) (pos : V → ℂ) : Set ℂ :=
  Set.range pos ∪ ⋃ (d : G.Dart), segment ℝ (pos d.fst) (pos d.snd)

private noncomputable def rightMid {V : Type u} {G : SimpleGraph V}
    (pos : V → ℂ) (ε : ℝ) (d : G.Dart) : ℂ :=
  (pos d.fst + pos d.snd) / 2 - (ε : ℂ) * Complex.I * unitVec pos d

private lemma isCompact_segment_complex (a b : ℂ) : IsCompact (segment ℝ a b) := by
  rw [segment_eq_image]
  exact isCompact_Icc.image (by fun_prop)

private lemma mem_segment_iff_openSegment_or_endpt {a b z : ℂ} :
    z ∈ segment ℝ a b ↔ z ∈ openSegment ℝ a b ∨ z = a ∨ z = b := by
  constructor
  · rintro ⟨s, t, hs, ht, hst, rfl⟩
    rcases eq_or_lt_of_le hs with rfl | hs'
    · right; right; simp [show t = 1 by linarith]
    · rcases eq_or_lt_of_le ht with rfl | ht'
      · right; left; simp [show s = 1 by linarith]
      · exact Or.inl ⟨s, t, hs', ht', hst, rfl⟩
  · rintro (h | h | h)
    · exact openSegment_subset_segment ℝ a b h
    · rw [h]; exact left_mem_segment ℝ a b
    · rw [h]; exact right_mem_segment ℝ a b

private lemma exists_pos_forall_of_finite {ι : Type*} [Finite ι] {P : ι → ℝ → Prop}
    (hmono : ∀ i {a b : ℝ}, 0 < a → a ≤ b → P i b → P i a)
    (hex : ∀ i, ∃ δ > 0, P i δ) :
    ∃ δ > 0, ∀ i, P i δ := by
  classical
  let _ : Fintype ι := Fintype.ofFinite ι
  by_cases hne : (Finset.univ : Finset ι).Nonempty
  · set δ : ℝ := Finset.univ.inf' hne (fun i ↦ (hex i).choose)
    have hδ_pos : 0 < δ := (Finset.lt_inf'_iff hne).mpr (fun i _ ↦ (hex i).choose_spec.1)
    refine ⟨δ, hδ_pos, fun i ↦ hmono i hδ_pos (Finset.inf'_le _ (Finset.mem_univ i))
      (hex i).choose_spec.2⟩
  · refine ⟨1, one_pos, fun i ↦ (hne ⟨i, Finset.mem_univ i⟩).elim⟩

private lemma notMem_segment_of_not_endpt {V : Type u} {G : SimpleGraph V} {pos : V → ℂ}
    (hP : G.IsStraightLinePlanarDrawing pos) {v : V} {e : G.Dart}
    (hv1 : v ≠ e.fst) (hv2 : v ≠ e.snd) :
    pos v ∉ segment ℝ (pos e.fst) (pos e.snd) := by
  intro hmem
  rcases mem_segment_iff_openSegment_or_endpt.mp hmem with hopen | (h1 | h2)
  · exact ((isStraightLinePlanarDrawing_iff _ _).mp hP).2.1 e.adj v hopen
  · exact hv1 (((isStraightLinePlanarDrawing_iff _ _).mp hP).1 h1)
  · exact hv2 (((isStraightLinePlanarDrawing_iff _ _).mp hP).1 h2)

private lemma segment_eq_of_dart_edge_eq {V : Type u} {G : SimpleGraph V} {pos : V → ℂ}
    {d e : G.Dart} (h : e.edge = d.edge) :
    segment ℝ (pos e.fst) (pos e.snd) = segment ℝ (pos d.fst) (pos d.snd) := by
  rcases (dart_edge_eq_iff e d).mp h with rfl | rfl
  · rfl
  · exact (segment_symm ℝ (pos d.fst) (pos d.snd)).symm

private lemma trimmed_subset_openSegment {V : Type u} {G : SimpleGraph V} {pos : V → ℂ}
    {r : ℝ} (hr : 0 < r) {d : G.Dart} (hrL : 4 * r < ‖pos d.snd - pos d.fst‖) :
    segment ℝ (pos d.fst + (r : ℂ) * unitVec pos d) (pos d.snd - (r : ℂ) * unitVec pos d) ⊆
      openSegment ℝ (pos d.fst) (pos d.snd) := by
  set L : ℝ := ‖pos d.snd - pos d.fst‖
  have hL : 0 < L := by linarith
  have hLc : (L : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hL.ne'
  set α : ℝ := r / L
  have hα0 : 0 < α := div_pos hr hL
  have hα1 : α < 1 / 4 := by rw [div_lt_iff₀ hL]; linarith
  intro z hz
  obtain ⟨s, t, hs, ht, hst, rfl⟩ := hz
  set τ : ℝ := s * α + t * (1 - α)
  have hτ0 : 0 < τ := by nlinarith
  have hτ1 : τ < 1 := by nlinarith
  refine ⟨1 - τ, τ, sub_pos.mpr hτ1, hτ0, by ring, ?_⟩
  have hru : (r : ℂ) * unitVec pos d = (α : ℂ) * (pos d.snd - pos d.fst) := by
    change (r : ℂ) * ((pos d.snd - pos d.fst) / (L : ℂ)) =
      ((r / L : ℝ) : ℂ) * (pos d.snd - pos d.fst)
    rw [Complex.ofReal_div]
    field_simp [hLc]
  simp only [Complex.real_smul, hru, τ]
  push_cast
  have hsc : (s : ℂ) = 1 - (t : ℂ) := by
    have hstc : (s : ℂ) + (t : ℂ) = 1 := by exact_mod_cast hst
    linear_combination hstc
  rw [hsc]
  ring

private lemma im_sub_mul_conj_unitVec_of_mem_segment {a b z : ℂ}
    (hz : z ∈ segment ℝ a b) :
    ((z - a) * starRingEnd ℂ ((b - a) / (‖b - a‖ : ℂ))).im = 0 := by
  obtain ⟨s, t, _, _, hst, rfl⟩ := hz
  have hza : s • a + t • b - a = (t : ℂ) * (b - a) := by
    simp only [Complex.real_smul]
    have hstc : (s : ℂ) + (t : ℂ) = 1 := by exact_mod_cast hst
    linear_combination a * hstc
  rw [hza, map_div₀, Complex.conj_ofReal, mul_div_assoc', mul_assoc, Complex.mul_conj]
  have hprod : (t : ℂ) * (Complex.normSq (b - a) : ℂ) / (‖b - a‖ : ℂ) =
      ((t * Complex.normSq (b - a) / ‖b - a‖ : ℝ) : ℂ) := by push_cast; ring
  rw [hprod, Complex.ofReal_im]

private lemma norm_mul_exp_arctan_mul_I {r ε : ℝ} (hr : 0 < r) :
    ((Real.sqrt (r ^ 2 + ε ^ 2) : ℝ) : ℂ) *
        Complex.exp ((Real.arctan (ε / r) : ℂ) * Complex.I) =
      (r : ℂ) + (ε : ℂ) * Complex.I := by
  have hsq_pos : 0 < 1 + (ε / r) ^ 2 := by positivity
  have hsqrt : Real.sqrt (r ^ 2 + ε ^ 2) = r * Real.sqrt (1 + (ε / r) ^ 2) := by
    calc
      Real.sqrt (r ^ 2 + ε ^ 2) = Real.sqrt (r ^ 2 * (1 + (ε / r) ^ 2)) := by
        congr 1; field_simp [hr.ne']
      _ = Real.sqrt (r ^ 2) * Real.sqrt (1 + (ε / r) ^ 2) := Real.sqrt_mul (sq_nonneg r) _
      _ = r * Real.sqrt (1 + (ε / r) ^ 2) := by rw [Real.sqrt_sq hr.le]
  have hsne : Real.sqrt (1 + (ε / r) ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hsq_pos).ne'
  rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    Real.cos_arctan, Real.sin_arctan, hsqrt]
  apply Complex.ext
  · simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.add_re,
      Complex.I_re, Complex.I_im, mul_zero, mul_one, sub_zero, zero_mul, add_zero]
    field_simp [hsne]
  · simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.add_im,
      Complex.I_re, Complex.I_im, mul_zero, mul_one, zero_mul, add_zero, zero_add]
    field_simp [hsne, hr.ne']

private lemma exists_geom_sep_radius {V : Type u} [Finite V]
    {G : SimpleGraph V} {pos : V → ℂ} (hP : G.IsStraightLinePlanarDrawing pos) :
    ∃ r > 0,
      (∀ d : G.Dart, 4 * r < ‖pos d.snd - pos d.fst‖) ∧
      (∀ u v : V, u ≠ v → 2 * r < ‖pos u - pos v‖) ∧
      (∀ v : V, ∀ e : G.Dart, v ≠ e.fst → v ≠ e.snd →
        ∀ z ∈ segment ℝ (pos e.fst) (pos e.snd), 2 * r < ‖z - pos v‖) := by
  have : Finite G.Dart := finite_dart_u56 G
  have hr_len : ∃ r₁ > 0, ∀ d : G.Dart, 4 * r₁ < ‖pos d.snd - pos d.fst‖ :=
    exists_pos_forall_of_finite (fun _ _ _ _ hle h ↦ by linarith) fun d ↦
      ⟨‖pos d.snd - pos d.fst‖ / 5,
        div_pos (norm_pos_iff.mpr (pos_sub_ne_zero_u56 hP d.adj)) (by norm_num),
        by linarith [norm_pos_iff.mpr (pos_sub_ne_zero_u56 hP d.adj)]⟩
  have hr_vert : ∃ r₂ > 0, ∀ p : V × V, p.1 ≠ p.2 → 2 * r₂ < ‖pos p.1 - pos p.2‖ :=
    exists_pos_forall_of_finite (fun _ _ _ _ hle h hne ↦ lt_of_le_of_lt (by linarith) (h hne))
      fun p ↦ by
        by_cases hne : p.1 ≠ p.2
        · have hpos : 0 < ‖pos p.1 - pos p.2‖ :=
            norm_pos_iff.mpr (sub_ne_zero.mpr (fun h ↦
              hne (((isStraightLinePlanarDrawing_iff _ _).mp hP).1 h)))
          exact ⟨‖pos p.1 - pos p.2‖ / 3, by linarith, fun _ ↦ by linarith⟩
        · exact ⟨1, one_pos, fun h ↦ absurd h hne⟩
  have hr_seg : ∃ r₃ > 0, ∀ p : V × G.Dart, p.1 ≠ p.2.fst → p.1 ≠ p.2.snd →
      ∀ z ∈ segment ℝ (pos p.2.fst) (pos p.2.snd), 2 * r₃ < ‖z - pos p.1‖ :=
    exists_pos_forall_of_finite
      (fun _ _ _ _ hle h h1 h2 z hz ↦ lt_of_le_of_lt (by linarith) (h h1 h2 z hz)) fun p ↦ by
        by_cases h : p.1 ≠ p.2.fst ∧ p.1 ≠ p.2.snd
        · have hnot : pos p.1 ∈ (segment ℝ (pos p.2.fst) (pos p.2.snd))ᶜ :=
            notMem_segment_of_not_endpt hP h.1 h.2
          have hopen : IsOpen (segment ℝ (pos p.2.fst) (pos p.2.snd))ᶜ :=
            (isCompact_segment_complex _ _).isClosed.isOpen_compl
          obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hopen (pos p.1) hnot
          refine ⟨δ / 3, by linarith, fun _ _ z hz ↦ ?_⟩
          have hge : δ ≤ Dist.dist z (pos p.1) := by
            by_contra hlt
            exact hball (Metric.mem_ball.mpr (lt_of_not_ge hlt)) hz
          rw [dist_eq_norm] at hge
          linarith
        · exact ⟨1, one_pos, fun h1 h2 ↦ (h ⟨h1, h2⟩).elim⟩
  obtain ⟨r₁, hr₁, hlen⟩ := hr_len
  obtain ⟨r₂, hr₂, hvert⟩ := hr_vert
  obtain ⟨r₃, hr₃, hseg⟩ := hr_seg
  refine ⟨min (min r₁ r₂) r₃, lt_min (lt_min hr₁ hr₂) hr₃, fun d ↦ ?_, fun u v hne ↦ ?_,
    fun v e h1 h2 z hz ↦ ?_⟩
  · linarith [min_le_left (min r₁ r₂) r₃, min_le_left r₁ r₂, hlen d]
  · linarith [min_le_left (min r₁ r₂) r₃, min_le_right r₁ r₂, hvert (u, v) hne]
  · linarith [min_le_right (min r₁ r₂) r₃, hseg (v, e) h1 h2 z hz]

private lemma exists_trimmed_off_graphLocus {V : Type u} [Finite V]
    {G : SimpleGraph V} {pos : V → ℂ} (hP : G.IsStraightLinePlanarDrawing pos)
    {r : ℝ} (hr : 0 < r) (hr_len : ∀ d : G.Dart, 4 * r < ‖pos d.snd - pos d.fst‖) :
    ∃ δ_trim > 0, ∀ {ε : ℝ}, 0 < ε → ε < δ_trim → ∀ d : G.Dart,
      ∀ p ∈ segment ℝ (pos d.fst + (r : ℂ) * unitVec pos d)
          (pos d.snd - (r : ℂ) * unitVec pos d),
        p - (ε : ℂ) * Complex.I * unitVec pos d ∉ graphLocus G pos := by
  have : Finite G.Dart := finite_dart_u56 G
  let T : G.Dart → Set ℂ := fun d ↦
    segment ℝ (pos d.fst + (r : ℂ) * unitVec pos d) (pos d.snd - (r : ℂ) * unitVec pos d)
  let Kother : G.Dart → Set ℂ := fun d ↦
    Set.range pos ∪ ⋃ (e : G.Dart) (_ : e.edge ≠ d.edge), segment ℝ (pos e.fst) (pos e.snd)
  have hδ_trim_ex : ∃ δ_trim > 0, ∀ d : G.Dart, Metric.thickening δ_trim (T d) ⊆ (Kother d)ᶜ :=
    exists_pos_forall_of_finite
      (fun d _ _ _ hle h z hz ↦ h (Metric.thickening_mono hle (T d) hz)) fun d ↦ by
        have hK_closed : IsClosed (Kother d) := by
          refine IsClosed.union (Set.finite_range pos).isClosed ?_
          exact isClosed_iUnion_of_finite fun e ↦
            isClosed_iUnion_of_finite fun _ ↦ (isCompact_segment_complex _ _).isClosed
        have hsub : T d ⊆ (Kother d)ᶜ := by
          intro z hz hmem
          have hz_open : z ∈ openSegment ℝ (pos d.fst) (pos d.snd) :=
            trimmed_subset_openSegment hr (hr_len d) hz
          rcases hmem with ⟨v, rfl⟩ | hbi
          · exact ((isStraightLinePlanarDrawing_iff _ _).mp hP).2.1 d.adj v hz_open
          · simp only [Set.mem_iUnion] at hbi
            obtain ⟨e, hene, hze⟩ := hbi
            rcases mem_segment_iff_openSegment_or_endpt.mp hze with hze_open | (rfl | rfl)
            · exact Set.disjoint_left.mp
                (((isStraightLinePlanarDrawing_iff _ _).mp hP).2.2 d.adj e.adj hene.symm)
                hz_open hze_open
            · exact ((isStraightLinePlanarDrawing_iff _ _).mp hP).2.1 d.adj e.fst hz_open
            · exact ((isStraightLinePlanarDrawing_iff _ _).mp hP).2.1 d.adj e.snd hz_open
        exact (isCompact_segment_complex _ _).exists_thickening_subset_open
          hK_closed.isOpen_compl hsub
  obtain ⟨δ_trim, hδ_trim, htrim_thick⟩ := hδ_trim_ex
  refine ⟨δ_trim, hδ_trim, fun {ε} hε hεδ d p hp hmem ↦ ?_⟩
  have hp_open : p ∈ openSegment ℝ (pos d.fst) (pos d.snd) :=
    trimmed_subset_openSegment hr (hr_len d) hp
  set z : ℂ := p - (ε : ℂ) * Complex.I * unitVec pos d
  have hdist : Dist.dist z p < δ_trim := by
    rw [dist_eq_norm]
    have hsub : z - p = -((ε : ℂ) * Complex.I * unitVec pos d) := by simp only [z]; ring
    rw [hsub, norm_neg, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hε.le,
      Complex.norm_I, norm_unitVec hP d, mul_one, mul_one]
    exact hεδ
  have hz_notK : z ∉ Kother d :=
    htrim_thick d (Metric.mem_thickening_iff.mpr ⟨p, hp, hdist⟩)
  rcases hmem with hv | hseg_u
  · exact hz_notK (Or.inl hv)
  · simp only [Set.mem_iUnion] at hseg_u
    obtain ⟨e, hze⟩ := hseg_u
    by_cases heq : e.edge = d.edge
    · rw [segment_eq_of_dart_edge_eq heq] at hze
      have him0 : ((z - pos d.fst) * starRingEnd ℂ (unitVec pos d)).im = 0 :=
        im_sub_mul_conj_unitVec_of_mem_segment hze
      have hp_seg : p ∈ segment ℝ (pos d.fst) (pos d.snd) :=
        openSegment_subset_segment _ _ _ hp_open
      have him_p : ((p - pos d.fst) * starRingEnd ℂ (unitVec pos d)).im = 0 :=
        im_sub_mul_conj_unitVec_of_mem_segment hp_seg
      have him_z : ((z - pos d.fst) * starRingEnd ℂ (unitVec pos d)).im = -ε := by
        have hexp : (z - pos d.fst) * starRingEnd ℂ (unitVec pos d) =
            (p - pos d.fst) * starRingEnd ℂ (unitVec pos d) -
              (ε : ℂ) * Complex.I * (unitVec pos d * starRingEnd ℂ (unitVec pos d)) := by
          simp only [z]; ring
        have huu : unitVec pos d * starRingEnd ℂ (unitVec pos d) = 1 := by
          rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_unitVec hP d]
          norm_num
        rw [hexp, huu, mul_one, Complex.sub_im, him_p, zero_sub, Complex.mul_im,
          Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
        ring
      linarith
    · exact hz_notK (Or.inr (Set.mem_iUnion.mpr ⟨e, Set.mem_iUnion.mpr ⟨heq, hze⟩⟩))

private lemma arc_point_notMem_graphLocus {V : Type u} [Finite V]
    {G : SimpleGraph V} {pos : V → ℂ} (hP : G.IsStraightLinePlanarDrawing pos)
    {r R₀ : ℝ} (hR₀_pos : 0 < R₀) (hR₀_lt : R₀ < 2 * r)
    (hr_vert : ∀ u v : V, u ≠ v → 2 * r < ‖pos u - pos v‖)
    (hr_seg : ∀ v : V, ∀ e : G.Dart, v ≠ e.fst → v ≠ e.snd →
      ∀ z ∈ segment ℝ (pos e.fst) (pos e.snd), 2 * r < ‖z - pos v‖)
    (d : G.Dart) {φ : ℝ}
    (hφ_lo : dartArg_u56 pos d.symm < φ)
    (hφ_hi : φ < dartArg_u56 pos d.symm +
      (if dartArg_u56 pos d.symm < dartArg_u56 pos ((geomCCWRotationScheme G pos hP).facePerm d)
       then dartArg_u56 pos ((geomCCWRotationScheme G pos hP).facePerm d) - dartArg_u56 pos d.symm
       else dartArg_u56 pos ((geomCCWRotationScheme G pos hP).facePerm d) + 2 * Real.pi -
         dartArg_u56 pos d.symm)) :
    pos d.snd + (R₀ : ℂ) * Complex.exp ((φ : ℂ) * Complex.I) ∉ graphLocus G pos := by
  set R := geomCCWRotationScheme G pos hP
  set d' : G.Dart := R.facePerm d
  set b : ℂ := pos d.snd
  set z : ℂ := b + (R₀ : ℂ) * Complex.exp ((φ : ℂ) * Complex.I)
  have hd'fst : d'.fst = d.snd := R.fst_facePerm d
  have hnorm_z : ‖z - b‖ = R₀ := by
    simp only [z, add_sub_cancel_left, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg hR₀_pos.le, Complex.norm_exp_ofReal_mul_I, mul_one]
  rintro (⟨v, hv⟩ | hseg_u)
  · by_cases hvb : v = d.snd
    · subst hvb
      have : ‖z - b‖ = 0 := by simp [← hv, b]
      linarith
    · have hlt := hr_vert v d.snd hvb
      rw [← hv] at hnorm_z
      linarith
  · simp only [Set.mem_iUnion] at hseg_u
    obtain ⟨e, hze⟩ := hseg_u
    by_cases hinc : d.snd = e.fst ∨ d.snd = e.snd
    · have hex_out : ∃ e' : G.Dart, e'.fst = d.snd ∧ z ∈ segment ℝ b (pos e'.snd) := by
        rcases hinc with h1 | h2
        · exact ⟨e, h1.symm, by simpa [b, h1] using hze⟩
        · exact ⟨e.symm, h2.symm, by rw [segment_symm] at hze; simpa [b, h2] using hze⟩
      obtain ⟨e', he'fst, hze'⟩ := hex_out
      obtain ⟨s, u, _, hu, hsu, hcomb⟩ := hze'
      have hu_pos : 0 < u := by
        refine lt_of_le_of_ne hu (fun hu0 ↦ ?_)
        have hs1 : s = 1 := by linarith
        have hzb : z = b := by rw [← hcomb, hs1, ← hu0]; simp
        rw [hzb, sub_self, norm_zero] at hnorm_z
        linarith
      have hzb_eq : z - b = ((u * ‖pos e'.snd - b‖ : ℝ) : ℂ) * unitVec pos e' := by
        have hL_pos : 0 < ‖pos e'.snd - pos e'.fst‖ :=
          norm_pos_iff.mpr (pos_sub_ne_zero_u56 hP e'.adj)
        have hLb : (‖pos e'.snd - b‖ : ℂ) ≠ 0 := by
          have : ‖pos e'.snd - b‖ = ‖pos e'.snd - pos e'.fst‖ := by simp [b, he'fst]
          rw [this]
          exact Complex.ofReal_ne_zero.mpr hL_pos.ne'
        have hsub : z - b = (u : ℂ) * (pos e'.snd - b) := by
          rw [← hcomb]
          simp only [Complex.real_smul]
          have hsuc : (s : ℂ) + (u : ℂ) = 1 := by exact_mod_cast hsu
          linear_combination b * hsuc
        rw [hsub, unitVec, he'fst]
        change (u : ℂ) * (pos e'.snd - b) =
          ((u * ‖pos e'.snd - b‖ : ℝ) : ℂ) * ((pos e'.snd - b) / (‖pos e'.snd - b‖ : ℂ))
        push_cast
        field_simp [hLb]
      have hnorm_u : u * ‖pos e'.snd - b‖ = R₀ := by
        have h1 := congrArg norm hzb_eq
        rw [hnorm_z, norm_mul, Complex.norm_real, norm_unitVec hP e', mul_one,
          Real.norm_of_nonneg (mul_nonneg hu_pos.le (norm_nonneg _))] at h1
        exact h1.symm
      have hexp_eq : Complex.exp ((φ : ℂ) * Complex.I) =
          Complex.exp ((dartArg_u56 pos e' : ℂ) * Complex.I) := by
        rw [exp_arg_unitVec hP e']
        have h1 : (R₀ : ℂ) * Complex.exp ((φ : ℂ) * Complex.I) = (R₀ : ℂ) * unitVec pos e' := by
          calc
            (R₀ : ℂ) * Complex.exp ((φ : ℂ) * Complex.I) = z - b := by simp only [z]; ring
            _ = ((u * ‖pos e'.snd - b‖ : ℝ) : ℂ) * unitVec pos e' := hzb_eq
            _ = (R₀ : ℂ) * unitVec pos e' := by rw [hnorm_u]
        exact mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hR₀_pos.ne') h1
      obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp hexp_eq
      have hφ_eq : φ = dartArg_u56 pos e' + (k : ℝ) * (2 * Real.pi) := by
        have hk' : ((φ - dartArg_u56 pos e' - (k : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I = 0 := by
          push_cast at hk ⊢
          linear_combination hk
        have hzero : φ - dartArg_u56 pos e' - (k : ℝ) * (2 * Real.pi) = 0 :=
          Complex.ofReal_eq_zero.mp ((mul_eq_zero.mp hk').resolve_right Complex.I_ne_zero)
        linarith
      set θ₁ : ℝ := dartArg_u56 pos d.symm
      set θ₂ : ℝ := dartArg_u56 pos d'
      set θe : ℝ := dartArg_u56 pos e'
      have hchar := geomCCWRotationScheme_rot_characterization G pos hP d.symm
      have hadj_e' : G.Adj d.symm.fst e'.snd := by simpa [he'fst] using e'.adj
      have harg_e' : Complex.arg (pos e'.snd - pos d.symm.fst) = θe := by
        simp [θe, dartArg_u56, he'fst]
      have harg_d' : Complex.arg (pos (R.rot d.symm).snd - pos d.symm.fst) = θ₂ := by
        change Complex.arg (pos d'.snd - pos d.snd) = dartArg_u56 pos d'
        simp [dartArg_u56, hd'fst]
      have hchar1 : θ₁ < θ₂ → ¬ (θ₁ < θe ∧ θe < θ₂) := fun hlt ↦ by
        have h := hchar.1 (by rwa [harg_d']) e'.snd hadj_e'
        rwa [harg_e', harg_d'] at h
      have hchar2 : θ₂ ≤ θ₁ → ¬ (θ₁ < θe ∨ θe < θ₂) := fun hle ↦ by
        have h := hchar.2 (by rwa [harg_d']) e'.snd hadj_e'
        rwa [harg_e', harg_d'] at h
      have hθe_lo : -Real.pi < θe := Complex.neg_pi_lt_arg _
      have hθe_hi : θe ≤ Real.pi := Complex.arg_le_pi _
      have hθ₁_lo : -Real.pi < θ₁ := Complex.neg_pi_lt_arg _
      have hθ₁_hi : θ₁ ≤ Real.pi := Complex.arg_le_pi _
      have hθ₂_lo : -Real.pi < θ₂ := Complex.neg_pi_lt_arg _
      have hθ₂_hi : θ₂ ≤ Real.pi := Complex.arg_le_pi _
      have hpi : 0 < Real.pi := Real.pi_pos
      by_cases h12 : θ₁ < θ₂
      · simp only [h12, ↓reduceIte] at hφ_hi
        have hk_lt : (k : ℝ) < 1 := by
          have : (k : ℝ) * (2 * Real.pi) < 2 * Real.pi := by linarith
          nlinarith
        have hk_gt : (-1 : ℝ) < (k : ℝ) := by
          have : -(2 * Real.pi) < (k : ℝ) * (2 * Real.pi) := by linarith
          nlinarith
        have hk0 : k = 0 := by
          have h1 : k < 1 := by exact_mod_cast hk_lt
          have h2 : (-1 : ℤ) < k := by exact_mod_cast hk_gt
          omega
        subst hk0
        simp only [Int.cast_zero, zero_mul, add_zero] at hφ_eq
        exact hchar1 h12 ⟨by linarith, by linarith⟩
      · simp only [h12, ↓reduceIte] at hφ_hi
        have h21 : θ₂ ≤ θ₁ := le_of_not_gt h12
        have hk_lt : (k : ℝ) < 2 := by
          have : (k : ℝ) * (2 * Real.pi) < 4 * Real.pi := by linarith
          nlinarith
        have hk_gt : (-1 : ℝ) < (k : ℝ) := by
          have : -(2 * Real.pi) < (k : ℝ) * (2 * Real.pi) := by linarith
          nlinarith
        have hk_cases : k = 0 ∨ k = 1 := by
          have h1 : k < 2 := by exact_mod_cast hk_lt
          have h2 : (-1 : ℤ) < k := by exact_mod_cast hk_gt
          omega
        rcases hk_cases with rfl | rfl
        · simp only [Int.cast_zero, zero_mul, add_zero] at hφ_eq
          exact hchar2 h21 (Or.inl (by linarith))
        · simp only [Int.cast_one, one_mul] at hφ_eq
          exact hchar2 h21 (Or.inr (by linarith))
    · push Not at hinc
      have hgt := hr_seg d.snd e hinc.1 hinc.2 z hze
      linarith

private lemma exists_offset_facial_paths {V : Type u} [Finite V]
    (G : SimpleGraph V) (pos : V → ℂ) (hP : G.IsStraightLinePlanarDrawing pos) :
    let R := geomCCWRotationScheme G pos hP
    ∃ ε₀ > 0, ∀ ε : ℝ, 0 < ε → ε < ε₀ → ∀ d : G.Dart,
      ∃ γ : _root_.Path (rightMid pos ε d) (rightMid pos ε (R.facePerm d)),
        ∀ t, γ t ∉ graphLocus G pos := by
  intro R
  have : Finite G.Dart := finite_dart_u56 G
  obtain ⟨r, hr_pos, hr_len, hr_vert, hr_seg⟩ := exists_geom_sep_radius hP
  obtain ⟨δ_trim, hδ_trim, hoff_trim⟩ := exists_trimmed_off_graphLocus hP hr_pos hr_len
  let Δ : G.Dart → ℝ := fun d ↦
    let θ₁ := dartArg_u56 pos d.symm
    let θ₂ := dartArg_u56 pos (R.facePerm d)
    if θ₁ < θ₂ then θ₂ - θ₁ else θ₂ + 2 * Real.pi - θ₁
  have hΔ_pos : ∀ d : G.Dart, 0 < Δ d := fun d ↦ by
    dsimp only [Δ]
    split_ifs with h
    · linarith
    · have h1 : dartArg_u56 pos d.symm ≤ Real.pi := Complex.arg_le_pi _
      have h2 : -Real.pi < dartArg_u56 pos (R.facePerm d) := Complex.neg_pi_lt_arg _
      linarith
  have hθ_ex : ∃ θ_min > 0, θ_min < Real.pi / 2 ∧ ∀ d : G.Dart, 2 * θ_min < Δ d := by
    obtain ⟨θ₀, hθ₀, hgap⟩ := exists_pos_forall_of_finite (P := fun d θ ↦ 2 * θ < Δ d)
      (fun _ _ _ _ hle h ↦ lt_of_le_of_lt (by linarith) h)
      (fun d ↦ ⟨Δ d / 3, by linarith [hΔ_pos d], by linarith [hΔ_pos d]⟩)
    refine ⟨min θ₀ (Real.pi / 4), lt_min hθ₀ (by positivity),
      lt_of_le_of_lt (min_le_right _ _) (by linarith [Real.pi_pos]),
      fun d ↦ lt_of_le_of_lt (by linarith [min_le_left θ₀ (Real.pi / 4)]) (hgap d)⟩
  obtain ⟨θ_min, hθ_pos, hθ_lt_half_pi, hθ_gap⟩ := hθ_ex
  have htan_pos : 0 < Real.tan θ_min := Real.tan_pos_of_pos_of_lt_pi_div_two hθ_pos hθ_lt_half_pi
  set ε₀ : ℝ := min (min δ_trim r) (r * Real.tan θ_min)
  have hε₀_pos : 0 < ε₀ := lt_min (lt_min hδ_trim hr_pos) (mul_pos hr_pos htan_pos)
  refine ⟨ε₀, hε₀_pos, fun ε hε hε₀ d ↦ ?_⟩
  have hε_trim : ε < δ_trim := lt_of_lt_of_le hε₀ ((min_le_left _ _).trans (min_le_left _ _))
  have hε_r : ε < r := lt_of_lt_of_le hε₀ ((min_le_left _ _).trans (min_le_right _ _))
  have hε_tan : ε < r * Real.tan θ_min := lt_of_lt_of_le hε₀ (min_le_right _ _)
  let d' : G.Dart := R.facePerm d
  have hd'fst : d'.fst = d.snd := R.fst_facePerm d
  have hmid_mem_T : ∀ e : G.Dart,
      (pos e.fst + pos e.snd) / 2 ∈
        segment ℝ (pos e.fst + (r : ℂ) * unitVec pos e)
          (pos e.snd - (r : ℂ) * unitVec pos e) := fun e ↦ by
    refine ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, ?_⟩
    simp only [Complex.real_smul, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat]
    ring
  set p1_end : ℂ := (pos d.snd - (r : ℂ) * unitVec pos d) - (ε : ℂ) * Complex.I * unitVec pos d
  let γ₁ : _root_.Path (rightMid pos ε d) p1_end :=
    { toFun := fun t ↦
        ((1 - (t : ℝ)) • ((pos d.fst + pos d.snd) / 2) +
          (t : ℝ) • (pos d.snd - (r : ℂ) * unitVec pos d)) -
          (ε : ℂ) * Complex.I * unitVec pos d
      continuous_toFun := by fun_prop
      source' := by simp [rightMid]
      target' := by simp [p1_end] }
  have hγ₁_off : ∀ t, γ₁ t ∉ graphLocus G pos := fun t ↦
    hoff_trim hε hε_trim d _ ((convex_segment _ _) (hmid_mem_T d) (right_mem_segment ℝ _ _)
      (sub_nonneg.mpr t.2.2) t.2.1 (by ring))
  set p3_start : ℂ := (pos d'.fst + (r : ℂ) * unitVec pos d') - (ε : ℂ) * Complex.I * unitVec pos d'
  let γ₃ : _root_.Path p3_start (rightMid pos ε d') :=
    { toFun := fun t ↦
        ((1 - (t : ℝ)) • (pos d'.fst + (r : ℂ) * unitVec pos d') +
          (t : ℝ) • ((pos d'.fst + pos d'.snd) / 2)) -
          (ε : ℂ) * Complex.I * unitVec pos d'
      continuous_toFun := by fun_prop
      source' := by simp [p3_start]
      target' := by simp [rightMid] }
  have hγ₃_off : ∀ t, γ₃ t ∉ graphLocus G pos := fun t ↦
    hoff_trim hε hε_trim d' _ ((convex_segment _ _) (left_mem_segment ℝ _ _) (hmid_mem_T d')
      (sub_nonneg.mpr t.2.2) t.2.1 (by ring))
  set b : ℂ := pos d.snd
  set R₀ : ℝ := Real.sqrt (r ^ 2 + ε ^ 2)
  have hR₀_pos : 0 < R₀ := Real.sqrt_pos.mpr (by positivity)
  have hR₀_lt : R₀ < 2 * r := by rw [Real.sqrt_lt' (by linarith)]; nlinarith
  set α : ℝ := Real.arctan (ε / r)
  have hα_pos : 0 < α := by
    simpa [α, Real.arctan_zero] using Real.arctan_strictMono (div_pos hε hr_pos)
  have hα_lt : α < θ_min := by
    have hdiv : ε / r < Real.tan θ_min := (div_lt_iff₀ hr_pos).mpr (by linarith)
    calc
      α < Real.arctan (Real.tan θ_min) := Real.arctan_strictMono hdiv
      _ = θ_min := Real.arctan_tan (by linarith [Real.pi_pos]) hθ_lt_half_pi
  set θ₁ : ℝ := dartArg_u56 pos d.symm
  set φ₁ : ℝ := θ₁ + α
  set φ₂ : ℝ := θ₁ + Δ d - α
  have hφ_lt : φ₁ < φ₂ := by linarith [hθ_gap d]
  have hexp_Δ : Complex.exp (((θ₁ + Δ d : ℝ) : ℂ) * Complex.I) = unitVec pos d' := by
    dsimp only [Δ, θ₁]
    split_ifs with hlt
    · have : dartArg_u56 pos d.symm + (dartArg_u56 pos d' - dartArg_u56 pos d.symm) = dartArg_u56 pos d' := by ring
      rw [this]; exact exp_arg_unitVec hP d'
    · have : dartArg_u56 pos d.symm + (dartArg_u56 pos d' + 2 * Real.pi - dartArg_u56 pos d.symm) =
          dartArg_u56 pos d' + 2 * Real.pi := by ring
      rw [this, Complex.ofReal_add, add_mul, Complex.exp_add]
      have h2pi : Complex.exp (((2 * Real.pi : ℝ) : ℂ) * Complex.I) = 1 := by
        simp [Complex.ofReal_mul]
      rw [h2pi, mul_one]
      exact exp_arg_unitVec hP d'
  let γ₂ : _root_.Path p1_end p3_start :=
    { toFun := fun t ↦
        b + (R₀ : ℂ) * Complex.exp (((φ₁ + (t : ℝ) * (φ₂ - φ₁) : ℝ) : ℂ) * Complex.I)
      continuous_toFun := by fun_prop
      source' := by
        change b + (R₀ : ℂ) * Complex.exp (((φ₁ + (0 : ℝ) * (φ₂ - φ₁) : ℝ) : ℂ) * Complex.I) =
          p1_end
        rw [zero_mul, add_zero]
        simp only [φ₁, Complex.ofReal_add, add_mul, Complex.exp_add]
        have h1 : (R₀ : ℂ) * (Complex.exp ((θ₁ : ℂ) * Complex.I) *
            Complex.exp ((α : ℂ) * Complex.I)) =
            ((R₀ : ℂ) * Complex.exp ((α : ℂ) * Complex.I)) *
              Complex.exp ((θ₁ : ℂ) * Complex.I) := by ring
        rw [h1, norm_mul_exp_arctan_mul_I hr_pos, exp_arg_unitVec hP d.symm, unitVec_symm]
        simp only [p1_end, b]; ring
      target' := by
        change b + (R₀ : ℂ) * Complex.exp (((φ₁ + (1 : ℝ) * (φ₂ - φ₁) : ℝ) : ℂ) * Complex.I) =
          p3_start
        have hsub_eq : φ₁ + (1 : ℝ) * (φ₂ - φ₁) = (θ₁ + Δ d) + (-α) := by
          simp only [φ₁, φ₂]; ring
        rw [hsub_eq, Complex.ofReal_add, add_mul, Complex.exp_add]
        have h1 : (R₀ : ℂ) * (Complex.exp (((θ₁ + Δ d : ℝ) : ℂ) * Complex.I) *
            Complex.exp (((-α : ℝ) : ℂ) * Complex.I)) =
            ((R₀ : ℂ) * Complex.exp (((-α : ℝ) : ℂ) * Complex.I)) *
              Complex.exp (((θ₁ + Δ d : ℝ) : ℂ) * Complex.I) := by ring
        have hneg_α : (R₀ : ℂ) * Complex.exp (((-α : ℝ) : ℂ) * Complex.I) =
            (r : ℂ) - (ε : ℂ) * Complex.I := by
          have hsq : Real.sqrt (r ^ 2 + (-ε) ^ 2) = R₀ := by simp [R₀]
          have h := norm_mul_exp_arctan_mul_I (ε := -ε) hr_pos
          rw [hsq, neg_div, Real.arctan_neg] at h
          simpa [α, sub_eq_add_neg] using h
        rw [h1, hneg_α, hexp_Δ]
        simp only [p3_start, b, hd'fst]; ring }
  have hγ₂_off : ∀ t, γ₂ t ∉ graphLocus G pos := fun t ↦
    arc_point_notMem_graphLocus hP hR₀_pos hR₀_lt hr_vert hr_seg d
      (by
        have hlo : φ₁ ≤ φ₁ + (t : ℝ) * (φ₂ - φ₁) := by nlinarith [t.2.1, hφ_lt]
        change θ₁ < _
        linarith)
      (by
        have hhi : φ₁ + (t : ℝ) * (φ₂ - φ₁) ≤ φ₂ := by nlinarith [t.2.2, hφ_lt]
        change _ < θ₁ + Δ d
        linarith)
  refine ⟨(γ₁.trans γ₂).trans γ₃, fun t ↦ ?_⟩
  simp only [_root_.Path.trans_apply]
  split_ifs
  · exact hγ₁_off _
  · exact hγ₂_off _
  · exact hγ₃_off _

private lemma isPlanarMap_of_deleteEdgeDart_bridge {V : Type u} [Finite V] {G : SimpleGraph V}
    {R : G.RotationScheme} (d₁ : G.Dart)
    (hP : (R.deleteEdgeDart d₁).IsPlanarMap)
    (hbr : ¬ (G.deleteEdges {d₁.edge}).Reachable d₁.fst d₁.snd) :
    R.IsPlanarMap := by
  have hE := card_edgeSet_deleteEdgeDart d₁
  have hF := (R.faceCount_deleteEdgeDart d₁).1 (R.sameCycle_of_not_reachable_deleteEdge d₁ hbr)
  have hC := (compCount_deleteEdgeDart d₁).2 hbr
  rw [isPlanarMap_iff] at hP ⊢
  change (Nat.card V : ℤ) - (Nat.card (G.deleteEdges {d₁.edge}).edgeSet : ℤ) +
      ((R.deleteEdgeDart d₁).faceCount : ℤ) =
    2 * (compCount (G.deleteEdges {d₁.edge}) : ℤ) at hP
  change (Nat.card V : ℤ) - (Nat.card G.edgeSet : ℤ) + (R.faceCount : ℤ) =
    2 * (compCount G : ℤ)
  omega

private lemma isPlanarMap_of_deleteEdgeDart_chord {V : Type u} [Finite V] {G : SimpleGraph V}
    {R : G.RotationScheme} (d₁ : G.Dart)
    (hP : (R.deleteEdgeDart d₁).IsPlanarMap)
    (hreach : (G.deleteEdges {d₁.edge}).Reachable d₁.fst d₁.snd)
    (hnot : ¬ R.facePerm.SameCycle d₁ d₁.symm) :
    R.IsPlanarMap := by
  have hE := card_edgeSet_deleteEdgeDart d₁
  have hF := (R.faceCount_deleteEdgeDart d₁).2 hnot
  have hC := (compCount_deleteEdgeDart d₁).1 hreach
  rw [isPlanarMap_iff] at hP ⊢
  change (Nat.card V : ℤ) - (Nat.card (G.deleteEdges {d₁.edge}).edgeSet : ℤ) +
      ((R.deleteEdgeDart d₁).faceCount : ℤ) =
    2 * (compCount (G.deleteEdges {d₁.edge}) : ℤ) at hP
  change (Nat.card V : ℤ) - (Nat.card G.edgeSet : ℤ) + (R.faceCount : ℤ) =
    2 * (compCount G : ℤ)
  omega

private lemma not_sameCycle_facePerm_of_reachable_deleteEdge {V : Type u} [Finite V]
    {G : SimpleGraph V} {pos : V → ℂ} (hP : G.IsStraightLinePlanarDrawing pos) (d₁ : G.Dart)
    (hreach : (G.deleteEdges {d₁.edge}).Reachable d₁.fst d₁.snd) :
    ¬ (geomCCWRotationScheme G pos hP).facePerm.SameCycle d₁ d₁.symm := by
  set R := geomCCWRotationScheme G pos hP
  set H := G.deleteEdges {d₁.edge}
  obtain ⟨p, _⟩ := hreach.exists_isPath
  have hlen_ge : 2 ≤ p.length := by
    by_contra hlt
    have hcases : p.length = 0 ∨ p.length = 1 := by omega
    rcases hcases with h0 | h1
    · have heq : d₁.fst = d₁.snd := by
        have h1 := p.getVert_zero
        have h2 := p.getVert_length
        rw [h0] at h2
        exact h1.symm.trans h2
      exact d₁.adj.ne heq
    · have hadj : H.Adj d₁.fst d₁.snd := by
        have h := p.adj_getVert_succ (show 0 < p.length by omega)
        rw [p.getVert_zero, show (0 + 1 : ℕ) = p.length by omega, p.getVert_length] at h
        exact h
      exact (deleteEdges_adj.mp hadj).2 (Set.mem_singleton _)
  set k : ℕ := p.length + 1
  have : NeZero k := ⟨by omega⟩
  let vSeq : Fin k → V := fun i ↦ p.getVert i.val
  let w : Fin k → ℂ := fun i ↦ pos (vSeq i)
  let i₀ : Fin k := ⟨p.length, Nat.lt_succ_self _⟩
  have hi₀_succ : i₀ + 1 = 0 := by
    ext
    simp [i₀, Fin.val_add, k]
  have hw_i₀ : w i₀ = pos d₁.snd := by
    simp [w, vSeq, i₀, p.getVert_length]
  have hw_i₀_succ : w (i₀ + 1) = pos d₁.fst := by
    simp [hi₀_succ, w, vSeq, p.getVert_zero]
  have hedge_H : ∀ i : Fin k, i ≠ i₀ → H.Adj (vSeq i) (vSeq (i + 1)) := by
    intro i hi
    have hilt : i.val < p.length := by
      have hle : i.val ≤ p.length := Nat.lt_succ_iff.mp i.isLt
      exact lt_of_le_of_ne hle (fun heq ↦ hi (Fin.ext heq))
    have hval : (i + 1).val = i.val + 1 := by
      have hk1 : 1 < k := by omega
      have h1 : (1 : Fin k).val = 1 := by rw [Fin.val_one']; exact Nat.mod_eq_of_lt hk1
      rw [Fin.val_add, h1, Nat.mod_eq_of_lt (by omega)]
    change H.Adj (p.getVert i.val) (p.getVert (i + 1).val)
    rw [hval]
    exact p.adj_getVert_succ hilt
  have hpoly_sub : Complex.polygonLocus w ⊆ graphLocus G pos := by
    intro z hz
    obtain ⟨i, hzi⟩ := (Complex.mem_polygonLocus_iff w).mp hz
    refine Or.inr (Set.mem_iUnion.mpr ?_)
    by_cases hi : i = i₀
    · subst hi
      rw [hw_i₀, hw_i₀_succ] at hzi
      exact ⟨d₁.symm, hzi⟩
    · have hadj : G.Adj (vSeq i) (vSeq (i + 1)) :=
        SimpleGraph.deleteEdges_le {d₁.edge} (hedge_H i hi)
      exact ⟨⟨(vSeq i, vSeq (i + 1)), hadj⟩, hzi⟩
  have hmid : ∀ i : Fin k, i ≠ i₀ →
      (w i₀ + w (i₀ + 1)) / 2 ∉ segment ℝ (w i) (w (i + 1)) := by
    intro i hi hmem
    have hHadj := hedge_H i hi
    have hGadj : G.Adj (vSeq i) (vSeq (i + 1)) := (deleteEdges_adj.mp hHadj).1
    have hedgene : s(vSeq i, vSeq (i + 1)) ≠ d₁.edge := by
      simpa using (deleteEdges_adj.mp hHadj).2
    have hmid_open : (w i₀ + w (i₀ + 1)) / 2 ∈ openSegment ℝ (pos d₁.fst) (pos d₁.snd) := by
      rw [hw_i₀, hw_i₀_succ]
      refine ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, ?_⟩
      simp only [Complex.real_smul, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat]
      ring
    rcases mem_segment_iff_openSegment_or_endpt.mp hmem with hopen | (h1 | h2)
    · exact Set.disjoint_left.mp
        (((isStraightLinePlanarDrawing_iff _ _).mp hP).2.2 d₁.adj hGadj hedgene.symm)
        hmid_open hopen
    · exact ((isStraightLinePlanarDrawing_iff _ _).mp hP).2.1 d₁.adj (vSeq i)
        (by change w i ∈ _; rw [← h1]; exact hmid_open)
    · exact ((isStraightLinePlanarDrawing_iff _ _).mp hP).2.1 d₁.adj (vSeq (i + 1))
        (by change w (i + 1) ∈ _; rw [← h2]; exact hmid_open)
  have hne_i₀ : w i₀ ≠ w (i₀ + 1) := by
    rw [hw_i₀, hw_i₀_succ]
    exact fun h ↦ d₁.adj.ne.symm (((isStraightLinePlanarDrawing_iff _ _).mp hP).1 h)
  obtain ⟨δ₁, hδ₁, hsep⟩ := Complex.exists_pos_polygonalWinding_ne_across_edge w i₀ hne_i₀ hmid
  obtain ⟨ε₀, hε₀, hpaths⟩ := exists_offset_facial_paths G pos hP
  set ε : ℝ := min (δ₁ / 2) (ε₀ / 2)
  have hε_pos : 0 < ε := lt_min (half_pos hδ₁) (half_pos hε₀)
  have hε_lt₁ : ε < δ₁ := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ₁)
  have hε_lt₀ : ε < ε₀ := lt_of_le_of_lt (min_le_right _ _) (half_lt_self hε₀)
  have hwind_step : ∀ d : G.Dart,
      Complex.polygonalWinding w (rightMid pos ε (R.facePerm d)) =
        Complex.polygonalWinding w (rightMid pos ε d) := fun d ↦ by
    obtain ⟨γ, hγ⟩ := hpaths ε hε_pos hε_lt₀ d
    exact (Complex.polygonalWinding_eq_of_path w γ (fun t ht ↦ hγ t (hpoly_sub ht))).symm
  have hwind_zpow : ∀ n : ℤ,
      Complex.polygonalWinding w (rightMid pos ε ((R.facePerm ^ n) d₁)) =
        Complex.polygonalWinding w (rightMid pos ε d₁) := fun n ↦ by
    induction n using Int.induction_on with
    | zero => simp
    | succ k ih =>
      rw [add_comm (k : ℤ) 1, zpow_one_add, Equiv.Perm.mul_apply, hwind_step, ih]
    | pred k ih =>
      have hback : R.facePerm ((R.facePerm ^ (-(k : ℤ) - 1)) d₁) =
        (R.facePerm ^ (-(k : ℤ))) d₁ := by
        rw [← Equiv.Perm.mul_apply, ← zpow_one_add]
        congr 2
        ring
      rw [← hwind_step ((R.facePerm ^ (-(k : ℤ) - 1)) d₁), hback, ih]
  intro hsc
  obtain ⟨n, hn⟩ := hsc
  have heq : Complex.polygonalWinding w (rightMid pos ε d₁.symm) =
      Complex.polygonalWinding w (rightMid pos ε d₁) := by
    rw [← hn]; exact hwind_zpow n
  have hne := (hsep ε hε_pos hε_lt₁).2.2
  have hzPos : (w i₀ + w (i₀ + 1)) / 2 + (ε : ℂ) * Complex.I *
      ((w (i₀ + 1) - w i₀) / (‖w (i₀ + 1) - w i₀‖ : ℂ)) = rightMid pos ε d₁ := by
    rw [hw_i₀, hw_i₀_succ]
    have hu : (pos d₁.fst - pos d₁.snd) / (‖pos d₁.fst - pos d₁.snd‖ : ℂ) = -unitVec pos d₁ := by
      simpa [unitVec] using unitVec_symm pos d₁
    rw [hu]
    simp only [rightMid]; ring
  have hzNeg : (w i₀ + w (i₀ + 1)) / 2 - (ε : ℂ) * Complex.I *
      ((w (i₀ + 1) - w i₀) / (‖w (i₀ + 1) - w i₀‖ : ℂ)) = rightMid pos ε d₁.symm := by
    rw [hw_i₀, hw_i₀_succ]
    rfl
  rw [hzPos, hzNeg] at hne
  exact hne heq.symm

/-- Euler's formula for straight-line planar drawings: the canonical counterclockwise angular
rotation scheme of any finite straight-line planar graph in `ℂ` is a genus-0 planar map. -/
theorem isPlanarMap_geomCCWRotationScheme {V : Type u} [Finite V]
    (G : SimpleGraph V) (pos : V → ℂ) (hP : G.IsStraightLinePlanarDrawing pos) :
    (geomCCWRotationScheme G pos hP).IsPlanarMap := by
  suffices h : ∀ n : ℕ, ∀ (G : SimpleGraph V) (hP : G.IsStraightLinePlanarDrawing pos),
      Nat.card G.edgeSet = n → (geomCCWRotationScheme G pos hP).IsPlanarMap from
    h (Nat.card G.edgeSet) G hP rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro G hP hcard
    by_cases hempty : G.edgeSet = ∅
    · have hGbot : G = ⊥ := by
        ext u v
        simp only [bot_adj, iff_false]
        intro huv
        have hmem : s(u, v) ∈ G.edgeSet := huv
        rw [hempty] at hmem
        exact hmem
      have he : G ≃g (⊥ : SimpleGraph V) := isoOfEq hGbot
      exact (he.isPlanarMap_mapRotationScheme).mp
        (isPlanarMap_bot (he.mapRotationScheme (geomCCWRotationScheme G pos hP)))
    · obtain ⟨e, he⟩ := Set.nonempty_iff_ne_empty.mpr hempty
      rcases e with ⟨u, v⟩
      let d₁ : G.Dart := ⟨(u, v), he⟩
      set H : SimpleGraph V := G.deleteEdges {d₁.edge}
      have hHlt : Nat.card H.edgeSet < n := by
        have hcardH : Nat.card H.edgeSet + 1 = Nat.card G.edgeSet := card_edgeSet_deleteEdgeDart d₁
        omega
      have hIH : (geomCCWRotationScheme H pos
          (hP.mono (SimpleGraph.deleteEdges_le {d₁.edge}))).IsPlanarMap :=
        ih (Nat.card H.edgeSet) hHlt H (hP.mono (SimpleGraph.deleteEdges_le {d₁.edge})) rfl
      rw [← geomCCWRotationScheme_deleteEdgeDart G pos hP d₁] at hIH
      by_cases hreach : H.Reachable d₁.fst d₁.snd
      · exact isPlanarMap_of_deleteEdgeDart_chord d₁ hIH hreach
          (not_sameCycle_facePerm_of_reachable_deleteEdge hP d₁ hreach)
      · exact isPlanarMap_of_deleteEdgeDart_bridge d₁ hIH hreach

end

end SimpleGraph
end Unit56

section Unit64
-- ryo.BagMass
open SimpleGraph
open scoped Classical BigOperators

namespace ryo.BagMass

variable {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]

/-- Disjoint destination bags ensure the total weight of links at `x` is
bounded by the original degrees of members of `x`. -/
theorem linkWeight_sum_le_original_degree
    (G : SimpleGraph V) (bag : W → Finset V)
    (hdisj : (Set.univ : Set W).PairwiseDisjoint bag) (x : W) :
    (∑ y : W, linkWeight G bag x y) ≤ ∑ u ∈ bag x, G.degree u := by
  classical
  unfold linkWeight
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro u hu
  let N : W → Finset V := fun y => (bag y).filter (G.Adj u)
  have hpair : (↑(Finset.univ : Finset W) : Set W).PairwiseDisjoint N := by
    intro y _ z _ hyz
    apply Finset.disjoint_of_subset_left (Finset.filter_subset _ _)
    apply Finset.disjoint_of_subset_right (Finset.filter_subset _ _)
    exact hdisj (Set.mem_univ _) (Set.mem_univ _) hyz
  calc
    (∑ y : W, ((bag y).filter (G.Adj u)).card) =
        ((Finset.univ : Finset W).biUnion N).card := by
          rw [Finset.card_biUnion hpair]
    _ ≤ (G.neighborFinset u).card := by
          apply Finset.card_le_card
          intro v hv
          obtain ⟨y, _, hvy⟩ := Finset.mem_biUnion.mp hv
          exact (G.mem_neighborFinset u v).mpr ((Finset.mem_filter.mp hvy).2)
    _ = G.degree u := G.card_neighborFinset_eq_degree u

/-- The mass is measured in the *original* graph, while link weights count
the surviving edges. This is the incidence bound used in the grouping round. -/
theorem linkWeight_sum_le_original_mass
    (G H : SimpleGraph V) (hHG : H ≤ G) (bag : W → Finset V)
    (hdisj : (Set.univ : Set W).PairwiseDisjoint bag) (x : W) :
    (∑ y : W, linkWeight H bag x y) ≤
      ∑ u ∈ bag x, (1 + G.degree u) := by
  calc
    (∑ y : W, linkWeight H bag x y) ≤ ∑ u ∈ bag x, H.degree u :=
      linkWeight_sum_le_original_degree H bag hdisj x
    _ ≤ ∑ u ∈ bag x, (1 + G.degree u) := by
      apply Finset.sum_le_sum
      intro u hu
      have hdeg : H.degree u ≤ G.degree u := H.degree_le_of_le hHG
      omega

end ryo.BagMass
end Unit64
section Unit65
-- ryo.TargetCapacity
open scoped Classical BigOperators
namespace ryo.TargetCapacity

variable {A W : Type*} [Fintype W] [DecidableEq W]

/-- A bounded number of sources may charge each intermediate bag. -/
theorem weighted_fiber_bound (S : Finset A) (witness : A → W)
    (weight : W → ℕ) (B : ℕ)
    (hfiber : ∀ z, (S.filter (fun x => witness x = z)).card ≤ B) :
    (∑ x ∈ S, weight (witness x)) ≤ B * ∑ z : W, weight z := by
  classical
  have hsum (z : W) : (∑ x ∈ S, if witness x = z then weight z else 0) =
      (S.filter (fun x => witness x = z)).card * weight z := by
    rw [← Finset.sum_filter]
    simp
  calc
    (∑ x ∈ S, weight (witness x)) =
        ∑ x ∈ S, ∑ z : W, if witness x = z then weight z else 0 := by
      apply Finset.sum_congr rfl
      intro x hx
      simp
    _ = ∑ z : W, ∑ x ∈ S, if witness x = z then weight z else 0 :=
      Finset.sum_comm
    _ = ∑ z : W, (S.filter (fun x => witness x = z)).card * weight z := by
      apply Finset.sum_congr rfl
      intro z hz
      exact hsum z
    _ ≤ ∑ z : W, B * weight z := by
      apply Finset.sum_le_sum
      intro z hz
      exact Nat.mul_le_mul_right _ (hfiber z)
    _ = B * ∑ z : W, weight z := by rw [Finset.mul_sum]

/-- Integer form of the manuscript's target-capacity charge. The factor
`F` absorbs the mass-growth and heavy-link threshold constants. -/
theorem target_capacity_of_witnesses (S : Finset A) (witness : A → W)
    (sourceMass : A → ℕ) (weight : W → ℕ) (targetMass F B : ℕ)
    (hsource : ∀ x ∈ S, sourceMass x ≤ F * weight (witness x))
    (hfiber : ∀ z, (S.filter (fun x => witness x = z)).card ≤ B)
    (hincidence : (∑ z : W, weight z) ≤ targetMass) :
    (∑ x ∈ S, sourceMass x) ≤ F * B * targetMass := by
  calc
    (∑ x ∈ S, sourceMass x) ≤
        ∑ x ∈ S, F * weight (witness x) := by
      apply Finset.sum_le_sum
      intro x hx
      exact hsource x hx
    _ = F * ∑ x ∈ S, weight (witness x) := by rw [Finset.mul_sum]
    _ ≤ F * (B * ∑ z : W, weight z) :=
      Nat.mul_le_mul_left F (weighted_fiber_bound S witness weight B hfiber)
    _ ≤ F * (B * targetMass) :=
      Nat.mul_le_mul_left F (Nat.mul_le_mul_left B hincidence)
    _ = F * B * targetMass := (Nat.mul_assoc F B targetMass).symm

end ryo.TargetCapacity

namespace ryo.TargetCapacity

/-- Sources are labels of the original finite state, while witnesses lie in
the active subtype of the snapshot at which links are counted. -/
theorem fiber_bound_of_routes_into_active {n : ℕ}
    (M : SimpleGraph (Fin n)) (active sources : Finset (Fin n))
    (witness : Fin n → (↑active : Set (Fin n))) (r B : ℕ)
    (hroute : ∀ x ∈ sources,
      ryo.StableTargets.within M r x (witness x).1)
    (hball : ∀ z : Fin n,
      ((Finset.univ : Finset (Fin n)).filter
        (fun x => ryo.StableTargets.within M r z x)).card ≤ B) :
    ∀ z : (↑active : Set (Fin n)),
      (sources.filter (fun x => witness x = z)).card ≤ B := by
  classical
  intro z
  apply le_trans (Finset.card_le_card ?_) (hball z.1)
  intro x hx
  have hxs := (Finset.mem_filter.mp hx).1
  have hw := (Finset.mem_filter.mp hx).2
  apply Finset.mem_filter.mpr
  constructor
  · exact Finset.mem_univ x
  · have hr := ryo.StableTargets.within_symm (hroute x hxs)
    simpa [hw] using hr

private theorem within_succ_cases {V : Type*} {M : SimpleGraph V}
    {r : ℕ} {x z : V}
    (h : ryo.StableTargets.within M (r + 1) x z) :
    x = z ∨ ∃ v, M.Adj x v ∧ ryo.StableTargets.within M r v z := by
  obtain ⟨p, hp⟩ := h
  cases p with
  | nil => exact Or.inl rfl
  | cons hab q =>
    right
    refine ⟨_, hab, q, ?_⟩
    simpa only [SimpleGraph.Walk.length_cons] using Nat.le_of_succ_le_succ hp

open scoped Classical

/-- The auxiliary ball expressed with the same walk relation as the
source-to-witness route hypothesis. -/
noncomputable def withinBall {V : Type*} [Fintype V]
    (M : SimpleGraph V) (r : ℕ) (x : V) : Finset V :=
  by classical exact Finset.univ.filter (fun z => ryo.StableTargets.within M r x z)

private theorem within_zero_eq {V : Type*}
    {M : SimpleGraph V} {x z : V}
    (h : ryo.StableTargets.within M 0 x z) : x = z := by
  obtain ⟨p, hp⟩ := h
  cases p with
  | nil => rfl
  | cons hab q => simp at hp

/-- Adjacent-bag mass comparison propagates along the exact auxiliary walk
relation used by the target-witness construction. -/
theorem mass_growth_of_within {V : Type*} (M : SimpleGraph V)
    (mass : V → ℕ) (A r : ℕ) (hA : 1 ≤ A)
    (hadj : ∀ x z, M.Adj x z → mass x ≤ A * mass z)
    (x z : V) (hroute : ryo.StableTargets.within M r x z) :
    mass x ≤ A ^ r * mass z := by
  induction r generalizing x with
  | zero =>
    have hxz := within_zero_eq hroute
    subst z
    simp
  | succ r ih =>
    rcases within_succ_cases hroute with heq | ⟨v, hxv, hvz⟩
    · subst z
      have hpow : 1 ≤ A ^ (r + 1) := one_le_pow₀ hA
      simpa using Nat.mul_le_mul_right (mass x) hpow
    · calc
        mass x ≤ A * mass v := hadj x v hxv
        _ ≤ A * (A ^ r * mass z) := Nat.mul_le_mul_left A (ih v hvz)
        _ = A ^ (r + 1) * mass z := by ring

theorem withinBall_card_le {V : Type*} [Fintype V]
    (M : SimpleGraph V) (D : ℕ)
    (hdegree : ∀ x, M.degree x ≤ D) (r : ℕ) (x : V) :
    (withinBall M r x).card ≤ ballCapacity D r := by
  classical
  induction r generalizing x with
  | zero =>
    have hsub : withinBall M 0 x ⊆ {x} := by
      intro z hz
      have h := (Finset.mem_filter.mp
        (show z ∈ (Finset.univ : Finset V).filter
          (fun z => ryo.StableTargets.within M 0 x z) from hz)).2
      simpa using (within_zero_eq h).symm
    exact (Finset.card_le_card hsub).trans (by simp [ballCapacity])
  | succ r ih =>
    let ball : V → Finset V := fun v => withinBall M r v
    have hsub : withinBall M (r + 1) x ⊆
        insert x ((M.neighborFinset x).biUnion ball) := by
      intro z hz
      obtain h | ⟨v, hxv, hvz⟩ := within_succ_cases
        (Finset.mem_filter.mp
          (show z ∈ (Finset.univ : Finset V).filter
            (fun z => ryo.StableTargets.within M (r + 1) x z) from hz)).2
      · subst z
        exact Finset.mem_insert_self _ _
      · apply Finset.mem_insert_of_mem
        apply Finset.mem_biUnion.mpr
        exact ⟨v, (M.mem_neighborFinset x v).mpr hxv,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvz⟩⟩
    calc
      (withinBall M (r + 1) x).card ≤
        (insert x ((M.neighborFinset x).biUnion ball)).card :=
          Finset.card_le_card hsub
      _ ≤ 1 + ((M.neighborFinset x).biUnion ball).card := by
        simpa [Nat.add_comm] using
          (Finset.card_insert_le x ((M.neighborFinset x).biUnion ball))
      _ ≤ 1 + ∑ v ∈ M.neighborFinset x, (ball v).card := by
        exact Nat.add_le_add_left Finset.card_biUnion_le 1
      _ ≤ 1 + ∑ _v ∈ M.neighborFinset x, ballCapacity D r := by
        apply Nat.add_le_add_left
        apply Finset.sum_le_sum
        intro v hv
        exact ih v
      _ = 1 + M.degree x * ballCapacity D r := by
        simp [SimpleGraph.card_neighborFinset_eq_degree]
      _ ≤ 1 + D * ballCapacity D r := by
        exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (hdegree x)) 1
      _ = ballCapacity D (r + 1) := rfl

/-- The capacity estimate with separate growth and heavy-link hypotheses.
`K` is an integer upper bound for the inverse heavy-link threshold. -/
theorem target_capacity_of_growth_and_heavy {A W : Type*}
    [Fintype W] [DecidableEq W]
    (S : Finset A) (witness : A → W)
    (sourceMass : A → ℕ) (intermediateMass weight : W → ℕ)
    (targetMass C K B : ℕ)
    (hgrowth : ∀ x ∈ S, sourceMass x ≤ C * intermediateMass (witness x))
    (hheavy : ∀ x ∈ S,
      intermediateMass (witness x) ≤ K * weight (witness x))
    (hfiber : ∀ z, (S.filter (fun x => witness x = z)).card ≤ B)
    (hincidence : (∑ z : W, weight z) ≤ targetMass) :
    (∑ x ∈ S, sourceMass x) ≤ C * K * B * targetMass := by
  have hsource (x : A) (hx : x ∈ S) :
      sourceMass x ≤ (C * K) * weight (witness x) := by
    calc
      sourceMass x ≤ C * intermediateMass (witness x) := hgrowth x hx
      _ ≤ C * (K * weight (witness x)) :=
        Nat.mul_le_mul_left C (hheavy x hx)
      _ = (C * K) * weight (witness x) := by ac_rfl
  exact target_capacity_of_witnesses S witness sourceMass weight targetMass
    (C * K) B hsource hfiber hincidence

/-- Replace the manuscript's positive real heavy-link threshold by an
integer inverse bound on the same edge weight. -/
theorem heavy_inverse_bound (m w K : ℕ) (τ : ℝ)
    (hcover : 1 ≤ (K : ℝ) * τ)
    (hheavy : τ * (m : ℝ) ≤ (w : ℝ)) : m ≤ K * w := by
  have hm : (m : ℝ) ≤ (K : ℝ) * (w : ℝ) := by
    have h1 : (m : ℝ) ≤ ((K : ℝ) * τ) * (m : ℝ) := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hcover) (Nat.cast_nonneg m)]
    have h2 : ((K : ℝ) * τ) * (m : ℝ) ≤ (K : ℝ) * (w : ℝ) := by
      calc
        ((K : ℝ) * τ) * (m : ℝ) = (K : ℝ) * (τ * (m : ℝ)) := by ring
        _ ≤ (K : ℝ) * (w : ℝ) :=
          mul_le_mul_of_nonneg_left hheavy (Nat.cast_nonneg K)
    exact h1.trans h2
  exact_mod_cast hm

end ryo.TargetCapacity

namespace ryo.Planar.BagState

/-- Surviving-link incidence at an active target is bounded by its original
bag mass, even though inactive bags may still retain overlapping old data. -/
theorem State.active_linkWeight_sum_le_mass {n : ℕ}
    {G : SimpleGraph (Fin n)} (S : State G) (y : Fin n)
    (hy : y ∈ S.active) :
    (∑ z : (↑S.active : Set (Fin n)),
      ryo.BagMass.linkWeight S.H
        (fun x : (↑S.active : Set (Fin n)) => S.bag x.1)
        ⟨y, hy⟩ z) ≤ S.mass y := by
  classical
  have hdisj : (Set.univ : Set (↑S.active : Set (Fin n))).PairwiseDisjoint
      (fun x : (↑S.active : Set (Fin n)) => S.bag x.1) := by
    intro x _ z _ hxz
    apply S.disjoint x.1 x.2 z.1 z.2
    intro h
    exact hxz (Subtype.ext h)
  exact ryo.BagMass.linkWeight_sum_le_original_mass
    G S.H S.surviving
    (fun x : (↑S.active : Set (Fin n)) => S.bag x.1)
    hdisj ⟨y, hy⟩

/-- The actual state's unrounded capacity charge. Heavy links are oriented
as intermediate-to-target links, as in the manuscript. -/
theorem State.target_capacity_of_growth_and_heavy {n : ℕ}
    {G : SimpleGraph (Fin n)} (S : State G) (y : Fin n)
    (hy : y ∈ S.active) (sources : Finset (Fin n))
    (witness : Fin n → (↑S.active : Set (Fin n))) (C K B : ℕ)
    (hgrowth : ∀ x ∈ sources, S.mass x ≤ C * S.mass (witness x).1)
    (hheavy : ∀ x ∈ sources,
      S.mass (witness x).1 ≤ K * ryo.BagMass.linkWeight S.H
        (fun w : (↑S.active : Set (Fin n)) => S.bag w.1)
        (witness x) ⟨y, hy⟩)
    (hfiber : ∀ z : (↑S.active : Set (Fin n)),
      (sources.filter (fun x => witness x = z)).card ≤ B) :
    (∑ x ∈ sources, S.mass x) ≤ C * K * B * S.mass y := by
  have hincidence :
      (∑ z : (↑S.active : Set (Fin n)),
        ryo.BagMass.linkWeight S.H
          (fun w : (↑S.active : Set (Fin n)) => S.bag w.1) z ⟨y, hy⟩) ≤
        S.mass y := by
    calc
      _ = ∑ z : (↑S.active : Set (Fin n)),
        ryo.BagMass.linkWeight S.H
          (fun w : (↑S.active : Set (Fin n)) => S.bag w.1) ⟨y, hy⟩ z := by
          apply Finset.sum_congr rfl
          intro z hz
          exact ryo.BagMass.linkWeight_symm _ _ _ _
      _ ≤ S.mass y := S.active_linkWeight_sum_le_mass y hy
  exact ryo.TargetCapacity.target_capacity_of_growth_and_heavy sources witness
    S.mass (fun z => S.mass z.1)
    (fun z : (↑S.active : Set (Fin n)) =>
      ryo.BagMass.linkWeight S.H
        (fun w : (↑S.active : Set (Fin n)) => S.bag w.1) z ⟨y, hy⟩)
    (S.mass y) C K B hgrowth hheavy hfiber hincidence

/-- Capacity at the pre-discard snapshot, with fiber control obtained from
bounded auxiliary balls and actual source-to-witness routes. -/
theorem State.target_capacity_of_routes_and_heavy {n : ℕ}
    {G : SimpleGraph (Fin n)} (S : State G) (y : Fin n)
    (hy : y ∈ S.active) (sources : Finset (Fin n))
    (witness : Fin n → (↑S.active : Set (Fin n)))
    (M : SimpleGraph (Fin n)) (r C K B : ℕ)
    (hroute : ∀ x ∈ sources,
      ryo.StableTargets.within M r x (witness x).1)
    (hball : ∀ z : Fin n,
      ((Finset.univ : Finset (Fin n)).filter
        (fun x => ryo.StableTargets.within M r z x)).card ≤ B)
    (hgrowth : ∀ x ∈ sources, S.mass x ≤ C * S.mass (witness x).1)
    (hheavy : ∀ x ∈ sources,
      S.mass (witness x).1 ≤ K * ryo.BagMass.linkWeight S.H
        (fun w : (↑S.active : Set (Fin n)) => S.bag w.1)
        (witness x) ⟨y, hy⟩) :
    (∑ x ∈ sources, S.mass x) ≤ C * K * B * S.mass y := by
  exact S.target_capacity_of_growth_and_heavy y hy sources witness C K B
    hgrowth hheavy
    (ryo.TargetCapacity.fiber_bound_of_routes_into_active M S.active
      sources witness r B hroute hball)

/-- Maximum auxiliary degree supplies the uniform finite ball bound needed
for the snapshot capacity charge, independently of graph order. -/
theorem State.target_capacity_of_degree_and_heavy {n : ℕ}
    {G : SimpleGraph (Fin n)} (S : State G) (y : Fin n)
    (hy : y ∈ S.active) (sources : Finset (Fin n))
    (witness : Fin n → (↑S.active : Set (Fin n)))
    (M : SimpleGraph (Fin n)) (r C K D : ℕ)
    (hdegree : ∀ z, M.degree z ≤ D)
    (hroute : ∀ x ∈ sources,
      ryo.StableTargets.within M r x (witness x).1)
    (hgrowth : ∀ x ∈ sources, S.mass x ≤ C * S.mass (witness x).1)
    (hheavy : ∀ x ∈ sources,
      S.mass (witness x).1 ≤ K * ryo.BagMass.linkWeight S.H
        (fun w : (↑S.active : Set (Fin n)) => S.bag w.1)
        (witness x) ⟨y, hy⟩) :
    (∑ x ∈ sources, S.mass x) ≤
      C * K * ryo.TargetCapacity.ballCapacity D r * S.mass y := by
  apply S.target_capacity_of_routes_and_heavy y hy sources witness M r C K
    (ryo.TargetCapacity.ballCapacity D r) hroute ?_ hgrowth hheavy
  intro z
  exact ryo.TargetCapacity.withinBall_card_le M D hdegree r z

/-- The round's local mass comparison replaces the separate growth premise
once the selected witness is reached by an auxiliary walk. -/
theorem State.target_capacity_of_degree_comparison_and_heavy {n : ℕ}
    {G : SimpleGraph (Fin n)} (S : State G) (y : Fin n)
    (hy : y ∈ S.active) (sources : Finset (Fin n))
    (witness : Fin n → (↑S.active : Set (Fin n)))
    (M : SimpleGraph (Fin n)) (r A K D : ℕ)
    (hA : 1 ≤ A)
    (hdegree : ∀ z, M.degree z ≤ D)
    (hcomparison : ∀ u v, M.Adj u v → S.mass u ≤ A * S.mass v)
    (hroute : ∀ x ∈ sources,
      ryo.StableTargets.within M r x (witness x).1)
    (hheavy : ∀ x ∈ sources,
      S.mass (witness x).1 ≤ K * ryo.BagMass.linkWeight S.H
        (fun w : (↑S.active : Set (Fin n)) => S.bag w.1)
        (witness x) ⟨y, hy⟩) :
    (∑ x ∈ sources, S.mass x) ≤
      A ^ r * K * ryo.TargetCapacity.ballCapacity D r * S.mass y := by
  apply S.target_capacity_of_degree_and_heavy y hy sources witness M r
    (A ^ r) K D hdegree hroute ?_ hheavy
  intro x hx
  exact ryo.TargetCapacity.mass_growth_of_within M S.mass A r hA
    hcomparison x (witness x).1 (hroute x hx)

/-- Snapshot capacity with the manuscript's real heavy-link threshold.
The integer `K` only rounds its inverse for the final natural-number bound. -/
theorem State.target_capacity_of_degree_comparison_and_real_heavy {n : ℕ}
    {G : SimpleGraph (Fin n)} (S : State G) (y : Fin n)
    (hy : y ∈ S.active) (sources : Finset (Fin n))
    (witness : Fin n → (↑S.active : Set (Fin n)))
    (M : SimpleGraph (Fin n)) (r A K D : ℕ) (τ : ℝ)
    (hA : 1 ≤ A) (hcover : 1 ≤ (K : ℝ) * τ)
    (hdegree : ∀ z, M.degree z ≤ D)
    (hcomparison : ∀ u v, M.Adj u v → S.mass u ≤ A * S.mass v)
    (hroute : ∀ x ∈ sources,
      ryo.StableTargets.within M r x (witness x).1)
    (hheavy : ∀ x ∈ sources,
      τ * (S.mass (witness x).1 : ℝ) ≤
        (ryo.BagMass.linkWeight S.H
          (fun w : (↑S.active : Set (Fin n)) => S.bag w.1)
          (witness x) ⟨y, hy⟩ : ℝ)) :
    (∑ x ∈ sources, S.mass x) ≤
      A ^ r * K * ryo.TargetCapacity.ballCapacity D r * S.mass y := by
  apply S.target_capacity_of_degree_comparison_and_heavy y hy sources witness
    M r A K D hA hdegree hcomparison hroute ?_
  intro x hx
  exact ryo.TargetCapacity.heavy_inverse_bound _ _ K τ hcover (hheavy x hx)

end ryo.Planar.BagState
end Unit65
section Unit68
-- ryo.BagDiscard
open SimpleGraph Finset
open scoped Classical
namespace ryo.Planar.BagState

variable {n : ℕ} {G : SimpleGraph (Fin n)}

theorem State.discard_active (S : State G) (R : Finset (Fin n)) :
    (S.discard R).active = S.active \ R := rfl

theorem State.discard_mass (S : State G) (R : Finset (Fin n)) (x : Fin n) :
    (S.discard R).mass x = S.mass x := rfl

theorem State.discard_marked_iff (S : State G) (R : Finset (Fin n))
    (x y : Fin n) :
    (S.discard R).marked.Adj x y ↔
      S.marked.Adj x y ∧ x ∈ S.active \ R ∧ y ∈ S.active \ R := Iff.rfl

theorem State.discarded_bag_not_covered (S : State G)
    (R : Finset (Fin n)) {x u : Fin n}
    (hx : x ∈ S.active) (hR : x ∈ R) (hu : u ∈ S.bag x) :
    u ∉ (S.active \ R).biUnion S.bag := by
  intro hcover
  obtain ⟨y, hy, huy⟩ := Finset.mem_biUnion.mp hcover
  have hxy := S.bag_unique hx (Finset.mem_sdiff.mp hy).1 hu huy
  subst y
  exact (Finset.mem_sdiff.mp hy).2 hR

/-- A discarded bag contributes only isolated vertices to the new
surviving graph; its original support is retained for historical geometry. -/
theorem State.discard_isolates_bag (S : State G)
    (R : Finset (Fin n)) {x u : Fin n}
    (hx : x ∈ S.active) (hR : x ∈ R) (hu : u ∈ S.bag x) :
    ∀ v, ¬(S.discard R).H.Adj u v := by
  intro v h
  exact S.discarded_bag_not_covered R hx hR hu h.2.1

/-- Discarding cannot create a new active-support conflict. -/
theorem State.discard_supportConflict_le (S : State G)
    (R : Finset (Fin n)) :
    (S.discard R).supportConflict ≤ S.supportConflict := by
  intro x y h
  exact ⟨h.1, (Finset.mem_sdiff.mp h.2.1).1,
    (Finset.mem_sdiff.mp h.2.2.1).1, h.2.2.2⟩

theorem State.discard_auxiliary_le (S : State G)
    (R : Finset (Fin n)) :
    (S.discard R).auxiliary ≤ S.auxiliary := by
  intro x y h
  change (S.discard R).supportConflict.Adj x y ∨
    (S.discard R).marked.Adj x y at h
  change S.supportConflict.Adj x y ∨ S.marked.Adj x y
  rcases h with hc | hm
  · exact Or.inl (S.discard_supportConflict_le R hc)
  · exact Or.inr hm.1

theorem State.discard_preserves_auxiliary_mass_comparison (S : State G)
    (R : Finset (Fin n)) (A : ℕ)
    (hlocal : ∀ z t, S.auxiliary.Adj z t → S.mass z ≤ A * S.mass t) :
    ∀ z t, (S.discard R).auxiliary.Adj z t →
      (S.discard R).mass z ≤ A * (S.discard R).mass t := by
  intro z t hzt
  exact hlocal z t (S.discard_auxiliary_le R hzt)

/-- Every vertex belonging to a previously active bag lies either in a
surviving bag or in one of the discarded bags. -/
theorem State.covered_or_discarded (S : State G) (R : Finset (Fin n))
    {u : Fin n} (hu : u ∈ S.active.biUnion S.bag) :
    u ∈ (S.active \ R).biUnion S.bag ∨
      u ∈ (S.active ∩ R).biUnion S.bag := by
  obtain ⟨x, hx, hux⟩ := Finset.mem_biUnion.mp hu
  by_cases hR : x ∈ R
  · right
    exact Finset.mem_biUnion.mpr ⟨x, Finset.mem_inter.mpr ⟨hx, hR⟩, hux⟩
  · left
    exact Finset.mem_biUnion.mpr ⟨x, Finset.mem_sdiff.mpr ⟨hx, hR⟩, hux⟩

noncomputable def State.incidenceAt (S : State G) (u : Fin n) :
    Finset (Sym2 (Fin n)) := by
  classical
  exact S.H.incidenceFinset u

/-- Every edge deleted by discarding has an endpoint in a discarded bag. -/
theorem State.discarded_edge_incident (S : State G)
    (R : Finset (Fin n))
    {e : Sym2 (Fin n)}
    (he : e ∈ S.H.edgeFinset \ (S.discard R).H.edgeFinset) :
    e ∈ ((S.active ∩ R).biUnion S.bag).biUnion S.incidenceAt := by
  classical
  induction e using Sym2.ind with
  | h u v =>
    obtain ⟨hOldEdge, hNotNewEdge⟩ := Finset.mem_sdiff.mp he
    have hOld : S.H.Adj u v :=
      (SimpleGraph.mem_edgeSet S.H).mp (SimpleGraph.mem_edgeFinset.mp hOldEdge)
    have hNotNew : ¬(S.discard R).H.Adj u v := by
      intro h
      exact hNotNewEdge (SimpleGraph.mem_edgeFinset.mpr
        ((SimpleGraph.mem_edgeSet (S.discard R).H).mpr h))
    have hcovered := S.edge_covered u v hOld
    have hsplit : u ∈ (S.active ∩ R).biUnion S.bag ∨
        v ∈ (S.active ∩ R).biUnion S.bag := by
      rcases S.covered_or_discarded R hcovered.1 with hu | hu
      · rcases S.covered_or_discarded R hcovered.2 with hv | hv
        · exact False.elim (hNotNew ⟨hOld, hu, hv⟩)
        · exact Or.inr hv
      · exact Or.inl hu
    rcases hsplit with hu | hv
    · apply Finset.mem_biUnion.mpr
      refine ⟨u, hu, ?_⟩
      exact (S.H.mem_incidenceFinset _ _).mpr
        ((S.H.mk'_mem_incidenceSet_left_iff).mpr hOld)
    · apply Finset.mem_biUnion.mpr
      refine ⟨v, hv, ?_⟩
      exact (S.H.mem_incidenceFinset _ _).mpr
        ((S.H.mk'_mem_incidenceSet_iff).mpr ⟨hOld, Or.inr rfl⟩)

theorem State.discard_deleted_edges_le_removed_degrees (S : State G)
    (R : Finset (Fin n)) :
    (S.H.edgeFinset \ (S.discard R).H.edgeFinset).card ≤
      ∑ u ∈ (S.active ∩ R).biUnion S.bag, G.degree u := by
  classical
  let removed := (S.active ∩ R).biUnion S.bag
  have hsubset :
      S.H.edgeFinset \ (S.discard R).H.edgeFinset ⊆
        removed.biUnion S.incidenceAt := by
    intro e he
    exact S.discarded_edge_incident R he
  calc
    _ ≤ (removed.biUnion S.incidenceAt).card :=
      Finset.card_le_card hsubset
    _ ≤ ∑ u ∈ removed, (S.incidenceAt u).card :=
      Finset.card_biUnion_le
    _ = ∑ u ∈ removed, S.H.degree u := by
      apply Finset.sum_congr rfl
      intro u hu
      simpa only [State.incidenceAt] using S.H.card_incidenceFinset_eq_degree u
    _ ≤ ∑ u ∈ removed, G.degree u := by
      apply Finset.sum_le_sum
      intro u hu
      exact S.H.degree_le_of_le S.surviving

/-- Discard charge is at most the total original-degree mass of the
removed active bags. This counts both deleted edges and isolated vertices. -/
theorem State.discard_cost_le_mass (S : State G)
    (R : Finset (Fin n)) :
    (S.H.edgeFinset \ (S.discard R).H.edgeFinset).card +
      ((S.active ∩ R).biUnion S.bag).card ≤
      ∑ x ∈ S.active ∩ R, S.mass x := by
  classical
  let removed := (S.active ∩ R).biUnion S.bag
  have hdisj : ((S.active ∩ R : Finset (Fin n)) : Set (Fin n)).PairwiseDisjoint
      S.bag := by
    intro x hx y hy hxy
    exact S.disjoint x (Finset.mem_inter.mp hx).1 y
      (Finset.mem_inter.mp hy).1 hxy
  have hmass :
      (∑ u ∈ removed, (1 + G.degree u : ℕ)) =
        ∑ x ∈ S.active ∩ R, S.mass x := by
    rw [Finset.sum_biUnion hdisj]
    simp only [State.mass]
  have hdegree := S.discard_deleted_edges_le_removed_degrees R
  calc
    _ ≤ (∑ u ∈ removed, G.degree u) + removed.card :=
      Nat.add_le_add_right hdegree _
    _ = ∑ u ∈ removed, (1 + G.degree u : ℕ) := by
      simp [Finset.sum_add_distrib, Finset.sum_const, Nat.add_comm]
    _ = _ := hmass

end ryo.Planar.BagState
end Unit68
section Unit69
-- ryo.BinBoundary
open SimpleGraph Finset
open scoped Classical BigOperators
namespace ryo.Planar.BinBoundary

/-- A level can only cross a bin boundary under a change by at most `k`
when its residue lies in the discarded strip. -/
theorem same_bin_of_good_lower (a b s T k : ℕ)
    (hT : 0 < T) (hk : k < T) (hab : a ≤ b) (hclose : b ≤ a + k)
    (hgood : ¬((a + s + k) % T < 2 * k + 1)) :
    (a + s) / T = (b + s) / T := by
  let m := a + s
  let v := b + s
  have hmv : m ≤ v := by dsimp [m, v]; omega
  have hvk : v ≤ m + k := by dsimp [m, v]; omega
  have hrem : m % T + k < T := by
    by_contra hc
    have hcross : T ≤ m % T + k := by omega
    have hu : m % T < T := Nat.mod_lt _ hT
    have hbad : (m % T + k) % T < 2 * k + 1 := by
      have hlt : m % T + k - T < T := by omega
      rw [Nat.mod_eq_sub_mod hcross, Nat.mod_eq_of_lt hlt]
      omega
    have hmod : (m + k) % T = (m % T + k) % T := by
      simp [Nat.add_mod]
    have hgood' : ¬((m + k) % T < 2 * k + 1) := by
      simpa only [m, Nat.add_assoc] using hgood
    exact hgood' (hmod.trans_lt hbad)
  have hdecomp : m % T + (m / T) * T = m := by
    simpa [Nat.mul_comm] using Nat.mod_add_div m T
  have hupper : v < (m / T + 1) * T := by
    calc
      v ≤ m + k := hvk
      _ < (m / T + 1) * T := by
        calc
          m + k = (m % T + k) + (m / T) * T := by omega
          _ < T + (m / T) * T := by omega
          _ = (m / T + 1) * T := by ring
  have hlt : v / T < m / T + 1 := (Nat.div_lt_iff_lt_mul hT).2 hupper
  have hle : m / T ≤ v / T := Nat.div_le_div_right hmv
  change m / T = v / T
  omega

theorem same_bin_of_two_good (a b s T k : ℕ)
    (hT : 0 < T) (hk : k < T)
    (hab : a ≤ b + k) (hba : b ≤ a + k)
    (hgooda : ¬((a + s + k) % T < 2 * k + 1))
    (hgoodb : ¬((b + s + k) % T < 2 * k + 1)) :
    (a + s) / T = (b + s) / T := by
  rcases le_total a b with h | h
  · exact same_bin_of_good_lower a b s T k hT hk h hba hgooda
  · exact (same_bin_of_good_lower b a s T k hT hk h hab hgoodb).symm

theorem log2_mul_two_pow (a k : ℕ) (ha : 0 < a) :
    Nat.log2 (a * 2 ^ k) = Nat.log2 a + k := by
  simp only [Nat.log2_eq_log_two]
  induction k with
  | zero => simp
  | succ k ih =>
      rw [pow_succ, ← mul_assoc, Nat.log_mul_base Nat.one_lt_two]
      · omega
      · exact mul_ne_zero (Nat.ne_of_gt ha) (pow_ne_zero _ (by decide))

theorem log2_le_add_of_le_mul_two_pow (a b k : ℕ)
    (ha : 0 < a) (hb : b ≤ a * 2 ^ k) :
    Nat.log2 b ≤ Nat.log2 a + k := by
  calc
    Nat.log2 b ≤ Nat.log2 (a * 2 ^ k) := by
      simpa only [Nat.log2_eq_log_two] using Nat.log_mono_right (b := 2) hb
    _ = Nat.log2 a + k := log2_mul_two_pow a k ha

variable {n : ℕ} {G : SimpleGraph (Fin n)}
open ryo.Planar.BagState

/-- Retained bags whose masses differ by at most a factor `2^k` share
their bin. This is the exact arithmetic implication used for auxiliary
neighbors after the low-ratio links have been marked. -/
theorem retained_same_bin_of_mass_comparison (S : State G)
    (T k : ℕ) (hT : 0 < T) (hk : k < T) (s : Fin T)
    {x y : Fin n} (hx : x ∈ S.active) (hy : y ∈ S.active)
    (hxy : S.mass x ≤ S.mass y * 2 ^ k)
    (hyx : S.mass y ≤ S.mass x * 2 ^ k)
    (hkeepx : x ∉ logBoundaryBags S T k s)
    (hkeepy : y ∉ logBoundaryBags S T k s) :
    (Nat.log2 (S.mass x) + s.val) / T =
      (Nat.log2 (S.mass y) + s.val) / T := by
  have hmx : 0 < S.mass x := by
    unfold State.mass
    exact Finset.sum_pos (fun u hu => by omega) (S.nonempty x hx)
  have hmy : 0 < S.mass y := by
    unfold State.mass
    exact Finset.sum_pos (fun u hu => by omega) (S.nonempty y hy)
  have hgoodx : ¬((Nat.log2 (S.mass x) + s.val + k) % T < 2 * k + 1) := by
    intro hbad
    exact hkeepx (Finset.mem_filter.mpr ⟨hx, by
      simpa [logBoundaryBags, boundaryBags, Nat.add_assoc, Nat.add_comm,
        Nat.add_left_comm] using hbad⟩)
  have hgoody : ¬((Nat.log2 (S.mass y) + s.val + k) % T < 2 * k + 1) := by
    intro hbad
    exact hkeepy (Finset.mem_filter.mpr ⟨hy, by
      simpa [logBoundaryBags, boundaryBags, Nat.add_assoc, Nat.add_comm,
        Nat.add_left_comm] using hbad⟩)
  exact same_bin_of_two_good _ _ s.val T k hT hk
    (log2_le_add_of_le_mul_two_pow _ _ k hmy hxy)
    (log2_le_add_of_le_mul_two_pow _ _ k hmx hyx)
    hgoodx hgoody

/-- After the boundary discard, every surviving auxiliary edge stays inside
one bin, provided old auxiliary edges satisfy the round's power-of-two
mass comparison. -/
theorem auxiliary_edge_same_bin_after_boundary (S : State G)
    (T k : ℕ) (hT : 0 < T) (hk : k < T) (s : Fin T)
    (hlocal : ∀ x y, S.auxiliary.Adj x y →
      S.mass x ≤ S.mass y * 2 ^ k)
    {x y : Fin n}
    (hxy : (S.discard (logBoundaryBags S T k s)).auxiliary.Adj x y) :
    (Nat.log2 (S.mass x) + s.val) / T =
      (Nat.log2 (S.mass y) + s.val) / T := by
  have h_old : S.auxiliary.Adj x y :=
    S.discard_auxiliary_le (logBoundaryBags S T k s) hxy
  have h_active :=
    (S.discard (logBoundaryBags S T k s)).auxiliary_adj_active hxy
  have hx : x ∈ S.active := (Finset.mem_sdiff.mp h_active.1).1
  have hy : y ∈ S.active := (Finset.mem_sdiff.mp h_active.2).1
  have hkeepx : x ∉ logBoundaryBags S T k s :=
    (Finset.mem_sdiff.mp h_active.1).2
  have hkeepy : y ∉ logBoundaryBags S T k s :=
    (Finset.mem_sdiff.mp h_active.2).2
  exact retained_same_bin_of_mass_comparison S T k hT hk s hx hy
    (hlocal x y h_old)
    (hlocal y x h_old.symm)
    hkeepx hkeepy

end ryo.Planar.BinBoundary
end Unit69
section Unit70
-- ryo.BagMarkComparable
open SimpleGraph
open scoped Classical
namespace ryo.Planar.BagState

variable {n : ℕ} {G : SimpleGraph (Fin n)}

theorem State.markComparable_marked_iff (S : State G) (k : ℕ)
    (x y : Fin n) :
    (S.markComparable k).marked.Adj x y ↔
      (quotient S.H S.active S.bag).Adj x y ∧
        S.mass x ≤ S.mass y * 2 ^ k ∧
        S.mass y ≤ S.mass x * 2 ^ k := Iff.rfl

theorem State.markComparable_preserves_old_marks (S : State G) (k : ℕ)
    (hcomp : ∀ x y, S.marked.Adj x y →
      S.mass x ≤ S.mass y * 2 ^ k) :
    S.marked ≤ (S.markComparable k).marked := by
  intro x y h
  exact ⟨S.marks h, hcomp x y h, hcomp y x h.symm⟩

theorem State.markComparable_auxiliary_mass_comparison (S : State G) (k : ℕ)
    (hconflict : ∀ x y, S.supportConflict.Adj x y →
      S.mass x ≤ S.mass y * 2 ^ k) :
    ∀ x y, (S.markComparable k).auxiliary.Adj x y →
      (S.markComparable k).mass x ≤
        (S.markComparable k).mass y * 2 ^ k := by
  intro x y h
  change (S.markComparable k).supportConflict.Adj x y ∨
    (S.markComparable k).marked.Adj x y at h
  rcases h with hc | hm
  · exact hconflict x y hc
  · exact hm.2.1

/-- Combining comparable marking and logarithmic boundary discard gives
the manuscript's same-bin property for every surviving auxiliary edge. -/
theorem State.markComparable_boundary_same_bin (S : State G)
    (T k : ℕ) (hT : 0 < T) (hk : k < T) (s : Fin T)
    (hconflict : ∀ x y, S.supportConflict.Adj x y →
      S.mass x ≤ S.mass y * 2 ^ k)
    {x y : Fin n}
    (hxy : ((S.markComparable k).discard
      (ryo.Planar.BinBoundary.logBoundaryBags (S.markComparable k) T k s)).auxiliary.Adj x y) :
    (Nat.log2 (S.mass x) + s.val) / T =
      (Nat.log2 (S.mass y) + s.val) / T := by
  exact ryo.Planar.BinBoundary.auxiliary_edge_same_bin_after_boundary
    (S.markComparable k) T k hT hk s
    (S.markComparable_auxiliary_mass_comparison k hconflict) hxy

end ryo.Planar.BagState
end Unit70
section Unit71
-- ryo.BagMultiCut
open SimpleGraph
open scoped Classical BigOperators
namespace ryo.Planar.BagState

variable {n : ℕ} {G : SimpleGraph (Fin n)}

theorem State.cutLinks_quotient (S : State G) (K : Set (Sym2 (Fin n))) :
    quotient (S.cutLinks K).H (S.cutLinks K).active (S.cutLinks K).bag =
      (quotient S.H S.active S.bag).deleteEdges K :=
  S.quotient_cutLinks_eq K

theorem State.cutLinks_mass (S : State G) (K : Set (Sym2 (Fin n))) (x : Fin n) :
    (S.cutLinks K).mass x = S.mass x := rfl

theorem State.quotient_link_supported_by_original (S : State G)
    {x y : Fin n} (hxy : (quotient S.H S.active S.bag).Adj x y) :
    ∃ u ∈ S.support x, ∃ v ∈ S.support y, G.Adj u v := by
  obtain ⟨_, hx, hy, u, hu, v, hv, huv⟩ := hxy
  exact ⟨u, S.contained x hx hu, v, S.contained y hy hv, S.surviving huv⟩

end ryo.Planar.BagState
end Unit71
section Unit72
-- ryo.MarkedDegree
open SimpleGraph
open scoped Classical BigOperators

namespace ryo.MarkedDegree

/- `M` is the marked graph after the light-link deletion. The sets of stable
vertices `V_r` and medium-bin vertices `S_i` in the grouping construction
must be frozen at their original stage, rather than recomputed after later
exception or instability deletions. -/

/-- Comparable masses and the retained-link threshold imply the one-sided
lower bound needed for the counting argument. -/
theorem lower_of_comparable {W : Type*} (M : SimpleGraph W)
    (mass : W → ℝ) (weight : W → W → ℝ)
    (A τ : ℝ) (hA : 1 ≤ A) (hτ : 0 ≤ τ)
    (hmass : ∀ x, 0 ≤ mass x)
    (hcomp : ∀ x y, M.Adj x y → mass x ≤ A * mass y)
    (hheavy : ∀ x y, M.Adj x y → τ * min (mass x) (mass y) ≤ weight x y)
    (x y : W) (hxy : M.Adj x y) : τ * mass x ≤ A * weight x y := by
  have hmin : mass x ≤ A * min (mass x) (mass y) := by
    rcases le_total (mass x) (mass y) with h | h
    · rw [min_eq_left h]
      nlinarith [hmass x]
    · rw [min_eq_right h]
      exact hcomp x y hxy
  calc
    τ * mass x ≤ τ * (A * min (mass x) (mass y)) :=
      mul_le_mul_of_nonneg_left hmin hτ
    _ = A * (τ * min (mass x) (mass y)) := by ring
    _ ≤ A * weight x y := mul_le_mul_of_nonneg_left (hheavy x y hxy) (by linarith)

/-- After light links have been cut, marked links of comparable endpoint mass
have bounded degree even if the original graph has unbounded degree. -/
theorem marked_degree_bound {W : Type*} [Fintype W] [DecidableEq W]
    (M : SimpleGraph W) (mass : W → ℝ) (weight : W → W → ℝ)
    (A τ : ℝ) (hA : 0 ≤ A)
    (hmass : ∀ x, 0 < mass x)
    (hweighted : ∀ x, (∑ y ∈ M.neighborFinset x, weight x y) ≤ mass x)
    (hlower : ∀ x y, M.Adj x y → τ * mass x ≤ A * weight x y)
    (x : W) :
    ((M.degree x : ℝ) * τ) ≤ A := by
  have hsum : (∑ y ∈ M.neighborFinset x, τ * mass x) ≤
      ∑ y ∈ M.neighborFinset x, A * weight x y := by
    apply Finset.sum_le_sum
    intro y hy
    exact hlower x y ((M.mem_neighborFinset x y).mp hy)
  have h : ((M.degree x : ℝ) * τ) * mass x ≤ A * mass x := by
    calc
      ((M.degree x : ℝ) * τ) * mass x =
          ∑ y ∈ M.neighborFinset x, τ * mass x := by
            simp [SimpleGraph.card_neighborFinset_eq_degree]
            ring
      _ ≤ ∑ y ∈ M.neighborFinset x, A * weight x y := hsum
      _ = A * ∑ y ∈ M.neighborFinset x, weight x y := by
        rw [← Finset.mul_sum]
      _ ≤ A * mass x := mul_le_mul_of_nonneg_left (hweighted x) hA
  exact le_of_mul_le_mul_right h (hmass x)

theorem marked_degree_of_threshold {W : Type*} [Fintype W] [DecidableEq W]
    (M : SimpleGraph W) (mass : W → ℝ) (weight : W → W → ℝ)
    (A τ : ℝ) (hA : 1 ≤ A) (hτ : 0 < τ)
    (hmass : ∀ x, 0 < mass x)
    (hweighted : ∀ x, (∑ y ∈ M.neighborFinset x, weight x y) ≤ mass x)
    (hcomp : ∀ x y, M.Adj x y → mass x ≤ A * mass y)
    (hheavy : ∀ x y, M.Adj x y → τ * min (mass x) (mass y) ≤ weight x y)
    (x : W) : ((M.degree x : ℝ) * τ) ≤ A := by
  apply marked_degree_bound M mass weight A τ (by linarith) hmass hweighted ?_ x
  intro a b hab
  exact lower_of_comparable M mass weight A τ hA hτ.le (fun v => (hmass v).le)
    hcomp hheavy a b hab

/-- An auxiliary adjacency is either a conflict or a marked link. -/
theorem auxiliary_degree_le_sum {W : Type*} [Fintype W] [DecidableEq W]
    (C M : SimpleGraph W) (x : W) :
    (C ⊔ M).degree x ≤ C.degree x + M.degree x := by
  have hsubset : (C ⊔ M).neighborFinset x ⊆
      C.neighborFinset x ∪ M.neighborFinset x := by
    intro y hy
    have hadj := ((C ⊔ M).mem_neighborFinset x y).mp hy
    rcases hadj with hC | hM
    · exact Finset.mem_union_left _ ((C.mem_neighborFinset x y).mpr hC)
    · exact Finset.mem_union_right _ ((M.mem_neighborFinset x y).mpr hM)
  calc
    (C ⊔ M).degree x = ((C ⊔ M).neighborFinset x).card := by
      rw [(C ⊔ M).card_neighborFinset_eq_degree]
    _ ≤ (C.neighborFinset x ∪ M.neighborFinset x).card := Finset.card_le_card hsubset
    _ ≤ (C.neighborFinset x).card + (M.neighborFinset x).card := Finset.card_union_le _ _
    _ = C.degree x + M.degree x := by
      rw [C.card_neighborFinset_eq_degree, M.card_neighborFinset_eq_degree]

/-- Real-valued version of the round's auxiliary degree estimate, avoiding
an arbitrary integer rounding convention. -/
theorem auxiliary_degree_bound {W : Type*} [Fintype W] [DecidableEq W]
    (C M : SimpleGraph W) (mass : W → ℝ) (weight : W → W → ℝ)
    (D : ℕ) (A τ : ℝ) (hA : 1 ≤ A) (hτ : 0 < τ)
    (hmass : ∀ x, 0 < mass x)
    (hweighted : ∀ x, (∑ y ∈ M.neighborFinset x, weight x y) ≤ mass x)
    (hcomp : ∀ x y, M.Adj x y → mass x ≤ A * mass y)
    (hheavy : ∀ x y, M.Adj x y → τ * min (mass x) (mass y) ≤ weight x y)
    (hconflict : ∀ x, C.degree x ≤ D)
    (x : W) : (((C ⊔ M).degree x : ℝ) * τ) ≤ (D : ℝ) * τ + A := by
  have hsup := auxiliary_degree_le_sum C M x
  have hmark := marked_degree_of_threshold M mass weight A τ hA hτ
    hmass hweighted hcomp hheavy x
  have hC := hconflict x
  have htotal : (C ⊔ M).degree x ≤ D + M.degree x := by omega
  have htotalR : ((C ⊔ M).degree x : ℝ) ≤ (D : ℝ) + M.degree x := by
    exact_mod_cast htotal
  nlinarith

/-- An integer cover of `A/τ` turns the real marked-degree estimate into
the uniform finite degree bound used for auxiliary balls. -/
theorem auxiliary_degree_le_of_integer_cover {W : Type*}
    [Fintype W] [DecidableEq W]
    (C M : SimpleGraph W) (mass : W → ℝ) (weight : W → W → ℝ)
    (D K : ℕ) (A τ : ℝ) (hA : 1 ≤ A) (hτ : 0 < τ)
    (hcover : A ≤ (K : ℝ) * τ)
    (hmass : ∀ x, 0 < mass x)
    (hweighted : ∀ x, (∑ y ∈ M.neighborFinset x, weight x y) ≤ mass x)
    (hcomp : ∀ x y, M.Adj x y → mass x ≤ A * mass y)
    (hheavy : ∀ x y, M.Adj x y → τ * min (mass x) (mass y) ≤ weight x y)
    (hconflict : ∀ x, C.degree x ≤ D)
    (x : W) : (C ⊔ M).degree x ≤ D + K := by
  have hb := auxiliary_degree_bound C M mass weight D A τ hA hτ
    hmass hweighted hcomp hheavy hconflict x
  have hm : ((C ⊔ M).degree x : ℝ) * τ ≤ ((D + K : ℕ) : ℝ) * τ := by
    push_cast
    nlinarith
  have hreal : ((C ⊔ M).degree x : ℝ) ≤ ((D + K : ℕ) : ℝ) :=
    (mul_le_mul_iff_of_pos_right hτ).mp hm
  exact_mod_cast hreal

end ryo.MarkedDegree
end Unit72
section Unit73
-- ryo.StateMarkedDegree
open SimpleGraph
open scoped Classical BigOperators
namespace ryo.Planar.BagState

/-- Active bags are disjoint and inactive labels have empty bags. -/
theorem State.activeBag_disjoint {n : ℕ} {G : SimpleGraph (Fin n)}
    (S : State G) :
    (Set.univ : Set (Fin n)).PairwiseDisjoint S.activeBag := by
  classical
  intro x _ y _ hxy
  change Disjoint (S.activeBag x) (S.activeBag y)
  by_cases hx : x ∈ S.active
  · by_cases hy : y ∈ S.active
    · simpa [State.activeBag, hx, hy] using S.disjoint x hx y hy hxy
    · simp [State.activeBag, hx, hy]
  · simp [State.activeBag, hx]

/-- Every surviving link incident to one active bag is charged to its
original-degree mass, including links whose other endpoint is inactive. -/
theorem State.activeBag_linkWeight_sum_le_mass {n : ℕ}
    {G : SimpleGraph (Fin n)} (S : State G) (x : Fin n)
    (hx : x ∈ S.active) :
    (∑ y : Fin n, ryo.BagMass.linkWeight S.H S.activeBag x y) ≤ S.mass x := by
  have h := ryo.BagMass.linkWeight_sum_le_original_mass
    G S.H S.surviving S.activeBag S.activeBag_disjoint x
  simpa [State.activeBag, hx, State.mass] using h

/-- In particular, the marked-link incidence sum is bounded by bag mass. -/
theorem State.marked_weight_sum_le_mass {n : ℕ}
    {G : SimpleGraph (Fin n)} (S : State G) (x : Fin n)
    (hx : x ∈ S.active) :
    (∑ y ∈ S.marked.neighborFinset x,
      ryo.BagMass.linkWeight S.H S.activeBag x y) ≤ S.mass x := by
  calc
    (∑ y ∈ S.marked.neighborFinset x,
      ryo.BagMass.linkWeight S.H S.activeBag x y) ≤
      ∑ y : Fin n, ryo.BagMass.linkWeight S.H S.activeBag x y := by
        apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        intro y hy _
        exact Nat.zero_le _
    _ ≤ S.mass x := S.activeBag_linkWeight_sum_le_mass x hx

/-- The actual bag state's marked edges, together with a bounded-degree
support-conflict graph, have a graph-order-independent degree bound. The
comparison and heavy-link hypotheses are round obligations. -/
theorem State.auxiliary_degree_le_of_marked_links {n : ℕ}
    {G : SimpleGraph (Fin n)} (S : State G)
    (C : SimpleGraph (Fin n)) (D K : ℕ) (A τ : ℝ)
    (hA : 1 ≤ A) (hτ : 0 < τ) (hcover : A ≤ (K : ℝ) * τ)
    (hconflict : ∀ x, C.degree x ≤ D)
    (hcomparison : ∀ x y, S.marked.Adj x y →
      (S.mass x : ℝ) ≤ A * (S.mass y : ℝ))
    (hheavy : ∀ x y, S.marked.Adj x y →
      τ * min (S.mass x : ℝ) (S.mass y : ℝ) ≤
        (ryo.BagMass.linkWeight S.H S.activeBag x y : ℝ))
    (x : Fin n) : (C ⊔ S.marked).degree x ≤ D + K := by
  classical
  let mass' : Fin n → ℝ := fun z => if z ∈ S.active then (S.mass z : ℝ) else 1
  let weight : Fin n → Fin n → ℝ := fun z y =>
    (ryo.BagMass.linkWeight S.H S.activeBag z y : ℝ)
  have hmass : ∀ z, 0 < mass' z := by
    intro z
    by_cases hz : z ∈ S.active
    · simp only [mass', if_pos hz]
      have hpos : 0 < S.mass z := by
        unfold State.mass
        exact Finset.sum_pos (fun u hu => by omega) (S.nonempty z hz)
      exact_mod_cast hpos
    · simp [mass', hz]
  have hweighted : ∀ z,
      (∑ y ∈ S.marked.neighborFinset z, weight z y) ≤ mass' z := by
    intro z
    by_cases hz : z ∈ S.active
    · have hs := S.marked_weight_sum_le_mass z hz
      simpa only [mass', weight, if_pos hz, Nat.cast_sum] using
        (show (∑ y ∈ S.marked.neighborFinset z,
          (ryo.BagMass.linkWeight S.H S.activeBag z y : ℝ)) ≤
          (S.mass z : ℝ) from by exact_mod_cast hs)
    · have hneigh : S.marked.neighborFinset z = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro y hy
        have h := S.marks ((S.marked.mem_neighborFinset z y).mp hy)
        exact hz h.2.1
      simp [hneigh, mass', hz]
  have hcomparison' : ∀ z y, S.marked.Adj z y →
      mass' z ≤ A * mass' y := by
    intro z y hzy
    have h := S.marks hzy
    simpa [mass', h.2.1, h.2.2.1] using hcomparison z y hzy
  have hheavy' : ∀ z y, S.marked.Adj z y →
      τ * min (mass' z) (mass' y) ≤ weight z y := by
    intro z y hzy
    have h := S.marks hzy
    simpa [mass', weight, h.2.1, h.2.2.1] using hheavy z y hzy
  exact ryo.MarkedDegree.auxiliary_degree_le_of_integer_cover C S.marked
    mass' weight D K A τ hA hτ hcover hmass hweighted
    hcomparison' hheavy' hconflict x
end ryo.Planar.BagState
end Unit73
section Unit74
-- ryo.BagRatioGap
open SimpleGraph
open scoped Classical
namespace ryo.Planar.BagState

variable {n : ℕ} {G : SimpleGraph (Fin n)}

theorem State.cutGap_mass (S : State G) (k B : ℕ) (x : Fin n) :
    (S.cutGap k B).mass x = S.mass x := rfl

/-- A surviving quotient link cannot lie inside the selected gap. -/
theorem State.cutGap_not_gap (S : State G) (k B : ℕ)
    {x y : Fin n}
    (hxy : (quotient (S.cutGap k B).H (S.cutGap k B).active
      (S.cutGap k B).bag).Adj x y) :
    ¬gapRatio S (2 ^ k) B x y := by
  have hq := S.cutLinks_quotient (gapPairs S (2 ^ k) B)
  change (quotient (S.cutLinks (gapPairs S (2 ^ k) B)).H
    (S.cutLinks (gapPairs S (2 ^ k) B)).active
    (S.cutLinks (gapPairs S (2 ^ k) B)).bag).Adj x y at hxy
  rw [hq] at hxy
  have hnot : s(x, y) ∉ gapPairs S (2 ^ k) B :=
    (SimpleGraph.deleteEdges_adj.mp hxy).2
  have hold : (quotient S.H S.active S.bag).Adj x y :=
    (SimpleGraph.deleteEdges_adj.mp hxy).1
  intro hgap
  exact hnot ⟨x, y, rfl, hold, hgap⟩

/-- If a link survives the gap cut but is not low-ratio marked, its larger
endpoint is at least `B` times its smaller endpoint. -/
theorem State.cutGap_unmarked_heavy (S : State G) (k B : ℕ)
    {x y : Fin n}
    (hxy : (quotient (S.cutGap k B).H (S.cutGap k B).active
      (S.cutGap k B).bag).Adj x y)
    (hnot : ¬((S.cutGap k B).markComparable k).marked.Adj x y) :
    B * min (S.mass x) (S.mass y) ≤ max (S.mass x) (S.mass y) := by
  have hpow : 1 ≤ 2 ^ k := by
    have hp : 0 < 2 ^ k := pow_pos (by decide) _
    omega
  have hcomp : ¬(S.mass x ≤ S.mass y * 2 ^ k ∧
      S.mass y ≤ S.mass x * 2 ^ k) := by
    intro hc
    exact hnot ⟨hxy, by simpa [State.cutGap_mass] using hc.1,
      by simpa [State.cutGap_mass] using hc.2⟩
  have hnogap := S.cutGap_not_gap k B hxy
  rcases le_total (S.mass x) (S.mass y) with hle | hle
  · have hsmall : S.mass x ≤ S.mass y * 2 ^ k := by
      nlinarith [Nat.zero_le (S.mass y)]
    have hlarge : 2 ^ k * S.mass x < S.mass y := by
      have hnotlarge : ¬S.mass y ≤ S.mass x * 2 ^ k :=
        fun hh => hcomp ⟨hsmall, hh⟩
      simpa only [Nat.mul_comm] using Nat.lt_of_not_ge hnotlarge
    have hratio : B * S.mass x ≤ S.mass y := by
      by_contra hbad
      exact hnogap (Or.inl ⟨hlarge, by omega⟩)
    simpa [min_eq_left hle, max_eq_right hle] using hratio
  · have hsmall : S.mass y ≤ S.mass x * 2 ^ k := by
      nlinarith [Nat.zero_le (S.mass x)]
    have hlarge : 2 ^ k * S.mass y < S.mass x := by
      have hnotlarge : ¬S.mass x ≤ S.mass y * 2 ^ k :=
        fun hh => hcomp ⟨hh, hsmall⟩
      simpa only [Nat.mul_comm] using Nat.lt_of_not_ge hnotlarge
    have hratio : B * S.mass y ≤ S.mass x := by
      by_contra hbad
      exact hnogap (Or.inr ⟨hlarge, by omega⟩)
    simpa [min_eq_right hle, max_eq_left hle] using hratio

end ryo.Planar.BagState
end Unit74
section Unit80
-- ryo.StateLightCut
open SimpleGraph Finset
open scoped Classical BigOperators
namespace ryo.Planar.BagState

variable {n : ℕ} {G : SimpleGraph (Fin n)}

theorem State.lightPairs_iff (S : State G) (τ : ℝ) (x y : Fin n) :
    s(x, y) ∈ S.lightPairs τ ↔
      (quotient S.H S.active S.bag).Adj x y ∧
      (ryo.BagMass.linkWeight S.H S.activeBag x y : ℝ) <
        τ * min (S.mass x : ℝ) (S.mass y : ℝ) := by
  simp [State.lightPairs, State.linkWeightSym, State.minMassWeight,
    SimpleGraph.mem_edgeSet]

end ryo.Planar.BagState
end Unit80
section Unit82
-- ryo.BagPreRound
open SimpleGraph
open scoped Classical BigOperators
namespace ryo.Planar.BagState

variable {n : ℕ} {G : SimpleGraph (Fin n)}

theorem State.preRound_mass (S : State G)
    (τ : ℝ) (k B T : ℕ) (s : Fin T) (x : Fin n) :
    (S.preRound τ k B T s).mass x = S.mass x := rfl

/-- The support-conflict graph cannot gain edges in the cut, mark or discard
stages. -/
theorem State.preRound_conflict_le (S : State G)
    (τ : ℝ) (k B T : ℕ) (s : Fin T) :
    (S.preRound τ k B T s).supportConflict ≤ S.supportConflict := by
  let X := S.cutLinks (S.lightPairs τ)
  let Y := X.cutGap k B
  let Z := Y.markComparable k
  change (Z.discard (ryo.Planar.BinBoundary.logBoundaryBags Z T k s)).supportConflict ≤
    S.supportConflict
  have h := Z.discard_supportConflict_le
    (ryo.Planar.BinBoundary.logBoundaryBags Z T k s)
  exact le_trans h (by
    change S.supportConflict ≤ S.supportConflict
    exact le_refl _)

theorem State.preRound_conflict_degree_le (S : State G)
    (τ : ℝ) (k B T : ℕ) (s : Fin T) (D : ℕ)
    (hD : ∀ x, S.supportConflict.degree x ≤ D) :
    ∀ x, (S.preRound τ k B T s).supportConflict.degree x ≤ D := by
  intro x
  exact ((S.preRound τ k B T s).supportConflict.degree_le_of_le
    (S.preRound_conflict_le τ k B T s)).trans (hD x)

/-- After the logarithmic boundary discard, auxiliary neighbors have the
same old-state mass bin. This is the geometric invariant needed by target
selection. -/
theorem State.preRound_auxiliary_same_bin (S : State G)
    (τ : ℝ) (k B T : ℕ) (s : Fin T)
    (hT : 0 < T) (hk : k < T)
    (hcompare : ∀ x y, S.supportConflict.Adj x y →
      S.mass x ≤ S.mass y * 2 ^ k)
    {x y : Fin n}
    (hxy : (S.preRound τ k B T s).auxiliary.Adj x y) :
    (Nat.log2 (S.mass x) + s.val) / T =
      (Nat.log2 (S.mass y) + s.val) / T := by
  let X := S.cutLinks (S.lightPairs τ)
  let Y := X.cutGap k B
  have hY : ∀ x y, Y.supportConflict.Adj x y →
      Y.mass x ≤ Y.mass y * 2 ^ k := by
    simpa [Y, X, State.cutGap, State.cutLinks, State.supportConflict,
      State.mass] using hcompare
  change ((Y.markComparable k).discard
    (ryo.Planar.BinBoundary.logBoundaryBags (Y.markComparable k) T k s)).auxiliary.Adj x y at hxy
  exact Y.markComparable_boundary_same_bin T k hT hk s hY hxy

/-- Every surviving unmarked link of the actual pre-round state lies beyond
its selected ratio gap. The boundary discard does not create a new link or
remove a surviving mark. -/
theorem State.preRound_unmarked_heavy (S : State G)
    (τ : ℝ) (k B T : ℕ) (s : Fin T)
    {x y : Fin n}
    (hxy : (quotient (S.preRound τ k B T s).H
      (S.preRound τ k B T s).active
      (S.preRound τ k B T s).bag).Adj x y)
    (hnot : ¬(S.preRound τ k B T s).marked.Adj x y) :
    B * min (S.mass x) (S.mass y) ≤ max (S.mass x) (S.mass y) := by
  let X := S.cutLinks (S.lightPairs τ)
  let Y := X.cutGap k B
  let Z := Y.markComparable k
  let R := ryo.Planar.BinBoundary.logBoundaryBags Z T k s
  change (quotient (Z.discard R).H (Z.discard R).active
    (Z.discard R).bag).Adj x y at hxy
  change ¬(Z.discard R).marked.Adj x y at hnot
  obtain ⟨hne, hx, hy, u, hu, v, hv, huv⟩ := hxy
  have hY : (quotient Y.H Y.active Y.bag).Adj x y := by
    exact ⟨hne, (Finset.mem_sdiff.mp hx).1,
      (Finset.mem_sdiff.mp hy).1, u, hu, v, hv, huv.1⟩
  have hnotY : ¬(Y.markComparable k).marked.Adj x y := by
    intro hm
    exact hnot ((Z.discard_marked_iff R x y).mpr ⟨hm, hx, hy⟩)
  have hheavy := X.cutGap_unmarked_heavy k B hY hnotY
  simpa [X, State.cutLinks_mass] using hheavy

end ryo.Planar.BagState
end Unit82
section Unit83
-- ryo.StateLinkWeightPersistence
open SimpleGraph
open scoped Classical BigOperators
namespace ryo.Planar.BagState

variable {n : ℕ} {G : SimpleGraph (Fin n)}

/-- Cutting a set of quotient links leaves the surviving-edge weight of
any other active bag pair exactly unchanged. -/
theorem State.cutLinks_linkWeight_eq_of_not_mem (S : State G)
    (K : Set (Sym2 (Fin n))) {x y : Fin n}
    (hx : x ∈ S.active) (hy : y ∈ S.active)
    (hnot : s(x,y) ∉ K) :
    ryo.BagMass.linkWeight (S.cutLinks K).H (S.cutLinks K).activeBag x y =
      ryo.BagMass.linkWeight S.H S.activeBag x y := by
  classical
  unfold ryo.BagMass.linkWeight
  simp only [State.activeBag, State.cutLinks, hx, hy, if_pos]
  apply Finset.sum_congr rfl
  intro u hu
  apply congrArg Finset.card
  ext v
  simp only [Finset.mem_filter]
  constructor
  · rintro ⟨hv, huv⟩
    exact ⟨hv, (SimpleGraph.deleteEdges_adj.mp huv).1⟩
  · rintro ⟨hv, huv⟩
    refine ⟨hv, SimpleGraph.deleteEdges_adj.mpr ⟨huv, ?_⟩⟩
    intro hcut
    exact hnot ((S.cutLinksEdges_iff K hx hy hu hv).mp hcut)

/-- Discarding bags leaves each link weight between two retained bags
unchanged, even though all incident edges to removed bags are deleted. -/
theorem State.discard_linkWeight_eq_of_active (S : State G)
    (R : Finset (Fin n)) {x y : Fin n}
    (hx : x ∈ S.active \ R) (hy : y ∈ S.active \ R) :
    ryo.BagMass.linkWeight (S.discard R).H (S.discard R).activeBag x y =
      ryo.BagMass.linkWeight S.H S.activeBag x y := by
  classical
  unfold ryo.BagMass.linkWeight
  have hxa : x ∈ S.active := (Finset.mem_sdiff.mp hx).1
  have hya : y ∈ S.active := (Finset.mem_sdiff.mp hy).1
  simp only [State.activeBag, State.discard, hx, hy, hxa, hya, if_pos]
  apply Finset.sum_congr rfl
  intro u hu
  apply congrArg Finset.card
  ext v
  simp only [Finset.mem_filter]
  constructor
  · rintro ⟨hv, huv⟩
    exact ⟨hv, huv.1⟩
  · rintro ⟨hv, huv⟩
    refine ⟨hv, ⟨huv, ?_, ?_⟩⟩
    · exact Finset.mem_biUnion.mpr ⟨x, hx, hu⟩
    · exact Finset.mem_biUnion.mpr ⟨y, hy, hv⟩

/-- Every link surviving the light-link cut has the promised lower weight
threshold, now measured in the actual cut state. -/
theorem State.light_cut_survivor_heavy (S : State G) (τ : ℝ)
    {x y : Fin n}
    (hxy : (quotient (S.cutLinks (S.lightPairs τ)).H
      (S.cutLinks (S.lightPairs τ)).active
      (S.cutLinks (S.lightPairs τ)).bag).Adj x y) :
    τ * min ((S.cutLinks (S.lightPairs τ)).mass x : ℝ)
        ((S.cutLinks (S.lightPairs τ)).mass y : ℝ) ≤
      (ryo.BagMass.linkWeight
        (S.cutLinks (S.lightPairs τ)).H
        (S.cutLinks (S.lightPairs τ)).activeBag x y : ℝ) := by
  let X := S.cutLinks (S.lightPairs τ)
  have hq := S.cutLinks_quotient (S.lightPairs τ)
  change (quotient X.H X.active X.bag).Adj x y at hxy
  rw [hq] at hxy
  have hpre := (SimpleGraph.deleteEdges_adj.mp hxy).1
  have hnot := (SimpleGraph.deleteEdges_adj.mp hxy).2
  have hx : x ∈ S.active := hpre.2.1
  have hy : y ∈ S.active := hpre.2.2.1
  have hweight : τ * min (S.mass x : ℝ) (S.mass y : ℝ) ≤
      (ryo.BagMass.linkWeight S.H S.activeBag x y : ℝ) := by
    by_contra hbad
    have hlt : (ryo.BagMass.linkWeight S.H S.activeBag x y : ℝ) <
        τ * min (S.mass x : ℝ) (S.mass y : ℝ) := lt_of_not_ge hbad
    have hsym : (ryo.BagMass.linkWeight S.H S.activeBag x y : ℝ) =
        S.linkWeightSym s(x,y) := by
      simp [State.linkWeightSym]
    exact hnot ((S.lightPairs_iff τ x y).mpr ⟨hpre, by simpa [hsym] using hlt⟩)
  rw [S.cutLinks_linkWeight_eq_of_not_mem (S.lightPairs τ) hx hy hnot]
  simpa only [State.cutLinks_mass] using hweight

end ryo.Planar.BagState
end Unit83
section Unit84
-- ryo.BagPreRoundHeavy
open SimpleGraph
open scoped Classical BigOperators
namespace ryo.Planar.BagState

variable {n : ℕ} {G : SimpleGraph (Fin n)}

/-- Every marked link of the actual pre-round state retains the heavy-link
threshold after the ratio-gap cut and boundary discard. Both later operations
preserve the surviving-edge weight of pairs that remain linked. -/
theorem State.preRound_marked_heavy (S : State G)
    (τ : ℝ) (k B T : ℕ) (s : Fin T)
    {x y : Fin n}
    (hxy : (S.preRound τ k B T s).marked.Adj x y) :
    τ * min ((S.preRound τ k B T s).mass x : ℝ)
        ((S.preRound τ k B T s).mass y : ℝ) ≤
      (ryo.BagMass.linkWeight
        (S.preRound τ k B T s).H
        (S.preRound τ k B T s).activeBag x y : ℝ) := by
  let X := S.cutLinks (S.lightPairs τ)
  let Y := X.cutGap k B
  let Z := Y.markComparable k
  let R := ryo.Planar.BinBoundary.logBoundaryBags Z T k s
  change (Z.discard R).marked.Adj x y at hxy
  have hmark : Z.marked.Adj x y := (Z.discard_marked_iff R x y).mp hxy |>.1
  have hx : x ∈ Z.active \ R := (Z.discard_marked_iff R x y).mp hxy |>.2.1
  have hy : y ∈ Z.active \ R := (Z.discard_marked_iff R x y).mp hxy |>.2.2
  have hYQ : (quotient Y.H Y.active Y.bag).Adj x y := Z.marks hmark
  have hYcut := X.cutLinks_quotient (gapPairs X (2 ^ k) B)
  change (quotient (X.cutLinks (gapPairs X (2 ^ k) B)).H
    (X.cutLinks (gapPairs X (2 ^ k) B)).active
    (X.cutLinks (gapPairs X (2 ^ k) B)).bag).Adj x y at hYQ
  rw [hYcut] at hYQ
  have hXQ := (SimpleGraph.deleteEdges_adj.mp hYQ).1
  have hnotgap := (SimpleGraph.deleteEdges_adj.mp hYQ).2
  have hxX : x ∈ X.active := hXQ.2.1
  have hyX : y ∈ X.active := hXQ.2.2.1
  have hheavy := S.light_cut_survivor_heavy τ hXQ
  have hgapweight := X.cutLinks_linkWeight_eq_of_not_mem
    (gapPairs X (2 ^ k) B) hxX hyX hnotgap
  change ryo.BagMass.linkWeight Y.H Y.activeBag x y =
    ryo.BagMass.linkWeight X.H X.activeBag x y at hgapweight
  have hdiscardweight := Z.discard_linkWeight_eq_of_active R hx hy
  calc
    τ * min ((S.preRound τ k B T s).mass x : ℝ)
        ((S.preRound τ k B T s).mass y : ℝ) =
      τ * min (X.mass x : ℝ) (X.mass y : ℝ) := rfl
    _ ≤ (ryo.BagMass.linkWeight X.H X.activeBag x y : ℝ) := hheavy
    _ = (ryo.BagMass.linkWeight Y.H Y.activeBag x y : ℝ) := by
      exact_mod_cast hgapweight.symm
    _ = (ryo.BagMass.linkWeight
        (S.preRound τ k B T s).H
        (S.preRound τ k B T s).activeBag x y : ℝ) := by
      exact_mod_cast hdiscardweight.symm

/-- The concrete cut-mark-discard stage has a graph-order-independent
auxiliary degree bound. The integer `K` covers the ratio `2^k/τ`. -/
theorem State.preRound_auxiliary_degree_le (S : State G)
    (τ : ℝ) (hτ : 0 < τ) (k B T : ℕ) (s : Fin T)
    (D K : ℕ)
    (hD : ∀ x, S.supportConflict.degree x ≤ D)
    (hcover : (2 ^ k : ℝ) ≤ (K : ℝ) * τ) :
    ∀ x, (S.preRound τ k B T s).auxiliary.degree x ≤ D + K := by
  let Q := S.preRound τ k B T s
  let X := S.cutLinks (S.lightPairs τ)
  let Y := X.cutGap k B
  let Z := Y.markComparable k
  let R := ryo.Planar.BinBoundary.logBoundaryBags Z T k s
  have hcomp : ∀ x y, Q.marked.Adj x y →
      (Q.mass x : ℝ) ≤ (2 ^ k : ℝ) * (Q.mass y : ℝ) := by
    intro x y hxy
    have hZ : Z.marked.Adj x y := (Z.discard_marked_iff R x y).mp hxy |>.1
    have hnat := (Y.markComparable_marked_iff k x y).mp hZ |>.2.1
    change (Y.mass x : ℝ) ≤ (2 ^ k : ℝ) * (Y.mass y : ℝ)
    exact_mod_cast (by simpa only [Nat.mul_comm] using hnat)
  have hheavy : ∀ x y, Q.marked.Adj x y →
      τ * min (Q.mass x : ℝ) (Q.mass y : ℝ) ≤
        (ryo.BagMass.linkWeight Q.H Q.activeBag x y : ℝ) := by
    intro x y hxy
    exact S.preRound_marked_heavy τ k B T s hxy
  have hC : ∀ x, Q.supportConflict.degree x ≤ D :=
    S.preRound_conflict_degree_le τ k B T s D hD
  have hA : (1 : ℝ) ≤ (2 ^ k : ℝ) := by
    exact_mod_cast (Nat.one_le_two_pow : 1 ≤ 2 ^ k)
  intro x
  have hdegree : Q.auxiliary.degree x =
      (Q.supportConflict ⊔ Q.marked).degree x := by
    rw [← Q.auxiliary.card_neighborFinset_eq_degree,
      ← (Q.supportConflict ⊔ Q.marked).card_neighborFinset_eq_degree]
    congr 1
    ext y
    exact (Q.auxiliary.mem_neighborFinset x y).trans
      ((Q.supportConflict ⊔ Q.marked).mem_neighborFinset x y).symm
  rw [hdegree]
  exact Q.auxiliary_degree_le_of_marked_links
    Q.supportConflict D K (2 ^ k : ℝ) τ hA hτ hcover hC
    hcomp hheavy x

end ryo.Planar.BagState
end Unit84
section Unit88
-- ryo.BagPreRoundLocalComparison
open SimpleGraph Finset
open scoped Classical BigOperators
namespace ryo.Planar.BagState

variable {n : ℕ} {G : SimpleGraph (Fin n)}

/-- A comparison bound on intersecting old supports becomes a local mass
comparison on every auxiliary edge of the actual pre-round state. -/
theorem State.preRound_auxiliary_mass_comparison (S : State G)
    (τ : ℝ) (k B T : ℕ) (s : Fin T)
    (hcompare : ∀ x y, S.supportConflict.Adj x y →
      S.mass x ≤ S.mass y * 2 ^ k) :
    ∀ x y, (S.preRound τ k B T s).auxiliary.Adj x y →
      (S.preRound τ k B T s).mass x ≤
        2 ^ k * (S.preRound τ k B T s).mass y := by
  let X := S.cutLinks (S.lightPairs τ)
  let Y := X.cutGap k B
  let Z := Y.markComparable k
  let R := ryo.Planar.BinBoundary.logBoundaryBags Z T k s
  have hY : ∀ x y, Y.supportConflict.Adj x y →
      Y.mass x ≤ Y.mass y * 2 ^ k := by
    simpa [Y, X, State.cutGap, State.cutLinks, State.supportConflict,
      State.mass] using hcompare
  have hZ := Y.markComparable_auxiliary_mass_comparison k hY
  have hR := Z.discard_preserves_auxiliary_mass_comparison R (2 ^ k)
    (by
      intro x y hxy
      simpa only [Nat.mul_comm] using hZ x y hxy)
  simpa only [State.preRound, X, Y, Z, R] using hR

end ryo.Planar.BagState
end Unit88
section Unit91
-- ryo.ExceptionalLayerCoverage
open SimpleGraph Finset
open scoped Classical BigOperators
namespace ryo.Planar.ExceptionalActualCenters

open ryo.Planar.BagState

/-- Every active bag has positive original-degree mass. -/
theorem active_mass_pos {n : ℕ} {G : SimpleGraph (Fin n)}
    (S : State G) {x : Fin n} (hx : x ∈ S.active) :
    0 < S.mass x := by
  exact Finset.sum_pos (fun v hv => by omega) (S.nonempty x hx)

theorem active_has_layer {n : ℕ} {G : SimpleGraph (Fin n)}
    (S : State G) {x : Fin n} (hx : x ∈ S.active) :
    let j := Nat.log2 (S.mass x)
    j < scaleCount S ∧ 2 ^ j ≤ S.mass x ∧ S.mass x < 2 * 2 ^ j := by
  let j := Nat.log2 (S.mass x)
  have hm : S.mass x ≠ 0 := (active_mass_pos S hx).ne'
  have hbelow : 2 ^ j ≤ S.mass x := Nat.log2_self_le hm
  have habove := Nat.lt_pow_succ_log_self (by omega : 1 < 2) (S.mass x)
  rw [← Nat.log2_eq_log_two] at habove
  have hpow : S.mass x < 2 * 2 ^ j := by
    simpa only [j, pow_succ, Nat.mul_comm] using habove
  have hsup : j ≤ S.active.sup (fun y => Nat.log2 (S.mass y)) := by
    simpa only [j] using
      (Finset.le_sup (f := fun y => Nat.log2 (S.mass y)) hx)
  exact ⟨by dsimp [scaleCount]; omega, hbelow, hpow⟩

/-- The finite union used by `discardExceptional` includes every active
center that has four eligible targets at its own dyadic mass scale. -/
theorem eligible_center_is_discarded {n : ℕ} {G : SimpleGraph (Fin n)}
    (S : State G) (r A B : ℕ) {x : Fin n} (hx : x ∈ S.active)
    (hw : HasFourTargets S r A B (Nat.log2 (S.mass x)) x) :
    x ∈ (Finset.range (scaleCount S)).biUnion (centers S r A B) := by
  classical
  let j := Nat.log2 (S.mass x)
  obtain ⟨hj, hlo, hhi⟩ := active_has_layer S hx
  exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_range.mpr hj,
    Finset.mem_filter.mpr ⟨hx, hlo, hhi, hw⟩⟩

end ryo.Planar.ExceptionalActualCenters
end Unit91
section Unit93
-- ryo.ExceptionalUpwardCoverage
open SimpleGraph Finset
open scoped Classical BigOperators
namespace ryo.Planar.ExceptionalActualCenters

open ryo.Planar.BagState

def HasFourUpwardTargets {n : ℕ} {G : SimpleGraph (Fin n)}
    (Q : State G) (r : ℕ) (x : Fin n) : Prop :=
  ∃ I : Finset (Fin n),
    Q.supportConflict.IsIndepSet (I : Set (Fin n)) ∧ I.card = 4 ∧
    ∀ y ∈ I, y ∈ ryo.StableTargets.targets Q.auxiliary
      (upward Q) r x

/-- Upward links and local mass comparison imply the dyadic heavy-target
condition used by the planar exceptional-center count. -/
theorem upward_four_implies_heavy_four {n : ℕ} {G : SimpleGraph (Fin n)}
    (Q : State G) (r A B j : ℕ) (hA : 1 ≤ A)
    (hlocal : ∀ z t, Q.auxiliary.Adj z t → Q.mass z ≤ A * Q.mass t)
    (hheavy : ∀ z y, upward Q z y → B * Q.mass z ≤ Q.mass y)
    (x : Fin n) (hlayer : 2 ^ j ≤ Q.mass x)
    (hfour : HasFourUpwardTargets Q r x) :
    HasFourTargets Q r A B j x := by
  obtain ⟨I, hIind, hIcard, hIup⟩ := hfour
  refine ⟨I, hIind, hIcard, ?_⟩
  intro y hy
  obtain ⟨z, hxz, hzup⟩ := hIup y hy
  have hmass := ryo.TargetCapacity.mass_growth_of_within
    Q.auxiliary Q.mass A r hA hlocal x z hxz
  have hB := hheavy z y hzup
  have htarget : B * 2 ^ j ≤ A ^ r * Q.mass y := by
    calc
      B * 2 ^ j ≤ B * Q.mass x := Nat.mul_le_mul_left B hlayer
      _ ≤ B * (A ^ r * Q.mass z) := Nat.mul_le_mul_left B hmass
      _ = A ^ r * (B * Q.mass z) := by ring
      _ ≤ A ^ r * Q.mass y := Nat.mul_le_mul_left (A ^ r) hB
  exact ⟨hzup.1.2.2.1, htarget, ⟨z, hxz, hzup.1⟩⟩

/-- Every manuscript-style four-upward-target center is removed by the
finite heavy-witness discard, provided the state has the same local mass
comparison and all its upward links meet the selected gap threshold. -/
theorem upward_center_is_discarded {n : ℕ} {G : SimpleGraph (Fin n)}
    (Q : State G) (r A B : ℕ) (hA : 1 ≤ A)
    (hlocal : ∀ z t, Q.auxiliary.Adj z t → Q.mass z ≤ A * Q.mass t)
    (hheavy : ∀ z y, upward Q z y → B * Q.mass z ≤ Q.mass y)
    (x : Fin n) (hx : x ∈ Q.active)
    (hfour : HasFourUpwardTargets Q r x) :
    x ∈ (Finset.range (scaleCount Q)).biUnion (centers Q r A B) := by
  have hlayer := (active_has_layer Q hx).2.1
  exact eligible_center_is_discarded Q r A B hx
    (upward_four_implies_heavy_four Q r A B (Nat.log2 (Q.mass x))
      hA hlocal hheavy x hlayer hfour)

end ryo.Planar.ExceptionalActualCenters
end Unit93
section Unit94
-- ryo.TargetChoice
open SimpleGraph
open scoped Classical
namespace ryo.Planar.TargetChoice

open ryo.Planar.BagState
open ryo.Planar.ChoiceFamily
open ryo.TargetOverlapCount

theorem highestTargets_spec {n : ℕ} {G : SimpleGraph (Fin n)}
    (S : State G) (r : ℕ) (bin : Fin n → ℕ) (bit : ℕ → Bool)
    (x : Fin n) :
    (highestTargets S r bin bit x).Nonempty ↔
      (candidates S r bin bit x).Nonempty := by
  classical
  let A := candidates S r bin bit x
  change (if h : A.Nonempty then
      A.filter (fun t => bin t = (A.image bin).max' (h.image bin))
    else ∅).Nonempty ↔ A.Nonempty
  by_cases hA : A.Nonempty
  · simp only [dif_pos hA]
    constructor
    · intro _
      exact hA
    · intro _
      obtain ⟨t, ht, htm⟩ := Finset.mem_image.mp
        (Finset.max'_mem (A.image bin) (hA.image bin))
      exact ⟨t, Finset.mem_filter.mpr ⟨ht, htm⟩⟩
  · simp [hA]

theorem highestTargets_reachable {n : ℕ} {G : SimpleGraph (Fin n)}
    (S : State G) (r : ℕ) (bin : Fin n → ℕ) (bit : ℕ → Bool)
    (x t : Fin n) (ht : t ∈ highestTargets S r bin bit x) :
    t ∈ ryo.StableTargets.targets S.auxiliary
      (fun z q => (quotient S.H S.active S.bag).Adj z q) r x ∧
      bit (bin t) = true ∧ t ∈ S.active := by
  classical
  let A := candidates S r bin bit x
  by_cases hA : A.Nonempty
  · have htA : t ∈ A := (Finset.mem_filter.mp
      (show t ∈ A.filter (fun q => bin q = (A.image bin).max' (hA.image bin)) from
        by simpa [highestTargets, A, hA] using ht)).1
    have hspec := (Finset.mem_filter.mp htA).2
    obtain ⟨z, hxz, hz⟩ := hspec.1
    exact ⟨⟨z, hxz, hz.1⟩, hspec.2, hz.1.2.2.1⟩
  · simp [highestTargets, A, hA] at ht

/-- The selected target really is reached by an upward, unmarked link
from the frozen auxiliary ball. -/
theorem highestTargets_upward {n : ℕ} {G : SimpleGraph (Fin n)}
    (S : State G) (r : ℕ) (bin : Fin n → ℕ) (bit : ℕ → Bool)
    (x t : Fin n) (ht : t ∈ highestTargets S r bin bit x) :
    t ∈ ryo.StableTargets.targets S.auxiliary
      (ryo.Planar.ExceptionalActualCenters.upward S) r x := by
  classical
  let A := candidates S r bin bit x
  by_cases hA : A.Nonempty
  · have htA : t ∈ A := (Finset.mem_filter.mp
      (show t ∈ A.filter (fun q => bin q = (A.image bin).max' (hA.image bin)) from
        by simpa [highestTargets, A, hA] using ht)).1
    exact (Finset.mem_filter.mp htA).2.1
  · simp [highestTargets, A, hA] at ht

/-- The highest one-bit target-bin rule supplies the finite choice data for
simultaneous corridor grouping whenever its candidate set is nonempty on
the retained sources. The random round must still establish retention,
stability, the bin estimates, and locality. -/
theorem group_by_highest_targets {n : ℕ} {G : SimpleGraph (Fin n)}
    (old live : State G) (r : ℕ)
    (bin : Fin n → ℕ) (bit : ℕ → Bool)
    (R B : Finset (Fin n)) (L : SimpleGraph (Fin n))
    (hsupport : live.support = old.support)
    (hRold : R ⊆ old.active) (hRlive : R ⊆ live.active)
    (hcandidates : ∀ x ∈ R, (candidates old r bin bit x).Nonempty)
    (hL : L ≤ quotient live.H live.active live.bag)
    (hB : B ⊆ live.active) (hBaway : Disjoint B R) :
    let choice := highestTargets old r bin bit
    let I := indices R choice
    let U := others R choice
    let src := fun i => (insert i (U i)).biUnion
      (ryo.StableCorridors.corridor old.auxiliary old.support r)
    ∃ (Q : State G) (f : Fin n → Fin n),
      Q.H = live.H ∧
      Q.active = I ∪ (live.active \ R) ∧
      (∀ i ∈ I,
        Q.support i = groupSupport src choice live.support i ∧
        Q.mass i = live.mass i + ∑ x ∈ U i, live.mass x) ∧
      (∀ b ∈ B, Q.support b = live.support b ∧ Q.mass b = live.mass b) ∧
      (∀ p, p ∉ R → f p = p) ∧
      (∀ i ∈ I, ∀ p ∈ insert i (U i), f p = i) ∧
      (∀ p q, live.marked.Adj p q → f p ≠ f q → Q.marked.Adj (f p) (f q)) ∧
      (∀ p q, L.Adj p q → f p ≠ f q → Q.marked.Adj (f p) (f q)) ∧
      (∀ p ∈ live.active, f p ∈ Q.active ∧ live.bag p ⊆ Q.bag (f p)) ∧
      Q.marked = ryo.Planar.BagState.MarkedPushforward.pushMarked
        (live.marked ⊔ L) f := by
  classical
  exact group_equal_choices old live r R B (highestTargets old r bin bit) L
    hsupport hRold hRlive
    (fun x hx => (highestTargets_spec old r bin bit x).2 (hcandidates x hx))
    (by
      intro x hx t ht
      exact (highestTargets_reachable old r bin bit x t ht).2.2)
    (by
      intro x hx t ht
      exact (highestTargets_reachable old r bin bit x t ht).1)
    hL hB hBaway

end ryo.Planar.TargetChoice
end Unit94
section Unit102
-- ryo.ChoiceCount
/-! The deterministic degeneracy count used in the target-choice argument
for TCS500 #172. The edge-count-to-degeneracy step is proved below. -/

namespace ryo.Planar.ChoiceCount

open Finset
open scoped Classical

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)

noncomputable def cliques (S : Finset V) : Finset (Finset V) :=
  S.powerset.filter fun C => C.Nonempty ∧ G.IsClique (C : Set V)

omit [Fintype V] in
private theorem clique_mem {S C : Finset V} :
    C ∈ cliques G S ↔ C ⊆ S ∧ C.Nonempty ∧ G.IsClique (C : Set V) := by
  simp [cliques]

omit [Fintype V] in
private theorem degree_induce_eq_filter (S : Finset V) (v : (S : Set V)) :
    (G.induce (S : Set V)).degree v = (S.filter (G.Adj v.val)).card := by
  let H := G.induce (S : Set V)
  have heq : (H.neighborFinset v).image Subtype.val = S.filter (G.Adj v.val) := by
    ext w
    simp [H, SimpleGraph.neighborFinset, and_comm]
  rw [← H.card_neighborFinset_eq_degree v, ← heq]
  exact (Finset.card_image_of_injective _ Subtype.val_injective).symm

noncomputable def edgeCount (S : Finset V) : ℕ :=
  (G.induce (S : Set V)).edgeFinset.card

omit [Fintype V] in
theorem exists_low_degree_of_edges (a : ℕ) (S : Finset V)
    (hS : S.Nonempty) (hE : edgeCount G S ≤ a * S.card) :
    ∃ v ∈ S, (S.filter (G.Adj v)).card ≤ 2 * a := by
  let H := G.induce (S : Set V)
  have : Nonempty (S : Set V) := by
    obtain ⟨v,hv⟩ := hS
    exact ⟨⟨v,hv⟩⟩
  have hsum : (∑ v : (S : Set V), H.degree v) ≤ ∑ v : (S : Set V), 2 * a := by
    calc
      (∑ v : (S : Set V), H.degree v) = 2 * H.edgeFinset.card :=
        H.sum_degrees_eq_twice_card_edges
      _ ≤ 2 * (a * S.card) := Nat.mul_le_mul_left 2 hE
      _ = ∑ v : (S : Set V), 2 * a := by
        simp [Finset.sum_const]
        ac_rfl
  obtain ⟨v, _, hdeg⟩ := Finset.exists_le_of_sum_le (s := Finset.univ) Finset.univ_nonempty hsum
  refine ⟨v.val, v.property, ?_⟩
  rw [← degree_induce_eq_filter G S v]
  exact hdeg

omit [Fintype V] in
private theorem cliques_split (S : Finset V) (v : V) :
    cliques G S ⊆ cliques G (S.erase v) ∪
      ((S.filter (G.Adj v)).powerset.image (insert v)) := by
  intro C hC
  obtain ⟨hCS, hne, hc⟩ := (clique_mem G).mp hC
  by_cases hvc : v ∈ C
  · apply mem_union_right
    refine mem_image.mpr ⟨C.erase v, ?_, insert_erase hvc⟩
    apply mem_powerset.mpr
    intro w hw
    have hwC : w ∈ C := mem_of_mem_erase hw
    have hwS : w ∈ S := hCS hwC
    have hwv : w ≠ v := ne_of_mem_erase hw
    exact mem_filter.mpr ⟨hwS, hc hvc hwC hwv.symm⟩
  · apply mem_union_left
    apply (clique_mem G).mpr
    exact ⟨(Finset.subset_erase).mpr ⟨hCS, hvc⟩, hne, hc⟩

theorem card_cliques_le_of_lowDegree (d : ℕ) (S : Finset V)
    (hdeg : ∀ T : Finset V, T ⊆ S → T.Nonempty →
      ∃ v ∈ T, (T.filter (G.Adj v)).card ≤ d) :
    (cliques G S).card ≤ S.card * 2 ^ d := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases hS : S.Nonempty
    · obtain ⟨v, hv, hbound⟩ := hdeg S Subset.rfl hS
      have hsub : S.erase v ⊂ S := erase_ssubset hv
      have hdeg' : ∀ T : Finset V, T ⊆ S.erase v → T.Nonempty →
          ∃ w ∈ T, (T.filter (G.Adj w)).card ≤ d := by
        intro T hT hne
        exact hdeg T (hT.trans (erase_subset v S)) hne
      have hi := ih (S.erase v) hsub hdeg'
      have hs := card_le_card (cliques_split G S v)
      have himage : ((S.filter (G.Adj v)).powerset.image (insert v)).card ≤ 2 ^ d := by
        calc
          _ ≤ (S.filter (G.Adj v)).powerset.card := card_image_le
          _ = 2 ^ (S.filter (G.Adj v)).card := card_powerset _
          _ ≤ 2 ^ d := pow_le_pow_right₀ (by omega) hbound
      calc
        (cliques G S).card ≤ (cliques G (S.erase v) ∪
          (S.filter (G.Adj v)).powerset.image (insert v)).card := hs
        _ ≤ (cliques G (S.erase v)).card +
          ((S.filter (G.Adj v)).powerset.image (insert v)).card := card_union_le _ _
        _ ≤ (S.erase v).card * 2 ^ d + 2 ^ d := Nat.add_le_add hi himage
        _ = S.card * 2 ^ d := by
          have hcard := card_erase_add_one hv
          calc
            (S.erase v).card * 2 ^ d + 2 ^ d = ((S.erase v).card + 1) * 2 ^ d := by
              simp [add_mul]
            _ = S.card * 2 ^ d := by rw [hcard]
    · have he : S = ∅ := not_nonempty_iff_eq_empty.mp hS
      simp [he, cliques, Finset.Nonempty]

/-- Hereditary linear edge sparsity gives a linear bound on all nonempty cliques. -/
theorem card_cliques_le_of_edges (a : ℕ) (S : Finset V)
    (hE : ∀ T : Finset V, T ⊆ S → edgeCount G T ≤ a * T.card) :
    (cliques G S).card ≤ S.card * 2 ^ (2 * a) := by
  apply card_cliques_le_of_lowDegree G (2 * a) S
  intro T hT hne
  exact exists_low_degree_of_edges G a T hne (hE T hT)

/-- The closed conflict neighborhood of `I`, restricted to `U`. -/
noncomputable def closedConflictNeighborhood (C : SimpleGraph V)
    (U I : Finset V) : Finset V :=
  U.filter fun v => v ∈ I ∨ ∃ w ∈ I, C.Adj v w

/-- A bounded conflict degree controls the closed neighborhood of any
finite independent witness set. Independence is not needed for this count. -/
theorem card_closedConflictNeighborhood_le (C : SimpleGraph V)
    (U I : Finset V) (k D : ℕ) (hI : I.card ≤ k)
    (hdeg : ∀ w, C.degree w ≤ D) :
    (closedConflictNeighborhood C U I).card ≤ k * (D + 1) := by
  classical
  let B := I.biUnion (fun w => insert w (C.neighborFinset w))
  have hsub : closedConflictNeighborhood C U I ⊆ B := by
    intro v hv
    rcases (mem_filter.mp hv).2 with hvi | ⟨w, hwi, hvw⟩
    · exact mem_biUnion.mpr ⟨v, hvi, mem_insert_self _ _⟩
    · exact mem_biUnion.mpr ⟨w, hwi,
        mem_insert_of_mem ((C.mem_neighborFinset w v).mpr hvw.symm)⟩
  calc
    (closedConflictNeighborhood C U I).card ≤ B.card := card_le_card hsub
    _ ≤ I.card * (D + 1) := by
      apply card_biUnion_le_card_mul
      intro w hw
      calc
        (insert w (C.neighborFinset w)).card ≤ (C.neighborFinset w).card + 1 :=
          card_insert_le _ _
        _ = C.degree w + 1 := by rw [C.card_neighborFinset_eq_degree]
        _ ≤ D + 1 := Nat.add_le_add_right (hdeg w) 1
    _ ≤ k * (D + 1) := Nat.mul_le_mul_right _ hI

/-- Only the cliques chosen as witnesses need have bounded cardinality.
Other cliques of the co-occurrence graph may be arbitrarily large. -/
theorem card_choice_family_le_of_bounded_witness (C : SimpleGraph V)
    (a k D : ℕ) (U : Finset V) (𝓟 : Finset (Finset V))
    (hE : ∀ T : Finset V, T ⊆ U → edgeCount G T ≤ a * T.card)
    (hdeg : ∀ w, C.degree w ≤ D)
    (hP : ∀ P ∈ 𝓟, ∃ I ∈ cliques G P,
      I.card ≤ k ∧ P ⊆ closedConflictNeighborhood C U I) :
    𝓟.card ≤ U.card * 2 ^ (2 * a + k * (D + 1)) := by
  let small := (cliques G U).filter (fun I => I.card ≤ k)
  have hcover : 𝓟 ⊆ small.biUnion
      (fun I => (closedConflictNeighborhood C U I).powerset) := by
    intro P hPin
    obtain ⟨I, hIP, hIcard, hPI⟩ := hP P hPin
    have hPU : P ⊆ U := hPI.trans (filter_subset _ _)
    have hIU : I ∈ cliques G U := by
      obtain ⟨hsub, hne, hc⟩ := (clique_mem G).mp hIP
      exact (clique_mem G).mpr ⟨hsub.trans hPU, hne, hc⟩
    exact mem_biUnion.mpr ⟨I, mem_filter.mpr ⟨hIU, hIcard⟩,
      mem_powerset.mpr hPI⟩
  calc
    𝓟.card ≤ (small.biUnion
      (fun I => (closedConflictNeighborhood C U I).powerset)).card :=
        card_le_card hcover
    _ ≤ small.card * 2 ^ (k * (D + 1)) := by
      apply card_biUnion_le_card_mul
      intro I hI
      rw [card_powerset]
      apply pow_le_pow_right₀ (by omega)
      exact card_closedConflictNeighborhood_le C U I k D
        (mem_filter.mp hI).2 hdeg
    _ ≤ (cliques G U).card * 2 ^ (k * (D + 1)) := by
      exact Nat.mul_le_mul_right _ (card_filter_le _ _)
    _ ≤ (U.card * 2 ^ (2 * a)) * 2 ^ (k * (D + 1)) := by
      exact Nat.mul_le_mul_right _ (card_cliques_le_of_edges G a U hE)
    _ = U.card * 2 ^ (2 * a + k * (D + 1)) := by
      rw [pow_add, mul_assoc]

end ryo.Planar.ChoiceCount
end Unit102
section Unit103
-- ryo.IndependentWitness
open Finset SimpleGraph
open scoped Classical

namespace ryo.Planar.IndependentWitness

/-- A finite choice has a maximal independent witness whose closed conflict
neighborhood covers the choice. -/
theorem exists_witness {V : Type*} [Fintype V] [DecidableEq V]
    (C : SimpleGraph V) (U P : Finset V) (hPU : P ⊆ U) (hP : P.Nonempty) :
    ∃ I : Finset V, I ⊆ P ∧ I.Nonempty ∧ C.IsIndepSet (I : Set V) ∧
      P ⊆ ryo.Planar.ChoiceCount.closedConflictNeighborhood C U I := by
  classical
  let cand := P.powerset.filter
    (fun I : Finset V => I.Nonempty ∧ (Cᶜ).IsClique (I : Set V))
  have hcand : cand.Nonempty := by
    obtain ⟨v, hv⟩ := hP
    refine ⟨{v}, ?_⟩
    simp [cand, hv]
  obtain ⟨I, hI, hmax⟩ := Finset.exists_max_image cand Finset.card hcand
  obtain ⟨hIP, hInonempty, hclique⟩ :
      I ⊆ P ∧ I.Nonempty ∧ (Cᶜ).IsClique (I : Set V) := by
    simpa [cand] using hI
  refine ⟨I, hIP, hInonempty, ?_, ?_⟩
  · simpa only [C.isClique_compl] using hclique
  · intro v hvP
    by_contra hvclosed
    have hvI : v ∉ I := by
      intro hvi
      apply hvclosed
      exact mem_filter.mpr ⟨hPU hvP, Or.inl hvi⟩
    have hNo : ∀ w ∈ I, ¬ C.Adj v w := by
      intro w hw hadj
      apply hvclosed
      exact mem_filter.mpr ⟨hPU hvP, Or.inr ⟨w, hw, hadj⟩⟩
    have hnew : (Cᶜ).IsClique (↑(insert v I) : Set V) := by
      simp only [Finset.coe_insert]
      rw [SimpleGraph.isClique_insert]
      refine ⟨hclique, ?_⟩
      intro w hw hne
      simp [SimpleGraph.compl_adj, hNo w hw, hne]
    have hJ : insert v I ∈ cand := by
      apply mem_filter.mpr
      constructor
      · exact mem_powerset.mpr (insert_subset hvP hIP)
      · exact ⟨insert_nonempty _ _, hnew⟩
    have hbad := hmax (insert v I) hJ
    simp [hvI] at hbad

/-- A bounded independent-set obstruction and co-occurrence of all
nonconflicting pairs in one choice produce exactly the witness required by
the corrected deterministic choice-count theorem. -/
theorem exists_choice_witness {V : Type*} [Fintype V] [DecidableEq V]
    (Q C : SimpleGraph V) (U P : Finset V) (k : ℕ)
    (hPU : P ⊆ U) (hP : P.Nonempty)
    (hsmall : ∀ I : Finset V, I ⊆ P → C.IsIndepSet (I : Set V) → I.card ≤ k)
    (hpair : ∀ a ∈ P, ∀ b ∈ P, a ≠ b → ¬ C.Adj a b → Q.Adj a b) :
    ∃ I ∈ ryo.Planar.ChoiceCount.cliques Q P,
      I.card ≤ k ∧ P ⊆ ryo.Planar.ChoiceCount.closedConflictNeighborhood C U I := by
  obtain ⟨I, hIP, hInonempty, hind, hcover⟩ := exists_witness C U P hPU hP
  have hclique : Q.IsClique (I : Set V) := by
    intro a ha b hb hne
    exact hpair a (hIP ha) b (hIP hb) hne
      ((C.isIndepSet_iff).mp hind ha hb hne)
  have hIclique : I ∈ ryo.Planar.ChoiceCount.cliques Q P := by
    simp [ryo.Planar.ChoiceCount.cliques, hIP, hInonempty, hclique]
  exact ⟨I, hIclique, hsmall I hIP hind, hcover⟩

/-- A finite choice-count theorem in terms of the original exceptional-set
obstruction, conflict degree and hereditary co-occurrence edge bound. -/
theorem choice_family_bound {V : Type*} [Fintype V] [DecidableEq V]
    (Q C : SimpleGraph V) (U : Finset V) (𝓟 : Finset (Finset V))
    (a k D : ℕ)
    (hE : ∀ T : Finset V, T ⊆ U →
      ryo.Planar.ChoiceCount.edgeCount Q T ≤ a * T.card)
    (hdeg : ∀ w, C.degree w ≤ D)
    (hP : ∀ P ∈ 𝓟, P.Nonempty ∧ P ⊆ U ∧
      (∀ I : Finset V, I ⊆ P → C.IsIndepSet (I : Set V) → I.card ≤ k) ∧
      (∀ x ∈ P, ∀ y ∈ P, x ≠ y → ¬ C.Adj x y → Q.Adj x y)) :
    𝓟.card ≤ U.card * 2 ^ (2 * a + k * (D + 1)) := by
  apply ryo.Planar.ChoiceCount.card_choice_family_le_of_bounded_witness
    Q C a k D U 𝓟 hE hdeg
  intro P hmem
  obtain ⟨hne, hsub, hsmall, hpair⟩ := hP P hmem
  exact exists_choice_witness Q C U P k hsub hne hsmall hpair

end ryo.Planar.IndependentWitness
end Unit103
section Unit104
-- ryo.StableScaleCount
namespace ryo.StableScaleCount
open scoped Classical

open ryo.StableTargets

theorem targetsAt_mono {W Y : Type*} [Fintype Y]
    (A : SimpleGraph W) (T : W → Y → Prop) (r s : ℕ) (x : W)
    (hrs : r ≤ s) : targetsAt A T r x ⊆ targetsAt A T s x := by
  classical
  intro y hy
  simp only [targetsAt, Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
  obtain ⟨z, hxz, hT⟩ := hy
  exact ⟨z, within_mono hxz hrs, hT⟩

end ryo.StableScaleCount
end Unit104
section Unit105
-- ryo.ExceptionalTargetBound
open scoped Classical BigOperators
namespace ryo.Planar.ExceptionalTargetBound

/-- If a finite target set has no large conflict-independent subset, a
bounded-degree conflict graph forces a bound on the whole target set. -/
theorem target_card_le {Y : Type*} [Fintype Y] [DecidableEq Y]
    (C : SimpleGraph Y) (P : Finset Y) (k D : ℕ)
    (hdeg : ∀ y, C.degree y ≤ D)
    (hsmall : ∀ I : Finset Y, I ⊆ P → C.IsIndepSet (I : Set Y) →
      I.card ≤ k) :
    P.card ≤ k * (D + 1) := by
  by_cases hP : P.Nonempty
  · obtain ⟨I, hIP, _, hind, hcover⟩ :=
      ryo.Planar.IndependentWitness.exists_witness C P P
        (by intro y hy; exact hy) hP
    calc
      P.card ≤ (ryo.Planar.ChoiceCount.closedConflictNeighborhood C P I).card :=
        Finset.card_le_card hcover
      _ ≤ k * (D + 1) :=
        ryo.Planar.ChoiceCount.card_closedConflictNeighborhood_le
          C P I k D (hsmall I hIP hind) hdeg
  · have hzero : P = ∅ := Finset.not_nonempty_iff_eq_empty.mp hP
    simp [hzero]

end ryo.Planar.ExceptionalTargetBound
end Unit105
section Unit106
-- ryo.BagUnstableActual
open SimpleGraph Finset
open scoped Classical BigOperators
namespace ryo.Planar.ExceptionalActualCenters

open ryo.Planar.BagState

/-- A center surviving the actual exceptional discard cannot see four
independent upward targets at the maximal radius. -/
theorem survivor_independent_target_card_le_three {n : ℕ}
    {G : SimpleGraph (Fin n)} (Q : State G) (J A B : ℕ)
    (hA : 1 ≤ A)
    (hlocal : ∀ z t, Q.auxiliary.Adj z t → Q.mass z ≤ A * Q.mass t)
    (hheavy : ∀ z y, upward Q z y → B * Q.mass z ≤ Q.mass y)
    (x : Fin n)
    (hx : x ∈ (Q.discard ((Finset.range (scaleCount Q)).biUnion
      (centers Q (5 ^ J) A B))).active)
    (I : Finset (Fin n))
    (hsub : I ⊆ ryo.StableScaleCount.targetsAt Q.auxiliary
      (upward Q) (5 ^ J) x)
    (hind : Q.supportConflict.IsIndepSet (I : Set (Fin n))) :
    I.card ≤ 3 := by
  classical
  by_contra hnot
  have hfourcard : 4 ≤ I.card := by omega
  obtain ⟨I4, hI4, hc4⟩ := I.exists_subset_card_eq hfourcard
  have hfour : HasFourUpwardTargets Q (5 ^ J) x := by
    refine ⟨I4, ?_, hc4, ?_⟩
    · exact hind.mono (by exact Finset.coe_subset.mpr hI4)
    · intro y hy
      have hyI : y ∈ I := hI4 hy
      have hyT := hsub hyI
      simpa only [ryo.StableScaleCount.targetsAt, Finset.mem_filter,
        Finset.mem_univ, true_and] using hyT
  have hxQ : x ∈ Q.active := (Finset.mem_sdiff.mp hx).1
  have hxR := upward_center_is_discarded Q (5 ^ J) A B hA
    hlocal hheavy x hxQ hfour
  exact (Finset.mem_sdiff.mp hx).2 hxR

/-- The actual surviving centers have a bounded target set at the maximal
scale. This uses the removed exceptional set rather than a separately
postulated witness family. -/
theorem survivor_target_card_le {n : ℕ}
    {G : SimpleGraph (Fin n)} (Q : State G) (J A B D : ℕ)
    (hA : 1 ≤ A)
    (hD : ∀ x, Q.supportConflict.degree x ≤ D)
    (hlocal : ∀ z t, Q.auxiliary.Adj z t → Q.mass z ≤ A * Q.mass t)
    (hheavy : ∀ z y, upward Q z y → B * Q.mass z ≤ Q.mass y)
    (x : Fin n)
    (hx : x ∈ (Q.discard ((Finset.range (scaleCount Q)).biUnion
      (centers Q (5 ^ J) A B))).active) :
    (ryo.StableScaleCount.targetsAt Q.auxiliary (upward Q) (5 ^ J) x).card ≤
      3 * (D + 1) := by
  exact ryo.Planar.ExceptionalTargetBound.target_card_le
    Q.supportConflict
    (ryo.StableScaleCount.targetsAt Q.auxiliary (upward Q) (5 ^ J) x)
    3 D hD
    (fun I hsub hind => survivor_independent_target_card_le_three
      Q J A B hA hlocal hheavy x hx I hsub hind)

end ryo.Planar.ExceptionalActualCenters
end Unit106
section Unit109
-- ryo.TargetChoiceCorridor
open Finset SimpleGraph
open scoped Classical
namespace ryo.Planar.TargetChoice

open ryo.Planar.BagState
open ryo.Planar.ExceptionalActualCenters

/-- The highest-bin selection depends only on the frozen upward target set. -/
theorem highestTargets_eq_of_target_eq {n : ℕ} {G : SimpleGraph (Fin n)}
    (S : State G) (r : ℕ) (bin : Fin n → ℕ) (bit : ℕ → Bool)
    (x x' : Fin n)
    (h : ryo.StableTargets.targets S.auxiliary (upward S) r x =
      ryo.StableTargets.targets S.auxiliary (upward S) r x') :
    highestTargets S r bin bit x = highestTargets S r bin bit x' := by
  classical
  have hc : candidates S r bin bit x = candidates S r bin bit x' := by
    ext t
    simp only [candidates, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [h]
  simp only [highestTargets, hc]

/-- Distinct corrected choices have disjoint frozen source corridors when
their upward target sets are stable at the tested radius. -/
theorem corridors_disjoint_of_distinct_highestTargets
    {n : ℕ} {G : SimpleGraph (Fin n)} (S : State G)
    (r : ℕ) (hr : 1 ≤ r) (bin : Fin n → ℕ) (bit : ℕ → Bool)
    (x x' : Fin n) (hactive : x ∈ S.active) (hactive' : x' ∈ S.active)
    (hx : ryo.StableTargets.targets S.auxiliary (upward S) r x =
      ryo.StableTargets.targets S.auxiliary (upward S) (5 * r) x)
    (hx' : ryo.StableTargets.targets S.auxiliary (upward S) r x' =
      ryo.StableTargets.targets S.auxiliary (upward S) (5 * r) x')
    (hne : highestTargets S r bin bit x ≠ highestTargets S r bin bit x') :
    Disjoint (ryo.StableCorridors.corridor S.auxiliary S.support r x)
      (ryo.StableCorridors.corridor S.auxiliary S.support r x') := by
  classical
  rw [← S.corridor_activeSupport_eq r x hactive,
    ← S.corridor_activeSupport_eq r x' hactive']
  apply Finset.disjoint_left.mpr
  intro v hv hv'
  have hoverlap :
      (ryo.StableTargets.supportBall S.auxiliary
        (fun z => (S.activeSupport z : Set (Fin n))) r x ∩
        ryo.StableTargets.supportBall S.auxiliary
        (fun z => (S.activeSupport z : Set (Fin n))) r x').Nonempty :=
    ⟨v, (ryo.StableCorridors.mem_corridor_iff _ _ _ _ _).mp hv,
      (ryo.StableCorridors.mem_corridor_iff _ _ _ _ _).mp hv'⟩
  have heq := ryo.StableTargets.stable_targets_of_support_overlap
    S.auxiliary (fun z => (S.activeSupport z : Set (Fin n)))
    (upward S) (by
      intro z z' hzz' h
      obtain ⟨v, hv, hv'⟩ := h
      have hnot : ¬Disjoint (S.activeSupport z) (S.activeSupport z') := by
        intro hd
        exact (Finset.disjoint_left.mp hd) hv hv'
      exact Or.inl (S.supportConflict_of_activeSupport_overlap z z' hzz' hnot))
    r hr x x' hoverlap hx hx'
  exact hne (highestTargets_eq_of_target_eq S r bin bit x x' heq)

/-- For an actual pre-round state, a zero-bit source corridor misses every
one-bit target support. This uses the bin-boundary arithmetic and the
support-conflict edges of the same state. -/
theorem preRound_corridor_disjoint_one_bit_target
    {n : ℕ} {G : SimpleGraph (Fin n)} (S : State G)
    (τ : ℝ) (k B T : ℕ) (s : Fin T) (hT : 0 < T) (hk : k < T)
    (hcompare : ∀ a b, S.supportConflict.Adj a b →
      S.mass a ≤ S.mass b * 2 ^ k)
    (bit : ℕ → Bool) (r : ℕ) (x y : Fin n)
    (hx : x ∈ (S.preRound τ k B T s).active)
    (hy : y ∈ (S.preRound τ k B T s).active)
    (hzero : bit ((Nat.log2 (S.mass x) + s.val) / T) = false)
    (hone : bit ((Nat.log2 (S.mass y) + s.val) / T) = true) :
    Disjoint
      (ryo.StableCorridors.corridor
        (S.preRound τ k B T s).auxiliary
        (S.preRound τ k B T s).support r x)
      ((S.preRound τ k B T s).support y) := by
  classical
  let Q := S.preRound τ k B T s
  let b : Fin n → Bool := fun z =>
    bit ((Nat.log2 (S.mass z) + s.val) / T)
  have hbit : ∀ a b', Q.auxiliary.Adj a b' → b a = b b' := by
    intro a b' hab
    change bit ((Nat.log2 (S.mass a) + s.val) / T) =
      bit ((Nat.log2 (S.mass b') + s.val) / T)
    rw [S.preRound_auxiliary_same_bin τ k B T s hT hk hcompare hab]
  have hconflict : ∀ z z' : Fin n, z ≠ z' →
      (∃ v, v ∈ Q.activeSupport z ∧ v ∈ Q.activeSupport z') →
      Q.auxiliary.Adj z z' := by
    intro z z' hzz' ⟨v, hv, hv'⟩
    have hnot : ¬Disjoint (Q.activeSupport z) (Q.activeSupport z') := by
      intro hd
      exact (Finset.disjoint_left.mp hd) hv hv'
    exact Or.inl (Q.supportConflict_of_activeSupport_overlap z z' hzz' hnot)
  have hd := ryo.StableCorridors.corridor_target_disjoint_of_bits
    Q.auxiliary Q.activeSupport b hbit hconflict r x y hzero hone
  rw [Q.corridor_activeSupport_eq r x hx, Q.activeSupport_eq y hy] at hd
  exact hd

/-- Each selected upward target has an original edge from the frozen source
corridor to its target support. -/
theorem highestTargets_original_connector
    {n : ℕ} {G : SimpleGraph (Fin n)} (Q : State G)
    (r : ℕ) (bin : Fin n → ℕ) (bit : ℕ → Bool)
    (x y : Fin n) (hy : y ∈ highestTargets Q r bin bit x) :
    ∃ u ∈ ryo.StableCorridors.corridor Q.auxiliary Q.support r x,
      ∃ v ∈ Q.support y, G.Adj u v := by
  obtain ⟨z, hxz, hzy⟩ := highestTargets_upward Q r bin bit x y hy
  obtain ⟨u, hu, v, hv, hadj⟩ :=
    Q.quotient_link_supported_by_original hzy.1
  exact ⟨u, (ryo.StableCorridors.mem_corridor_iff _ _ _ _ _).mpr
    ⟨z, hxz, hu⟩, v, hv, hadj⟩

end ryo.Planar.TargetChoice
end Unit109
section Unit110
-- ryo.ChoiceFamilyMass
open Finset
open scoped Classical BigOperators
namespace ryo.Planar.ChoiceFamily

/-- Equivalently, the total mass of all distinct choice fibers equals the
mass of the source set, with no multiplicity from repeated choices. -/
theorem sum_mass_by_choice_fiber {n : ℕ}
    (R : Finset (Fin n)) (choice : Fin n → Finset (Fin n))
    (mass : Fin n → ℕ) :
    (∑ P ∈ R.image choice,
      ∑ x ∈ R.filter (fun x => choice x = P), mass x) =
      ∑ x ∈ R, mass x := by
  classical
  calc
    _ = ∑ P ∈ R.image choice, ∑ x ∈ R,
          if choice x = P then mass x else 0 := by
            apply Finset.sum_congr rfl
            intro P hP
            rw [Finset.sum_filter]
    _ = ∑ x ∈ R, ∑ P ∈ R.image choice,
          if choice x = P then mass x else 0 := by rw [Finset.sum_comm]
    _ = ∑ x ∈ R, mass x := by
          apply Finset.sum_congr rfl
          intro x hx
          have hmem : choice x ∈ R.image choice :=
            Finset.mem_image.mpr ⟨x, hx, rfl⟩
          simp [hmem]

end ryo.Planar.ChoiceFamily
end Unit110
section Unit111
-- ryo.TargetChoicePlanarGeometry
open Finset SimpleGraph
open scoped Classical BigOperators
namespace ryo.Planar.TargetChoice

open ryo.Planar.BagState
open ryo.Planar.ChoiceFamily
open ryo.Planar.ExceptionalActualCenters

/-- Distinct representative indices really do label distinct target choices. -/
theorem choice_injective_on_indices {n : ℕ}
    (R : Finset (Fin n)) (choice : Fin n → Finset (Fin n))
    (i j : Fin n) (hi : i ∈ indices R choice) (hj : j ∈ indices R choice)
    (h : choice i = choice j) : i = j := by
  classical
  obtain ⟨hrep, _, _, _⟩ := indexed_fibers R choice
  have hii := hrep i hi
  have hjj := hrep j hj
  have heq := rep_eq_of_choice_eq R choice hii.1 hjj.1 h
  simpa only [hii.2.1, hjj.2.1] using heq

/-- The representative source corridors used for the planar choice count
are pairwise disjoint in the frozen state. -/
theorem indexed_source_corridors_disjoint {n : ℕ}
    {G : SimpleGraph (Fin n)} (Q : State G)
    (r : ℕ) (hr : 1 ≤ r) (bin : Fin n → ℕ) (bit : ℕ → Bool)
    (R : Finset (Fin n)) (hR : R ⊆ Q.active)
    (hstable : ∀ x ∈ R,
      ryo.StableTargets.targets Q.auxiliary (upward Q) r x =
      ryo.StableTargets.targets Q.auxiliary (upward Q) (5 * r) x)
    (i j : Fin n)
    (hi : i ∈ indices R (highestTargets Q r bin bit))
    (hj : j ∈ indices R (highestTargets Q r bin bit))
    (hij : i ≠ j) :
    Disjoint (ryo.StableCorridors.corridor Q.auxiliary Q.support r i)
      (ryo.StableCorridors.corridor Q.auxiliary Q.support r j) := by
  have hiR := (indexed_fibers R (highestTargets Q r bin bit)).1 i hi
  have hjR := (indexed_fibers R (highestTargets Q r bin bit)).1 j hj
  have hchoice : highestTargets Q r bin bit i ≠
      highestTargets Q r bin bit j := by
    intro heq
    exact hij (choice_injective_on_indices R
      (highestTargets Q r bin bit) i j hi hj heq)
  exact corridors_disjoint_of_distinct_highestTargets Q r hr bin bit i j
    (hR hiR.1) (hR hjR.1)
    (hstable i hiR.1) (hstable j hjR.1) hchoice

/-- Every representative corridor of zero-bit sources is disjoint from all
one-bit target supports in the same actual pre-round snapshot. -/
theorem indexed_source_target_disjoint {n : ℕ}
    {G : SimpleGraph (Fin n)} (S : State G)
    (τ : ℝ) (k B T : ℕ) (s : Fin T) (hT : 0 < T) (hk : k < T)
    (hcompare : ∀ a b, S.supportConflict.Adj a b →
      S.mass a ≤ S.mass b * 2 ^ k)
    (bit : ℕ → Bool) (r : ℕ) (R W : Finset (Fin n))
    (hR : R ⊆ (S.preRound τ k B T s).active)
    (hW : W ⊆ (S.preRound τ k B T s).active)
    (hzero : ∀ x ∈ R,
      bit ((Nat.log2 (S.mass x) + s.val) / T) = false)
    (hone : ∀ y ∈ W,
      bit ((Nat.log2 (S.mass y) + s.val) / T) = true)
    (i : Fin n)
    (hi : i ∈ indices R (highestTargets (S.preRound τ k B T s) r
      (fun z => (Nat.log2 (S.mass z) + s.val) / T) bit))
    (y : Fin n) (hy : y ∈ W) :
    Disjoint
      (ryo.StableCorridors.corridor
        (S.preRound τ k B T s).auxiliary
        (S.preRound τ k B T s).support r i)
      ((S.preRound τ k B T s).support y) := by
  let bin : Fin n → ℕ := fun z => (Nat.log2 (S.mass z) + s.val) / T
  have hiR := (indexed_fibers R
    (highestTargets (S.preRound τ k B T s) r bin bit)).1 i hi
  exact preRound_corridor_disjoint_one_bit_target S τ k B T s hT hk
    hcompare bit r i y (hR hiR.1) (hW hy) (hzero i hiR.1) (hone y hy)

/-- The original supports of active target labels are connected and nonempty. -/
theorem active_target_support_connected_nonempty {n : ℕ}
    {G : SimpleGraph (Fin n)} (Q : State G) (W : Finset (Fin n))
    (hW : W ⊆ Q.active) (u : W) :
    (Q.support u.1).Nonempty ∧
      (G.induce (↑(Q.support u.1) : Set (Fin n))).Connected := by
  have hu := hW u.2
  have hc := Q.connected u.1 hu
  exact ⟨by
    obtain ⟨v, hv⟩ := hc.nonempty
    exact ⟨v, hv⟩, hc⟩

/-- Nonconflicting active target supports are disjoint. This supplies the
target branch-set hypothesis in the planar minor count. -/
theorem active_target_support_disjoint {n : ℕ}
    {G : SimpleGraph (Fin n)} (Q : State G) (W : Finset (Fin n))
    (hW : W ⊆ Q.active) (u v : W) (huv : u ≠ v)
    (hnonconflict : ¬ (Q.supportConflict.induce
      (↑W : Set (Fin n))).Adj u v) :
    Disjoint (Q.support u.1) (Q.support v.1) := by
  by_contra hdisj
  apply hnonconflict
  exact ⟨(by intro h; exact huv (Subtype.ext h)),
    hW u.2, hW v.2, hdisj⟩

end ryo.Planar.TargetChoice
end Unit111
section Unit112
-- ryo.TargetChoiceActualBound
open SimpleGraph Finset
open scoped Classical BigOperators
namespace ryo.Planar.TargetChoice

open ryo.Planar.BagState
open ryo.Planar.ExceptionalActualCenters

/-- The corrected highest-bin choice lies in the counted upward target
set of the frozen snapshot. -/
theorem highestTargets_subset_counted {n : ℕ} {G : SimpleGraph (Fin n)}
    (Q : State G) (r R : ℕ) (hr : r ≤ R)
    (bin : Fin n → ℕ) (bit : ℕ → Bool) (x : Fin n) :
    highestTargets Q r bin bit x ⊆
      ryo.StableScaleCount.targetsAt Q.auxiliary (upward Q) R x := by
  intro y hy
  have hreach := highestTargets_upward Q r bin bit x y hy
  have hmem : y ∈ ryo.StableScaleCount.targetsAt
      Q.auxiliary (upward Q) r x := by
    simpa only [ryo.StableScaleCount.targetsAt, Finset.mem_filter,
      Finset.mem_univ, true_and] using hreach
  exact ryo.StableScaleCount.targetsAt_mono Q.auxiliary
    (upward Q) r R x hr hmem

/-- After the actual exceptional discard, every highest-bin target choice
at a radius within the tested maximum has size at most `3(D+1)`. -/
theorem highestTargets_card_le_after_exception {n : ℕ}
    {G : SimpleGraph (Fin n)} (Q : State G) (J A B D r : ℕ)
    (hr : r ≤ 5 ^ J) (hA : 1 ≤ A)
    (hD : ∀ x, Q.supportConflict.degree x ≤ D)
    (hlocal : ∀ z t, Q.auxiliary.Adj z t → Q.mass z ≤ A * Q.mass t)
    (hheavy : ∀ z y, upward Q z y → B * Q.mass z ≤ Q.mass y)
    (bin : Fin n → ℕ) (bit : ℕ → Bool) (x : Fin n)
    (hx : x ∈ (Q.discard ((Finset.range (scaleCount Q)).biUnion
      (centers Q (5 ^ J) A B))).active) :
    (highestTargets Q r bin bit x).card ≤ 3 * (D + 1) := by
  exact (Finset.card_le_card
    (highestTargets_subset_counted Q r (5 ^ J) hr bin bit x)).trans
    (survivor_target_card_le Q J A B D hA hD hlocal hheavy x hx)

end ryo.Planar.TargetChoice
end Unit112
section Unit113
-- ryo.TargetCooccurrence
open Finset SimpleGraph
open scoped Classical BigOperators
namespace ryo.Planar.TargetChoice

open ryo.Planar.BagState

/-- The graph of pairs that occur together in some actual highest-bin
selection. It is defined before any planar sparsity argument. -/
noncomputable def cooccurrence {n : ℕ} {G : SimpleGraph (Fin n)}
    (Q : State G) (r : ℕ) (bin : Fin n → ℕ) (bit : ℕ → Bool)
    (R : Finset (Fin n)) : SimpleGraph (Fin n) where
  Adj a b := a ≠ b ∧ ∃ x ∈ R,
    a ∈ highestTargets Q r bin bit x ∧
    b ∈ highestTargets Q r bin bit x
  symm := ⟨by
    intro a b h
    obtain ⟨hab, x, hx, ha, hb⟩ := h
    exact ⟨hab.symm, x, hx, hb, ha⟩⟩
  loopless := ⟨by intro a h; exact h.1 rfl⟩

theorem cooccurrence_of_choice {n : ℕ} {G : SimpleGraph (Fin n)}
    (Q : State G) (r : ℕ) (bin : Fin n → ℕ) (bit : ℕ → Bool)
    (R : Finset (Fin n)) (x : Fin n) (hx : x ∈ R)
    (a b : Fin n) (ha : a ∈ highestTargets Q r bin bit x)
    (hb : b ∈ highestTargets Q r bin bit x) (hne : a ≠ b) :
    (cooccurrence Q r bin bit R).Adj a b :=
  ⟨hne, x, hx, ha, hb⟩

theorem minTargetMass_le {n : ℕ} {G : SimpleGraph (Fin n)}
    (Q : State G) (P : Finset (Fin n)) (y : Fin n) (hy : y ∈ P) :
    minTargetMass Q P ≤ Q.mass y := by
  classical
  have hP : P.Nonempty := ⟨y, hy⟩
  simp only [minTargetMass, dif_pos hP]
  exact Finset.min'_le (P.image Q.mass) (Q.mass y)
    (Finset.mem_image.mpr ⟨y, hy, rfl⟩)

end ryo.Planar.TargetChoice
end Unit113
section Unit114
-- ryo.ChoiceMergeOfficial
set_option maxHeartbeats 2000000

open SimpleGraph Finset
open scoped Classical
namespace ryo.OfficialChoice

noncomputable def mergedSupport {V S T : Type*} [Fintype S] [DecidableEq T]
    (target : T → Finset V) (source : S → Finset V) (assign : S → T)
    (u : T) : Finset V := by
  classical
  exact target u ∪ (Finset.univ.filter (fun s => assign s = u)).biUnion source

private theorem mem_mergedSupport {V S T : Type*} [Fintype S]
    [DecidableEq T] [DecidableEq V] (target : T → Finset V)
    (source : S → Finset V) (assign : S → T) (u : T) (v : V) :
    v ∈ mergedSupport target source assign u ↔
      v ∈ target u ∨ ∃ s, assign s = u ∧ v ∈ source s := by
  classical
  simp [mergedSupport, Finset.mem_biUnion]

private theorem connected_target_with_sources
    {V S : Type*} [DecidableEq V] [DecidableEq S]
    (G : SimpleGraph V) (target : Finset V) (source : S → Finset V)
    (hTarget : (G.induce (↑target : Set V)).Connected)
    (hSource : ∀ s, (G.induce (↑(source s) : Set V)).Connected)
    (A : Finset S)
    (hAttach : ∀ s ∈ A, ∃ a ∈ source s, ∃ b ∈ target, G.Adj a b) :
    (G.induce (↑(target ∪ A.biUnion source) : Set V)).Connected := by
  classical
  induction A using Finset.induction_on with
  | empty =>
    have hset : (↑(target ∪ (∅ : Finset S).biUnion source) : Set V) =
        (↑target : Set V) := by ext v; simp
    rw [hset]
    exact hTarget
  | @insert s A hs ih =>
    obtain ⟨a, ha, b, hb, hab⟩ := hAttach s (Finset.mem_insert_self _ _)
    have ih' := ih (fun t ht => hAttach t (Finset.mem_insert_of_mem ht))
    have hb' : b ∈ target ∪ A.biUnion source := Finset.mem_union_left _ hb
    have hc := G.connected_induce_union (hSource s).preconnected ih'.preconnected
      (show a ∈ (↑(source s) : Set V) from ha)
      (show b ∈ (↑(target ∪ A.biUnion source) : Set V) from hb') hab
    have hset : (↑(target ∪ (insert s A).biUnion source) : Set V) =
        (↑(source s) : Set V) ∪ (↑(target ∪ A.biUnion source) : Set V) := by
      ext v
      simp [or_left_comm]
    rw [hset]
    exact hc

/-- Simultaneous absorption of disjoint source branch sets into assigned
target branch sets preserves every two-target witness. -/
theorem choice_merge_minor
    {V S T : Type*} [Fintype S] [DecidableEq S]
    [DecidableEq T] [DecidableEq V]
    (G : SimpleGraph V) (H : SimpleGraph T)
    (target : T → Finset V) (source : S → Finset V) (assign : S → T)
    (hTnonempty : ∀ u, (target u).Nonempty)
    (hTconn : ∀ u, (G.induce (↑(target u) : Set V)).Connected)
    (hSconn : ∀ s, (G.induce (↑(source s) : Set V)).Connected)
    (hTT : ∀ u v, u ≠ v → Disjoint (target u) (target v))
    (hSS : ∀ s t, s ≠ t → Disjoint (source s) (source t))
    (hST : ∀ s u, Disjoint (source s) (target u))
    (hAttach : ∀ s, ∃ a ∈ source s, ∃ b ∈ target (assign s), G.Adj a b)
    (hWitness : ∀ u v, H.Adj u v →
      (∃ s, assign s = u ∧
        ∃ a ∈ source s, ∃ b ∈ target v, G.Adj a b) ∨
      (∃ s, assign s = v ∧
        ∃ a ∈ source s, ∃ b ∈ target u, G.Adj a b)) :
    (∀ u, ((fun u => (↑(mergedSupport target source assign u) : Set V)) u).Nonempty) ∧
    (∀ u, (G.induce ((fun u => (↑(mergedSupport target source assign u) : Set V)) u)).Connected) ∧
    (∀ {u v}, u ≠ v → Disjoint ((fun u => (↑(mergedSupport target source assign u) : Set V)) u) ((fun u => (↑(mergedSupport target source assign u) : Set V)) v)) ∧
    (∀ {u v}, H.Adj u v → ∃ a ∈ ((fun u => (↑(mergedSupport target source assign u) : Set V)) u), ∃ b ∈ ((fun u => (↑(mergedSupport target source assign u) : Set V)) v), G.Adj a b) := by
  classical
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro u
    obtain ⟨v, hv⟩ := hTnonempty u
    exact ⟨v, (mem_mergedSupport target source assign u v).mpr (Or.inl hv)⟩
  · intro u
    have hset : (↑(mergedSupport target source assign u) : Set V) =
        (↑(target u ∪ (Finset.univ.filter (fun s => assign s = u)).biUnion source) : Set V) := by
      ext v
      simp [mergedSupport]
    change (G.induce (↑(mergedSupport target source assign u) : Set V)).Connected
    rw [hset]
    exact connected_target_with_sources G (target u) source (hTconn u)
      hSconn (Finset.univ.filter (fun s => assign s = u)) (by
        intro s hs
        have hsassign : assign s = u := (Finset.mem_filter.mp hs).2
        simpa only [hsassign] using hAttach s)
  · intro u v huv
    apply Set.disjoint_left.mpr
    intro w hwu hwv
    have hwu' := (mem_mergedSupport target source assign u w).mp hwu
    have hwv' := (mem_mergedSupport target source assign v w).mp hwv
    rcases hwu' with hwuT | ⟨s, hsU, hws⟩
    · rcases hwv' with hwvT | ⟨t, htV, hwt⟩
      · exact (Finset.disjoint_left.mp (hTT u v huv)) hwuT hwvT
      · exact (Finset.disjoint_left.mp (hST t u)) hwt hwuT
    · rcases hwv' with hwvT | ⟨t, htV, hwt⟩
      · exact (Finset.disjoint_left.mp (hST s v)) hws hwvT
      · by_cases hst : s = t
        · have huv' : u = v := hsU.symm.trans ((congrArg assign hst).trans htV)
          exact huv huv'
        · exact (Finset.disjoint_left.mp (hSS s t hst)) hws hwt
  · intro u v huv
    rcases hWitness u v huv with hw | hw
    · obtain ⟨s, hsU, a, ha, b, hb, hab⟩ := hw
      refine ⟨a, ?_, b, ?_, hab⟩
      · exact (mem_mergedSupport target source assign u a).mpr (Or.inr ⟨s, hsU, ha⟩)
      · exact (mem_mergedSupport target source assign v b).mpr (Or.inl hb)
    · obtain ⟨s, hsV, b, hb, a, ha, hba⟩ := hw
      refine ⟨a, ?_, b, ?_, hba.symm⟩
      · exact (mem_mergedSupport target source assign u a).mpr (Or.inl ha)
      · exact (mem_mergedSupport target source assign v b).mpr (Or.inr ⟨s, hsV, hb⟩)

end ryo.OfficialChoice
end Unit114
section Unit115
-- ryo.PriorityWin
/-! Counting the minimum of a uniformly random ordering on a finite candidate set.
This is the discrete-priority counterpart of one local step of the planar
partition argument. It does not construct that partition. -/

namespace ryo.Planar.PriorityWin

open scoped Classical BigOperators

variable {α : Type*} [Fintype α] [DecidableEq α] [LinearOrder α]

def Wins (s : Finset α) (π : Equiv.Perm α) (x : α) : Prop :=
  x ∈ s ∧ ∀ y ∈ s, π x ≤ π y

omit [Fintype α] [LinearOrder α] in
private theorem swap_mem_u115 (s : Finset α) {a b : α}
    (ha : a ∈ s) (hb : b ∈ s) (z : α) :
    (Equiv.swap a b) z ∈ s ↔ z ∈ s := by
  have hforward : ∀ z ∈ s, (Equiv.swap a b) z ∈ s := by
    intro z hz
    by_cases hza : z = a
    · subst z
      simpa only [Equiv.swap_apply_left] using hb
    by_cases hzb : z = b
    · subst z
      simpa only [Equiv.swap_apply_right] using ha
    simpa only [Equiv.swap_apply_of_ne_of_ne hza hzb] using hz
  constructor
  · intro hz
    have := hforward ((Equiv.swap a b) z) hz
    simpa only [← Equiv.trans_apply, Equiv.swap_swap,
      Equiv.refl_apply] using this
  · exact hforward z

private def swapDomain_u115 (a b : α) : Equiv.Perm α ≃ Equiv.Perm α where
  toFun π := (Equiv.swap a b).trans π
  invFun π := (Equiv.swap a b).trans π
  left_inv π := by
    ext z
    have h := congrArg (fun e : α ≃ α => e z) (Equiv.swap_swap a b)
    simpa only [Equiv.trans_apply, Equiv.refl_apply] using congrArg π h
  right_inv π := by
    ext z
    have h := congrArg (fun e : α ≃ α => e z) (Equiv.swap_swap a b)
    simpa only [Equiv.trans_apply, Equiv.refl_apply] using congrArg π h

omit [Fintype α] in
private theorem wins_swap_u115 (s : Finset α) {a b : α} (ha : a ∈ s)
    (hb : b ∈ s) (π : Equiv.Perm α) :
    Wins s (swapDomain_u115 a b π) a ↔ Wins s π b := by
  constructor
  · intro h
    refine ⟨hb, ?_⟩
    intro z hz
    have hmin := h.2 ((Equiv.swap a b) z) ((swap_mem_u115 s ha hb z).2 hz)
    simpa [swapDomain_u115, Equiv.trans_apply, Equiv.swap_apply_left,
      Equiv.swap_apply_self] using hmin
  · intro h
    refine ⟨ha, ?_⟩
    intro z hz
    have hmin := h.2 ((Equiv.swap a b) z) ((swap_mem_u115 s ha hb z).2 hz)
    change ((Equiv.swap a b).trans π) a ≤
      ((Equiv.swap a b).trans π) z
    simpa only [Equiv.trans_apply, Equiv.swap_apply_left] using hmin

omit [Fintype α] in
private theorem winner_sum_one_u115 (s : Finset α) (hs : s.Nonempty)
    (π : Equiv.Perm α) :
    (∑ x ∈ s, if Wins s π x then (1 : ℕ) else 0) = 1 := by
  obtain ⟨x, hx, hmin⟩ := s.exists_min_image π hs
  have hwin (y : α) (hy : y ∈ s) : Wins s π y ↔ x = y := by
    constructor
    · intro h
      exact π.injective (le_antisymm (hmin y hy) (h.2 x hx))
    · intro h
      subst y
      exact ⟨hx, hmin⟩
  calc
    (∑ y ∈ s, if Wins s π y then (1 : ℕ) else 0)
        = ∑ y ∈ s, if x = y then (1 : ℕ) else 0 := by
            apply Finset.sum_congr rfl
            intro y hy
            simp only [hwin y hy]
    _ = 1 := by simp [Finset.sum_ite_eq, hx]

noncomputable def winCount (s : Finset α) (x : α) : ℕ :=
  ∑ π : Equiv.Perm α, if Wins s π x then 1 else 0

theorem winCount_eq (s : Finset α) {x y : α} (hx : x ∈ s) (hy : y ∈ s) :
    winCount s x = winCount s y := by
  unfold winCount
  apply Fintype.sum_equiv (swapDomain_u115 y x)
  intro π
  have h := wins_swap_u115 s hy hx π
  simp only [h]

/-- In a uniform random permutation of all candidates, each member of the
nonempty neighborhood wins exactly one share of the permutations. -/
theorem card_mul_winCount (s : Finset α) (hs : s.Nonempty) (x : α)
    (hx : x ∈ s) :
    s.card * winCount s x = Fintype.card (Equiv.Perm α) := by
  have htotal : (∑ y ∈ s, winCount s y) = Fintype.card (Equiv.Perm α) := by
    simp only [winCount]
    rw [Finset.sum_comm]
    simp_rw [winner_sum_one_u115 s hs]
    simp
  calc
    s.card * winCount s x = ∑ y ∈ s, winCount s y := by
      have heq : (∑ y ∈ s, winCount s y) = ∑ y ∈ s, winCount s x := by
        apply Finset.sum_congr rfl
        intro y hy
        exact winCount_eq s hy hx
      rw [heq]
      simp
    _ = Fintype.card (Equiv.Perm α) := htotal

end ryo.Planar.PriorityWin
end Unit115
section Unit116
-- ryo.SeedChoiceOfficial
open SimpleGraph Finset
open scoped Classical
namespace ryo.OfficialChoice

variable {S W : Type*} [Fintype S] [DecidableEq S]
  [Fintype W] [DecidableEq W] [LinearOrder W]

noncomputable def activeChoiceSources (P : S → Finset W) (R : Finset W) : Finset S := by
  classical
  exact Finset.univ.filter (fun s => ((P s) ∩ R).Nonempty)

private theorem active_pool_nonempty (P : S → Finset W) (R : Finset W)
    (s : activeChoiceSources P R) : ((P s.1) ∩ R).Nonempty := by
  have hs := s.2
  simp only [activeChoiceSources, Finset.mem_filter, Finset.mem_univ, true_and] at hs
  exact hs

noncomputable def pickedTarget (P : S → Finset W) (R : Finset W)
    (π : Equiv.Perm W) (s : activeChoiceSources P R) : (↑R : Set W) := by
  classical
  let Q : Finset W := P s.1 ∩ R
  have hQ : Q.Nonempty := active_pool_nonempty P R s
  let w : W := (Q.exists_min_image π hQ).choose
  have hw : w ∈ Q := (Q.exists_min_image π hQ).choose_spec.1
  exact ⟨w, (Finset.mem_inter.mp hw).2⟩

private theorem pickedTarget_mem (P : S → Finset W) (R : Finset W)
    (π : Equiv.Perm W) (s : activeChoiceSources P R) :
    (pickedTarget P R π s).1 ∈ P s.1 := by
  classical
  unfold pickedTarget
  exact (Finset.mem_inter.mp (((P s.1 ∩ R).exists_min_image π
    (active_pool_nonempty P R s)).choose_spec.1)).1

private theorem pickedTarget_wins (P : S → Finset W) (R : Finset W)
    (π : Equiv.Perm W) (s : activeChoiceSources P R) :
    ryo.Planar.PriorityWin.Wins (P s.1 ∩ R) π
      (pickedTarget P R π s).1 := by
  classical
  unfold ryo.Planar.PriorityWin.Wins pickedTarget
  exact ((P s.1 ∩ R).exists_min_image π
    (active_pool_nonempty P R s)).choose_spec

/-- Edges witnessed by a source absorbed into one of their two surviving
targets. This is a symmetric simple graph. -/
noncomputable def seedChoiceGraph (P : S → Finset W) (R : Finset W)
    (π : Equiv.Perm W) : SimpleGraph (↑R : Set W) where
  Adj u v := u ≠ v ∧ ∃ s : (↑(activeChoiceSources P R) : Set S),
    (pickedTarget P R π s = u ∧ v.1 ∈ P s.1) ∨
    (pickedTarget P R π s = v ∧ u.1 ∈ P s.1)
  symm := ⟨by
    intro u v h
    exact ⟨h.1.symm, by
      obtain ⟨s, hsw⟩ := h.2
      exact ⟨s, hsw.elim Or.inr Or.inl⟩⟩⟩
  loopless := ⟨by
    intro u h
    exact h.1 rfl⟩

private theorem picked_eq_of_wins (P : S → Finset W) (R : Finset W)
    (π : Equiv.Perm W) (s : (↑(activeChoiceSources P R) : Set S))
    (a : (↑R : Set W))
    (ha : ryo.Planar.PriorityWin.Wins (P s.1 ∩ R) π a.1) :
    pickedTarget P R π s = a := by
  have hp := pickedTarget_wins P R π s
  have hpa : π (pickedTarget P R π s).1 ≤ π a.1 := hp.2 a.1 ha.1
  have hap : π a.1 ≤ π (pickedTarget P R π s).1 := ha.2 _ hp.1
  exact Subtype.ext (π.injective (le_antisymm hpa hap))

/-- The fixed pair event from the probability calculation creates a real
edge of the single graph built from the shared priority permutation. -/
theorem seedChoiceGraph_adj_of_wins (P : S → Finset W) (R : Finset W)
    (π : Equiv.Perm W) (s : S) (a b : W)
    (haR : a ∈ R) (hbR : b ∈ R)
    (haP : a ∈ P s) (hbP : b ∈ P s) (hne : a ≠ b)
    (hwin : ryo.Planar.PriorityWin.Wins (P s ∩ R) π a) :
    (seedChoiceGraph P R π).Adj ⟨a, haR⟩ ⟨b, hbR⟩ := by
  let as : (↑(activeChoiceSources P R) : Set S) :=
    ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      ⟨a, Finset.mem_inter.mpr ⟨haP, haR⟩⟩⟩⟩
  have hpair : (⟨a, haR⟩ : (↑R : Set W)) ≠ ⟨b, hbR⟩ := by
    intro h
    exact hne (congrArg Subtype.val h)
  change (⟨a, haR⟩ : (↑R : Set W)) ≠ ⟨b, hbR⟩ ∧
    ∃ t : (↑(activeChoiceSources P R) : Set S),
      (pickedTarget P R π t = ⟨a, haR⟩ ∧ b ∈ P t.1) ∨
      (pickedTarget P R π t = ⟨b, hbR⟩ ∧ a ∈ P t.1)
  exact ⟨hpair, ⟨as, Or.inl ⟨picked_eq_of_wins P R π as ⟨a, haR⟩ hwin, hbP⟩⟩⟩

/-- The entire graph produced by one common target order is a minor, not
merely the single edge selected in `seedChoiceGraph_adj_of_wins`. -/
theorem seed_choice_minor
    {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) (P : S → Finset W) (R : Finset W)
    (π : Equiv.Perm W)
    (target : W → Finset V) (source : S → Finset V)
    (hTnonempty : ∀ u ∈ R, (target u).Nonempty)
    (hTconn : ∀ u ∈ R, (G.induce (↑(target u) : Set V)).Connected)
    (hSconn : ∀ s ∈ activeChoiceSources P R,
      (G.induce (↑(source s) : Set V)).Connected)
    (hTT : ∀ u ∈ R, ∀ v ∈ R, u ≠ v → Disjoint (target u) (target v))
    (hSS : ∀ s ∈ activeChoiceSources P R,
      ∀ t ∈ activeChoiceSources P R, s ≠ t → Disjoint (source s) (source t))
    (hST : ∀ s ∈ activeChoiceSources P R,
      ∀ u ∈ R, Disjoint (source s) (target u))
    (hConnector : ∀ s ∈ activeChoiceSources P R,
      ∀ u ∈ P s, ∃ a ∈ source s, ∃ b ∈ target u, G.Adj a b) :
    (∀ u, ((fun u => (↑(mergedSupport (fun v : (↑R : Set W) => target v.1) (fun s : (↑(activeChoiceSources P R) : Set S) => source s.1) (pickedTarget P R π) u) : Set V)) u).Nonempty) ∧
    (∀ u, (G.induce ((fun u => (↑(mergedSupport (fun v : (↑R : Set W) => target v.1) (fun s : (↑(activeChoiceSources P R) : Set S) => source s.1) (pickedTarget P R π) u) : Set V)) u)).Connected) ∧
    (∀ {u v}, u ≠ v → Disjoint ((fun u => (↑(mergedSupport (fun v : (↑R : Set W) => target v.1) (fun s : (↑(activeChoiceSources P R) : Set S) => source s.1) (pickedTarget P R π) u) : Set V)) u) ((fun u => (↑(mergedSupport (fun v : (↑R : Set W) => target v.1) (fun s : (↑(activeChoiceSources P R) : Set S) => source s.1) (pickedTarget P R π) u) : Set V)) v)) ∧
    (∀ {u v}, (seedChoiceGraph P R π).Adj u v →
      ∃ a ∈ ((fun u => (↑(mergedSupport (fun v : (↑R : Set W) => target v.1) (fun s : (↑(activeChoiceSources P R) : Set S) => source s.1) (pickedTarget P R π) u) : Set V)) u), ∃ b ∈ ((fun u => (↑(mergedSupport (fun v : (↑R : Set W) => target v.1) (fun s : (↑(activeChoiceSources P R) : Set S) => source s.1) (pickedTarget P R π) u) : Set V)) v), G.Adj a b) := by
  classical
  apply choice_merge_minor G (seedChoiceGraph P R π)
    (fun v : (↑R : Set W) => target v.1)
    (fun s : (↑(activeChoiceSources P R) : Set S) => source s.1)
    (pickedTarget P R π)
  · intro u
    exact hTnonempty u.1 u.2
  · intro u
    exact hTconn u.1 u.2
  · intro s
    exact hSconn s.1 s.2
  · intro u v hne
    exact hTT u.1 u.2 v.1 v.2 (by
      intro h
      exact hne (Subtype.ext h))
  · intro s t hne
    exact hSS s.1 s.2 t.1 t.2 (by
      intro h
      exact hne (Subtype.ext h))
  · intro s u
    exact hST s.1 s.2 u.1 u.2
  · intro s
    exact hConnector s.1 s.2 (pickedTarget P R π s).1
      (pickedTarget_mem P R π s)
  · intro u v huv
    change u ≠ v ∧ ∃ s : (↑(activeChoiceSources P R) : Set S),
      (pickedTarget P R π s = u ∧ v.1 ∈ P s.1) ∨
      (pickedTarget P R π s = v ∧ u.1 ∈ P s.1) at huv
    rcases huv.2 with ⟨s, hs⟩
    rcases hs with ⟨hsu, hPv⟩ | ⟨hsv, hPu⟩
    · left
      exact ⟨s, hsu, hConnector s.1 s.2 v.1 hPv⟩
    · right
      exact ⟨s, hsv, hConnector s.1 s.2 u.1 hPu⟩

/-- The common sample and common priority order produce at most three edges
per retained target when the original graph is Wagner planar. -/
theorem seed_choice_edges_le
    {V : Type*} [Finite V] (G : SimpleGraph V)
    (P : S → Finset W) (R : Finset W) (π : Equiv.Perm W)
    (target : W → Finset V) (source : S → Finset V)
    {RG : G.RotationScheme} (hplanar : RG.IsPlanarMap)
    (hTnonempty : ∀ u ∈ R, (target u).Nonempty)
    (hTconn : ∀ u ∈ R, (G.induce (↑(target u) : Set V)).Connected)
    (hSconn : ∀ s ∈ activeChoiceSources P R,
      (G.induce (↑(source s) : Set V)).Connected)
    (hTT : ∀ u ∈ R, ∀ v ∈ R, u ≠ v → Disjoint (target u) (target v))
    (hSS : ∀ s ∈ activeChoiceSources P R,
      ∀ t ∈ activeChoiceSources P R, s ≠ t → Disjoint (source s) (source t))
    (hST : ∀ s ∈ activeChoiceSources P R,
      ∀ u ∈ R, Disjoint (source s) (target u))
    (hConnector : ∀ s ∈ activeChoiceSources P R,
      ∀ u ∈ P s, ∃ a ∈ source s, ∃ b ∈ target u, G.Adj a b) :
    (seedChoiceGraph P R π).edgeSet.ncard ≤ 3 * R.card := by
  classical
  have hm := seed_choice_minor G P R π target source hTnonempty hTconn
    hSconn hTT hSS hST hConnector
  have hb := hplanar.branchSet_edge_bound
    (fun u => (↑(mergedSupport
      (fun v : (↑R : Set W) => target v.1)
      (fun s : (↑(activeChoiceSources P R) : Set S) => source s.1)
      (pickedTarget P R π) u) : Set V)) hm.1 hm.2.1 hm.2.2.1 hm.2.2.2
  simpa only [Nat.card_coe_set_eq, Set.ncard_coe_finset] using hb

end ryo.OfficialChoice
end Unit116
section Unit117
-- ryo.PairPriorityCount
open Finset
open scoped Classical
namespace ryo.Planar

theorem product_filter_count {A B : Type*} [DecidableEq A] [DecidableEq B]
    (X : Finset A) (Y : Finset B) (P : A → Prop) (Q : A → B → Prop) :
    ((X.product Y).filter (fun z => P z.1 ∧ Q z.1 z.2)).card =
      ∑ x ∈ X.filter P, (Y.filter (Q x)).card := by
  classical
  simp only [Finset.card_filter, Finset.sum_filter]
  rw [show (∑ i ∈ X.product Y, if P i.1 ∧ Q i.1 i.2 then (1 : ℕ) else 0) =
      ∑ x ∈ X, ∑ y ∈ Y, if P x ∧ Q x y then (1 : ℕ) else 0 from
        Finset.sum_product' X Y (fun x y => if P x ∧ Q x y then (1 : ℕ) else 0)]
  apply Finset.sum_congr rfl
  intro x hx
  split_ifs with h
  · simp [h]
  · simp [h]

/-- One global permutation suffices for every source: independence among
sources is unnecessary for each fixed source's marginal winner count. -/
theorem sample_priority_fraction
    {A W : Type*} [Fintype W] [DecidableEq W] [LinearOrder W]
    [DecidableEq A]
    (X : Finset A) (good : A → Prop) (F : A → Finset W)
    (y : W) (p Z : ℕ)
    (hgood : X.card ≤ p * (X.filter good).card)
    (hmem : ∀ x ∈ X.filter good, y ∈ F x)
    (hFcard : ∀ x ∈ X.filter good, (F x).card ≤ Z) :
    X.card * Fintype.card (Equiv.Perm W) ≤
      (p * Z) *
        ((X.product (Finset.univ : Finset (Equiv.Perm W))).filter
          (fun z => good z.1 ∧ ryo.Planar.PriorityWin.Wins (F z.1) z.2 y)).card := by
  classical
  let Y : Finset (Equiv.Perm W) := Finset.univ
  let Xg : Finset A := X.filter good
  let Q : A → Equiv.Perm W → Prop :=
    fun x π => ryo.Planar.PriorityWin.Wins (F x) π y
  have hwincount (x : A) : (Y.filter (Q x)).card =
      ryo.Planar.PriorityWin.winCount (F x) y := by
    unfold ryo.Planar.PriorityWin.winCount
    simpa only [Y, Q] using (Finset.card_filter (Q x) Y)
  have hper (x : A) (hx : x ∈ Xg) :
      Fintype.card (Equiv.Perm W) ≤ Z * (Y.filter (Q x)).card := by
    have hy : y ∈ F x := hmem x hx
    have hne : (F x).Nonempty := ⟨y, hy⟩
    have hwin := ryo.Planar.PriorityWin.card_mul_winCount (F x) hne y hy
    rw [hwincount]
    calc
      Fintype.card (Equiv.Perm W) = (F x).card *
        ryo.Planar.PriorityWin.winCount (F x) y := hwin.symm
      _ ≤ Z * ryo.Planar.PriorityWin.winCount (F x) y :=
        Nat.mul_le_mul_right _ (hFcard x hx)
  have hsum : Xg.card * Fintype.card (Equiv.Perm W) ≤
      Z * ∑ x ∈ Xg, (Y.filter (Q x)).card := by
    calc
      Xg.card * Fintype.card (Equiv.Perm W) =
          ∑ _x ∈ Xg, Fintype.card (Equiv.Perm W) := by simp
      _ ≤ ∑ x ∈ Xg, Z * (Y.filter (Q x)).card := by
        apply Finset.sum_le_sum
        intro x hx
        exact hper x hx
      _ = Z * ∑ x ∈ Xg, (Y.filter (Q x)).card := by rw [Finset.mul_sum]
  have hprod : ((X.product Y).filter (fun z => good z.1 ∧ Q z.1 z.2)).card =
      ∑ x ∈ Xg, (Y.filter (Q x)).card :=
    product_filter_count X Y good Q
  have hstep : X.card * Fintype.card (Equiv.Perm W) ≤
      p * (Xg.card * Fintype.card (Equiv.Perm W)) :=
    by simpa only [Nat.mul_assoc, Xg] using
      Nat.mul_le_mul_right (Fintype.card (Equiv.Perm W)) hgood
  calc
    X.card * Fintype.card (Equiv.Perm W) ≤
        p * (Xg.card * Fintype.card (Equiv.Perm W)) := hstep
    _ ≤ p * (Z * ∑ x ∈ Xg, (Y.filter (Q x)).card) :=
      Nat.mul_le_mul_left p hsum
    _ = (p * Z) * ((X.product Y).filter
        (fun z => good z.1 ∧ Q z.1 z.2)).card := by rw [hprod]; ring
    _ = (p * Z) * ((X.product (Finset.univ : Finset (Equiv.Perm W))).filter
        (fun z => good z.1 ∧ ryo.Planar.PriorityWin.Wins (F z.1) z.2 y)).card := rfl

/-- The common sample and one common target ordering give each witnessed pair
the `p/Z` retention fraction required by the co-occurrence count. -/
theorem pair_sample_priority_fraction
    {W : Type*} [Fintype W] [DecidableEq W] [LinearOrder W]
    (C : SimpleGraph W) (D : ℕ) (hdeg : ∀ x, C.degree x ≤ D)
    (P : Finset W) (a b : W) (hab : ¬ C.Adj a b)
    (ha : a ∈ P) (Z : ℕ) (hP : P.card ≤ Z) :
    2 ^ (Fintype.card W) * Fintype.card (Equiv.Perm W) ≤
      (2 ^ (2 * (D + 1)) * Z) *
        (((Finset.univ : Finset W).powerset.product
          (Finset.univ : Finset (Equiv.Perm W))).filter
          (fun z =>
            ryo.SamplingCount.sampledRetained C z.1 a ∧
            ryo.SamplingCount.sampledRetained C z.1 b ∧
            ryo.Planar.PriorityWin.Wins
              (P.filter (ryo.SamplingCount.sampledRetained C z.1)) z.2 a)).card := by
  classical
  let X : Finset (Finset W) := Finset.univ.powerset
  let good : Finset W → Prop := fun S =>
    ryo.SamplingCount.sampledRetained C S a ∧
    ryo.SamplingCount.sampledRetained C S b
  let F : Finset W → Finset W := fun S =>
    P.filter (ryo.SamplingCount.sampledRetained C S)
  have hgood : X.card ≤
      2 ^ (2 * (D + 1)) * (X.filter good).card := by
    simpa only [X, good, Finset.card_powerset, Finset.card_univ] using
      ryo.SamplingCount.pair_retained_fraction C D hdeg a b hab
  have hmem : ∀ S ∈ X.filter good, a ∈ F S := by
    intro S hS
    exact Finset.mem_filter.mpr ⟨ha, (Finset.mem_filter.mp hS).2.1⟩
  have hFcard : ∀ S ∈ X.filter good, (F S).card ≤ Z := by
    intro S _
    exact (Finset.card_filter_le _ _).trans hP
  have h := sample_priority_fraction X good F a
    (2 ^ (2 * (D + 1))) Z (by
      simpa only [X, good, Finset.card_powerset, Finset.card_univ] using
        ryo.SamplingCount.pair_retained_fraction C D hdeg a b hab) (by
      intro S hS
      have hsGood : good S := by
        simp only [Finset.mem_filter] at hS
        exact hS.2
      exact Finset.mem_filter.mpr ⟨ha, hsGood.1⟩) (by
      intro S _
      exact (Finset.card_filter_le _ _).trans hP)
  simpa only [X, good, F, Finset.card_powerset, Finset.card_univ, and_assoc] using h

end ryo.Planar
end Unit117
section Unit118
-- ryo.ChoiceCountOfficial
open Finset
open scoped Classical
namespace ryo.OfficialChoice

/-- Denominator-free finite expectation transfer. -/
theorem finite_pair_count_transfer {E Ω : Type*}
    [Fintype E] [Fintype Ω]
    (keep : E → Ω → Prop) (A K : ℕ)
    (hpositive : 0 < Fintype.card Ω)
    (hmarginal : ∀ e : E,
      Fintype.card Ω ≤ K * (Finset.univ.filter (keep e)).card)
    (houtcome : ∀ ω : Ω,
      (Finset.univ.filter (fun e : E => keep e ω)).card ≤ A) :
    Fintype.card E ≤ K * A := by
  classical
  have hdouble : ∑ e : E, (Finset.univ.filter (keep e)).card =
      ∑ ω : Ω, (Finset.univ.filter (fun e : E => keep e ω)).card := by
    simp only [Finset.card_filter]
    rw [Finset.sum_comm]
  have hlower : Fintype.card E * Fintype.card Ω ≤
      K * ∑ e : E, (Finset.univ.filter (keep e)).card := by
    calc
      Fintype.card E * Fintype.card Ω = ∑ _e : E, Fintype.card Ω := by simp
      _ ≤ ∑ e : E, K * (Finset.univ.filter (keep e)).card :=
        Finset.sum_le_sum (fun e _ => hmarginal e)
      _ = K * ∑ e : E, (Finset.univ.filter (keep e)).card := by
        rw [Finset.mul_sum]
  have hupper : ∑ ω : Ω,
      (Finset.univ.filter (fun e : E => keep e ω)).card ≤
      Fintype.card Ω * A := by
    calc
      _ ≤ ∑ _ω : Ω, A := Finset.sum_le_sum (fun ω _ => houtcome ω)
      _ = Fintype.card Ω * A := by simp
  rw [hdouble] at hlower
  have hh := hlower.trans (Nat.mul_le_mul_left K hupper)
  nlinarith

/-- A kept edge family with injective ambient-edge labels is bounded by
the edge set of the per-seed graph. -/
theorem kept_edge_count_le_type {W E : Type*}
    [Fintype E] [Fintype W]
    (R : Finset W) (H : SimpleGraph (↑R : Set W))
    (keep : E → Prop) (edge : E → Sym2 W)
    (a b : E → W)
    (hedge : Function.Injective edge)
    (horient : ∀ e, edge e = s(a e, b e))
    (hkept : ∀ e, keep e →
      ∃ ha : a e ∈ R, ∃ hb : b e ∈ R,
        H.Adj ⟨a e, ha⟩ ⟨b e, hb⟩) :
    (Finset.univ.filter keep).card ≤ H.edgeSet.ncard := by
  classical
  let K := Finset.univ.filter keep
  have hdata (e : (↑K : Set E)) :
      ∃ ha : a e.1 ∈ R, ∃ hb : b e.1 ∈ R,
        H.Adj ⟨a e.1, ha⟩ ⟨b e.1, hb⟩ :=
    hkept e.1 (Finset.mem_filter.mp e.2).2
  let f : (↑K : Set E) → H.edgeSet := fun e =>
    ⟨s(⟨a e.1, (hdata e).choose⟩,
      ⟨b e.1, (hdata e).choose_spec.choose⟩),
      H.mem_edgeSet.mpr (hdata e).choose_spec.choose_spec⟩
  have hf : Function.Injective f := by
    intro e₁ e₂ heq
    have hs : (f e₁).1 = (f e₂).1 := congrArg Subtype.val heq
    have hv := congrArg (Sym2.map Subtype.val) hs
    simp only [f, Sym2.map_mk] at hv
    apply Subtype.ext
    apply hedge
    calc
      edge e₁.1 = s(a e₁.1, b e₁.1) := horient e₁.1
      _ = s(a e₂.1, b e₂.1) := hv
      _ = edge e₂.1 := (horient e₂.1).symm
  have hc := Nat.card_le_card_of_injective f hf
  change Nat.card (↑K : Set E) ≤ Nat.card H.edgeSet at hc
  simpa only [Nat.card_coe_set_eq, Set.ncard_coe_finset, K] using hc

/-! A single conditional co-occurrence count. The target universe W can be
an arbitrary induced target subset, represented as a subtype upstream. -/
theorem nonconflicting_choice_edges_le
    {V S W : Type*} [Finite V] [DecidableEq V] [Fintype S] [DecidableEq S]
    [Fintype W] [DecidableEq W] [LinearOrder W]
    (G : SimpleGraph V) (C : SimpleGraph W)
    (P : S → Finset W) (E : Finset (Sym2 W))
    (src : Sym2 W → S) (a b : Sym2 W → W)
    (target : W → Finset V) (source : S → Finset V)
    (D Z : ℕ)
    {RG : G.RotationScheme} (hplanar : RG.IsPlanarMap)
    (hdeg : ∀ x, C.degree x ≤ D)
    (horient : ∀ e ∈ E, e = s(a e, b e))
    (hdistinct : ∀ e ∈ E, a e ≠ b e)
    (hpair : ∀ e ∈ E, a e ∈ P (src e) ∧ b e ∈ P (src e) ∧
      ¬ C.Adj (a e) (b e))
    (hpool : ∀ e ∈ E, (P (src e)).card ≤ Z)
    (hTnonempty : ∀ u, (target u).Nonempty)
    (hTconn : ∀ u, (G.induce (↑(target u) : Set V)).Connected)
    (hSconn : ∀ s, (G.induce (↑(source s) : Set V)).Connected)
    (hTT : ∀ u v, u ≠ v → ¬ C.Adj u v →
      Disjoint (target u) (target v))
    (hSS : ∀ s t, s ≠ t → Disjoint (source s) (source t))
    (hST : ∀ s u, Disjoint (source s) (target u))
    (hConnector : ∀ s u, u ∈ P s →
      ∃ x ∈ source s, ∃ y ∈ target u, G.Adj x y) :
    E.card ≤ (3 * 2 ^ (2 * (D + 1)) * Z) * Fintype.card W := by
  classical
  let retained (S₀ : Finset W) : Finset W :=
    Finset.univ.filter (ryo.SamplingCount.sampledRetained C S₀)
  let keep (e : (↑E : Set (Sym2 W)))
      (ω : Finset W × Equiv.Perm W) : Prop :=
    ryo.SamplingCount.sampledRetained C ω.1 (a e.1) ∧
    ryo.SamplingCount.sampledRetained C ω.1 (b e.1) ∧
    ryo.Planar.PriorityWin.Wins
      ((P (src e.1)).filter (ryo.SamplingCount.sampledRetained C ω.1))
      ω.2 (a e.1)
  have hmarginal (e : (↑E : Set (Sym2 W))) :
      Fintype.card (Finset W × Equiv.Perm W) ≤
        (2 ^ (2 * (D + 1)) * Z) *
          (Finset.univ.filter (keep e)).card := by
    have he := hpair e.1 e.2
    have h := ryo.Planar.pair_sample_priority_fraction C D hdeg
      (P (src e.1)) (a e.1) (b e.1) he.2.2 he.1 Z (hpool e.1 e.2)
    have hspace :
        ((Finset.univ : Finset W).powerset.product
          (Finset.univ : Finset (Equiv.Perm W))) =
        (Finset.univ : Finset (Finset W × Equiv.Perm W)) := by
      ext z
      simp
    rw [hspace] at h
    simpa only [Fintype.card_prod, Fintype.card_finset, keep] using h
  have houtcome (ω : Finset W × Equiv.Perm W) :
      (Finset.univ.filter (fun e : (↑E : Set (Sym2 W)) => keep e ω)).card ≤
      3 * Fintype.card W := by
    let R := retained ω.1
    let H := seedChoiceGraph P R ω.2
    have hlink (e : (↑E : Set (Sym2 W))) (hk : keep e ω) :
        ∃ ha : a e.1 ∈ R, ∃ hb : b e.1 ∈ R,
          H.Adj ⟨a e.1, ha⟩ ⟨b e.1, hb⟩ := by
      have he := hpair e.1 e.2
      have haR : a e.1 ∈ R := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk.1⟩
      have hbR : b e.1 ∈ R := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk.2.1⟩
      have hne : a e.1 ≠ b e.1 := hdistinct e.1 e.2
      have hwin : ryo.Planar.PriorityWin.Wins
          (P (src e.1) ∩ R) ω.2 (a e.1) := by
        convert hk.2.2 using 1
        ext x
        simp only [Finset.mem_inter, Finset.mem_filter, Finset.mem_univ,
          true_and, R, retained]
      exact ⟨haR, hbR,
        seedChoiceGraph_adj_of_wins P R ω.2 (src e.1) (a e.1) (b e.1)
          haR hbR he.1 he.2.1 hne hwin⟩
    have hkeepbound' :
        (Finset.univ.filter (fun e : (↑E : Set (Sym2 W)) => keep e ω)).card ≤
        H.edgeSet.ncard := by
      convert kept_edge_count_le_type R H (fun e => keep e ω)
        (fun e => e.1) (fun e => a e.1) (fun e => b e.1)
        Subtype.val_injective (fun e => horient e.1 e.2) hlink
    have hkeepbound := hkeepbound'
    have hseed : H.edgeSet.ncard ≤ 3 * R.card := by
      apply seed_choice_edges_le G P R ω.2 target source hplanar
      · intro u _; exact hTnonempty u
      · intro u _; exact hTconn u
      · intro s _; exact hSconn s
      · intro u hu v hv huv
        apply hTT u v huv
        have hu' : ryo.SamplingCount.sampledRetained C ω.1 u :=
          (Finset.mem_filter.mp hu).2
        have hvS : v ∈ ω.1 :=
          (Finset.mem_filter.mp hv).2.1
        intro huvC
        exact (Finset.disjoint_left.mp hu'.2 hvS)
          (C.mem_neighborFinset u v |>.mpr huvC)
      · intro s _ t _ hst; exact hSS s t hst
      · intro s _ u _; exact hST s u
      · intro s _ u hu; exact hConnector s u hu
    have hR : R.card ≤ Fintype.card W := by
      simpa only [Finset.card_univ] using
        Finset.card_le_card (Finset.subset_univ R)
    omega
  have hpositive : 0 < Fintype.card (Finset W × Equiv.Perm W) := by
    positivity
  have hfinal := finite_pair_count_transfer keep
    (3 * Fintype.card W) (2 ^ (2 * (D + 1)) * Z)
    hpositive (by
      intro e
      convert hmarginal e using 1
      congr 1
      congr 1
      ext ω
      simp) (by
      intro ω
      convert houtcome ω using 1
      congr 1
      ext e
      simp)
  have hcard : Fintype.card (↑E : Set (Sym2 W)) = E.card := by
    simp
  rw [hcard] at hfinal
  simpa only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using hfinal

end ryo.OfficialChoice
end Unit118
section Unit119
-- ryo.PlaneChoiceCount
open SimpleGraph
open scoped Classical

namespace ryo.PlaneDrawingBridge

/-- The seed-wise co-occurrence bound for an official plane Boolean graph,
conditional on explicit support and connector data. -/
theorem nonconflicting_choice_edges_le {n : ℕ} {S W : Type*}
    [Fintype S] [DecidableEq S] [Fintype W] [DecidableEq W] [LinearOrder W]
    (g : AtlasA.Graph n) (hg : AtlasA.simple g) (hp : AtlasA.plane g)
    (C : SimpleGraph W) (P : S → Finset W) (E : Finset (Sym2 W))
    (src : Sym2 W → S) (a b : Sym2 W → W)
    (target : W → Finset (Fin n)) (source : S → Finset (Fin n))
    (D Z : ℕ)
    (hdeg : ∀ x, C.degree x ≤ D)
    (horient : ∀ e ∈ E, e = s(a e, b e))
    (hdistinct : ∀ e ∈ E, a e ≠ b e)
    (hpair : ∀ e ∈ E, a e ∈ P (src e) ∧ b e ∈ P (src e) ∧
      ¬ C.Adj (a e) (b e))
    (hpool : ∀ e ∈ E, (P (src e)).card ≤ Z)
    (hTnonempty : ∀ u, (target u).Nonempty)
    (hTconn : ∀ u, ((graph g).induce (↑(target u) : Set (Fin n))).Connected)
    (hSconn : ∀ s, ((graph g).induce (↑(source s) : Set (Fin n))).Connected)
    (hTT : ∀ u v, u ≠ v → ¬ C.Adj u v → Disjoint (target u) (target v))
    (hSS : ∀ s t, s ≠ t → Disjoint (source s) (source t))
    (hST : ∀ s u, Disjoint (source s) (target u))
    (hConnector : ∀ s u, u ∈ P s →
      ∃ x ∈ source s, ∃ y ∈ target u, (graph g).Adj x y) :
    E.card ≤ (3 * 2 ^ (2 * (D + 1)) * Z) * Fintype.card W := by
  obtain ⟨p, hd⟩ := straightLineDrawing_of_plane g hg hp
  have hmap := SimpleGraph.isPlanarMap_geomCCWRotationScheme (graph g) p hd
  exact ryo.OfficialChoice.nonconflicting_choice_edges_le
    (graph g) C P E src a b target source D Z hmap hdeg horient
    hdistinct hpair hpool hTnonempty hTconn hSconn hTT hSS hST hConnector

end ryo.PlaneDrawingBridge
end Unit119
section Unit120
-- ryo.TargetChoicePlanarCount
open Finset SimpleGraph
open scoped Classical BigOperators
namespace ryo.Planar.TargetChoice

open ryo.Planar.BagState
open ryo.Planar.ChoiceFamily

/-- A nonconflicting edge of the actual co-occurrence graph, after
restricting to any target set, has an actual common-choice source. -/
theorem nonconflicting_edge_witness {n : ℕ}
    {G : SimpleGraph (Fin n)} (Q : State G)
    (r : ℕ) (bin : Fin n → ℕ) (bit : ℕ → Bool)
    (R V : Finset (Fin n))
    (e : Sym2 V)
    (he : e ∈ (((cooccurrence Q r bin bit R) ⊓
      Q.supportConflictᶜ).induce (↑V : Set (Fin n))).edgeFinset) :
    ∃ x ∈ R,
      e.out.1.1 ∈ highestTargets Q r bin bit x ∧
      e.out.2.1 ∈ highestTargets Q r bin bit x ∧
      ¬ Q.supportConflict.Adj e.out.1.1 e.out.2.1 := by
  have ha : (((cooccurrence Q r bin bit R) ⊓
      Q.supportConflictᶜ).induce (↑V : Set (Fin n))).Adj
      e.out.1 e.out.2 := by
    have he' := SimpleGraph.mem_edgeFinset.mp he
    rw [← e.out_eq] at he'
    exact ((((cooccurrence Q r bin bit R) ⊓
      Q.supportConflictᶜ).induce (↑V : Set (Fin n))).mem_edgeSet).mp he'
  obtain ⟨hco, hc⟩ := ha
  obtain ⟨hne, x, hx, hu, hv⟩ := hco
  exact ⟨x, hx, hu, hv, hc.2⟩

/-- Restricting the conflict graph to a target subset cannot increase its
degree. -/
theorem induced_conflict_degree_le {n : ℕ}
    {G : SimpleGraph (Fin n)} (Q : State G) (V : Finset (Fin n))
    (D : ℕ) (hD : ∀ x, Q.supportConflict.degree x ≤ D)
    (u : ↑(↑V : Set (Fin n))) :
    (Q.supportConflict.induce (↑V : Set (Fin n))).degree u ≤ D := by
  classical
  let H := Q.supportConflict.induce (↑V : Set (Fin n))
  let N := H.neighborFinset u
  have hsub : N.image Subtype.val ⊆ Q.supportConflict.neighborFinset u.1 := by
    intro x hx
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hx
    exact (Q.supportConflict.mem_neighborFinset u.1 v.1).mpr
      ((H.mem_neighborFinset u v).mp hv)
  calc
    H.degree u = N.card := (H.card_neighborFinset_eq_degree u).symm
    _ = (N.image Subtype.val).card :=
      (Finset.card_image_iff.mpr (fun x hx y hy h => Subtype.ext h)).symm
    _ ≤ (Q.supportConflict.neighborFinset u.1).card :=
      Finset.card_le_card hsub
    _ = Q.supportConflict.degree u.1 :=
      Q.supportConflict.card_neighborFinset_eq_degree u.1
    _ ≤ D := hD u.1

/-- A selected target set restricted to an arbitrary target universe never
gets larger. -/
theorem restricted_choice_card_le {n : ℕ}
    (V P : Finset (Fin n)) :
    ((Finset.univ : Finset V).filter (fun u => u.1 ∈ P)).card ≤ P.card := by
  classical
  let U := (Finset.univ : Finset V).filter (fun u => u.1 ∈ P)
  have hsub : U.image Subtype.val ⊆ P := by
    intro u hu
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hu
    exact (Finset.mem_filter.mp hv).2
  calc
    U.card = (U.image Subtype.val).card :=
      (Finset.card_image_iff.mpr (fun x hx y hy h => Subtype.ext h)).symm
    _ ≤ P.card := Finset.card_le_card hsub

end ryo.Planar.TargetChoice

namespace ryo.Planar.TargetChoice
open ryo.Planar.BagState
open ryo.Planar.ChoiceFamily

/-- Choose a representative source for every edge of an induced actual
nonconflicting co-occurrence graph. Outside that edge set the value is an
arbitrary existing representative. -/
noncomputable def edgeSource {n : ℕ} {G : SimpleGraph (Fin n)}
    (Q : State G) (r : ℕ) (bin : Fin n → ℕ) (bit : ℕ → Bool)
    (R V : Finset (Fin n))
    (i₀ : indices R (highestTargets Q r bin bit))
    (e : Sym2 V) : indices R (highestTargets Q r bin bit) := by
  classical
  let E := (((cooccurrence Q r bin bit R) ⊓
    Q.supportConflictᶜ).induce (↑V : Set (Fin n))).edgeFinset
  if he : e ∈ E then
    let h := nonconflicting_edge_witness Q r bin bit R V e he
    let x := Classical.choose h
    have hx : x ∈ R := (Classical.choose_spec h).1
    exact ⟨rep R (highestTargets Q r bin bit) x,
      Finset.mem_image.mpr ⟨x, hx, rfl⟩⟩
  else
    exact i₀

theorem edgeSource_pair {n : ℕ} {G : SimpleGraph (Fin n)}
    (Q : State G) (r : ℕ) (bin : Fin n → ℕ) (bit : ℕ → Bool)
    (R V : Finset (Fin n))
    (i₀ : indices R (highestTargets Q r bin bit))
    (e : Sym2 V)
    (he : e ∈ (((cooccurrence Q r bin bit R) ⊓
      Q.supportConflictᶜ).induce (↑V : Set (Fin n))).edgeFinset) :
    e.out.1.1 ∈ highestTargets Q r bin bit
        (edgeSource Q r bin bit R V i₀ e).1 ∧
      e.out.2.1 ∈ highestTargets Q r bin bit
        (edgeSource Q r bin bit R V i₀ e).1 ∧
      ¬ Q.supportConflict.Adj e.out.1.1 e.out.2.1 := by
  classical
  let h := nonconflicting_edge_witness Q r bin bit R V e he
  let x := Classical.choose h
  have hs := Classical.choose_spec h
  have hrep : highestTargets Q r bin bit
      (rep R (highestTargets Q r bin bit) x) =
      highestTargets Q r bin bit x := rep_choice R _ hs.1
  have heq : (edgeSource Q r bin bit R V i₀ e).1 =
      rep R (highestTargets Q r bin bit) x := by
    simp only [edgeSource, dif_pos he]
    rfl
  rw [heq, hrep]
  exact ⟨hs.2.1, hs.2.2.1, hs.2.2.2⟩

end ryo.Planar.TargetChoice

namespace ryo.Planar.TargetChoice
open ryo.Planar.BagState
open ryo.Planar.ChoiceFamily

/-- Apply the planar branch-set count to the actual corrected choices in
one frozen state, assuming source-target separation in that state. -/
theorem actual_nonconflicting_choice_edges_le {n : ℕ}
    (g : AtlasA.Graph n) (hg : AtlasA.simple g) (hp : AtlasA.plane g)
    (Q : State (ryo.PlaneDrawingBridge.graph g))
    (r : ℕ) (hr : 1 ≤ r) (bin : Fin n → ℕ) (bit : ℕ → Bool)
    (R V : Finset (Fin n)) (hR : R ⊆ Q.active) (hV : V ⊆ Q.active)
    (hstable : ∀ x ∈ R,
      ryo.StableTargets.targets Q.auxiliary
        (ryo.Planar.ExceptionalActualCenters.upward Q) r x =
      ryo.StableTargets.targets Q.auxiliary
        (ryo.Planar.ExceptionalActualCenters.upward Q) (5 * r) x)
    (hST : ∀ i ∈ indices R (highestTargets Q r bin bit), ∀ y ∈ V,
      Disjoint (ryo.StableCorridors.corridor Q.auxiliary Q.support r i)
        (Q.support y))
    (D Z : ℕ) (hD : ∀ x, Q.supportConflict.degree x ≤ D)
    (hpool : ∀ x ∈ R, (highestTargets Q r bin bit x).card ≤ Z) :
    ryo.Planar.ChoiceCount.edgeCount
      (cooccurrence Q r bin bit R ⊓ Q.supportConflictᶜ) V ≤
        (3 * 2 ^ (2 * (D + 1)) * Z) * V.card := by
  classical
  let choice := highestTargets Q r bin bit
  let I := indices R choice
  let H := (cooccurrence Q r bin bit R ⊓ Q.supportConflictᶜ).induce
    (↑V : Set (Fin n))
  let E := H.edgeFinset
  have hEcount : E.card = ryo.Planar.ChoiceCount.edgeCount
      (cooccurrence Q r bin bit R ⊓ Q.supportConflictᶜ) V := by
    apply congrArg Finset.card
    ext e
    simp only [E, H,
      SimpleGraph.mem_edgeFinset]
  by_cases hE : E.Nonempty
  · have hI : I.Nonempty := by
      obtain ⟨e, he⟩ := hE
      obtain ⟨x, hx, _, _, _⟩ := nonconflicting_edge_witness
        Q r bin bit R V e he
      exact ⟨rep R choice x, Finset.mem_image.mpr ⟨x, hx, rfl⟩⟩
    let i₀ : I := ⟨hI.choose, hI.choose_spec⟩
    let src : Sym2 V → I := edgeSource Q r bin bit R V i₀
    let P : I → Finset V := fun i =>
      Finset.univ.filter (fun u => u.1 ∈ choice i.1)
    let source : I → Finset (Fin n) := fun i =>
      ryo.StableCorridors.corridor Q.auxiliary Q.support r i.1
    let target : V → Finset (Fin n) := fun u => Q.support u.1
    have hbound := ryo.PlaneDrawingBridge.nonconflicting_choice_edges_le
      g hg hp (Q.supportConflict.induce (↑V : Set (Fin n)))
      P E src (fun e => e.out.1) (fun e => e.out.2)
      target source D Z (by
        intro u
        exact induced_conflict_degree_le Q V D hD u) (by
        intro e he
        exact e.out_eq.symm) (by
        intro e he
        have he' : e ∈ H.edgeSet := H.mem_edgeFinset.mp he
        rw [← e.out_eq] at he'
        exact (H.mem_edgeSet.mp he').ne) (by
        intro e he
        have hpair := edgeSource_pair Q r bin bit R V i₀ e he
        exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpair.1⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpair.2.1⟩, by
            exact hpair.2.2⟩) (by
        intro e he
        have hi := (indexed_fibers R choice).1 (src e) (src e).2
        exact (restricted_choice_card_le V (choice (src e).1)).trans
          (hpool (src e).1 hi.1)) (by
        intro u
        exact (active_target_support_connected_nonempty Q V hV u).1) (by
        intro u
        exact (active_target_support_connected_nonempty Q V hV u).2) (by
        intro i
        have hi := (indexed_fibers R choice).1 i i.2
        exact Q.auxiliary_corridor_connected r i.1 (hR hi.1)) (by
        intro u v huv hnot
        exact active_target_support_disjoint Q V hV u v huv hnot) (by
        intro i j hij
        exact indexed_source_corridors_disjoint Q r hr bin bit R hR
          hstable i.1 j.1 i.2 j.2 (by
            intro h
            exact hij (Subtype.ext h))) (by
        intro i u
        exact hST i.1 i.2 u.1 u.2) (by
        intro i u hu
        exact highestTargets_original_connector Q r bin bit i.1 u.1
          (Finset.mem_filter.mp hu).2)
    rw [← hEcount]
    have hcard : Fintype.card (↑(↑V : Set (Fin n))) = V.card :=
      Fintype.card_coe V
    simpa only [hcard] using hbound
  · have hzero : E = ∅ := Finset.not_nonempty_iff_eq_empty.mp hE
    rw [← hEcount, hzero]
    simp

end ryo.Planar.TargetChoice

namespace ryo.Planar.TargetChoice
open ryo.Planar.BagState
open ryo.Planar.ExceptionalActualCenters
open ryo.Planar.ChoiceFamily

/-- In the actual pre-round snapshot, zero-bit stable surviving sources and
one-bit active targets have a hereditary planar co-occurrence bound. -/
theorem preRound_nonconflicting_choice_edges_le {n : ℕ}
    (g : AtlasA.Graph n) (hg : AtlasA.simple g) (hp : AtlasA.plane g)
    (S : State (ryo.PlaneDrawingBridge.graph g))
    (τ : ℝ) (k B T : ℕ) (s : Fin T) (hT : 0 < T) (hk : k < T)
    (hcompare : ∀ a b, S.supportConflict.Adj a b →
      S.mass a ≤ S.mass b * 2 ^ k)
    (bit : ℕ → Bool) (J A D r : ℕ)
    (hr : 1 ≤ r) (hrJ : r ≤ 5 ^ J) (hA : 1 ≤ A)
    (hD : ∀ x, (S.preRound τ k B T s).supportConflict.degree x ≤ D)
    (hlocal : ∀ z t, (S.preRound τ k B T s).auxiliary.Adj z t →
      (S.preRound τ k B T s).mass z ≤
        A * (S.preRound τ k B T s).mass t)
    (hheavy : ∀ z y, upward (S.preRound τ k B T s) z y →
      B * (S.preRound τ k B T s).mass z ≤
        (S.preRound τ k B T s).mass y)
    (R V : Finset (Fin n))
    (hR : R ⊆ ((S.preRound τ k B T s).discard
      ((Finset.range (scaleCount (S.preRound τ k B T s))).biUnion
        (centers (S.preRound τ k B T s) (5 ^ J) A B))).active)
    (hV : V ⊆ (S.preRound τ k B T s).active)
    (hzero : ∀ x ∈ R,
      bit ((Nat.log2 (S.mass x) + s.val) / T) = false)
    (hone : ∀ y ∈ V,
      bit ((Nat.log2 (S.mass y) + s.val) / T) = true)
    (hstable : ∀ x ∈ R,
      ryo.StableTargets.targets (S.preRound τ k B T s).auxiliary
        (upward (S.preRound τ k B T s)) r x =
      ryo.StableTargets.targets (S.preRound τ k B T s).auxiliary
        (upward (S.preRound τ k B T s)) (5 * r) x) :
    let Q := S.preRound τ k B T s
    let bin : Fin n → ℕ := fun z => (Nat.log2 (S.mass z) + s.val) / T
    ∀ W : Finset (Fin n), W ⊆ V →
      ryo.Planar.ChoiceCount.edgeCount
        (cooccurrence Q r bin bit R ⊓ Q.supportConflictᶜ) W ≤
      (3 * 2 ^ (2 * (D + 1)) * (3 * (D + 1))) * W.card := by
  classical
  let Q := S.preRound τ k B T s
  let bin : Fin n → ℕ := fun z => (Nat.log2 (S.mass z) + s.val) / T
  dsimp only
  have hRactive : R ⊆ Q.active := by
    intro x hx
    exact (Finset.mem_sdiff.mp (hR hx)).1
  intro W hWV
  exact actual_nonconflicting_choice_edges_le g hg hp Q r hr bin bit R W
    hRactive (hWV.trans hV) hstable
    (by
      intro i hi y hy
      exact indexed_source_target_disjoint S τ k B T s hT hk hcompare
        bit r R W hRactive (hWV.trans hV) hzero
        (fun y hy => hone y (hWV hy)) i hi y hy)
    D (3 * (D + 1)) hD
    (by
      intro x hx
      exact highestTargets_card_le_after_exception Q J A B D r hrJ hA
        hD hlocal hheavy bin bit x (hR hx))

end ryo.Planar.TargetChoice

namespace ryo.Planar.TargetChoice

/-- If every endpoint of a graph edge lies in U, restricting any induced
edge count further to U does not change that count. -/
theorem edgeCount_inter_of_support {n : ℕ}
    (H : SimpleGraph (Fin n)) (A U : Finset (Fin n))
    (hU : H.support ⊆ (↑U : Set (Fin n))) :
    ryo.Planar.ChoiceCount.edgeCount H A =
      ryo.Planar.ChoiceCount.edgeCount H (A ∩ U) := by
  classical
  have hfilter : (H.edgeFinset.filter (fun e => e.toFinset ⊆ A)) =
      (H.edgeFinset.filter (fun e => e.toFinset ⊆ A ∩ U)) := by
    ext e
    constructor
    · intro he
      obtain ⟨heH, heA⟩ := Finset.mem_filter.mp he
      have hadj : H.Adj e.out.1 e.out.2 := by
        have he' : e ∈ H.edgeSet := H.mem_edgeFinset.mp heH
        rw [← e.out_eq] at he'
        exact H.mem_edgeSet.mp he'
      have hfirst : e.out.1 ∈ U := hU ((H.mem_support).mpr ⟨e.out.2, hadj⟩)
      have hsecond : e.out.2 ∈ U := hU ((H.mem_support).mpr ⟨e.out.1, hadj.symm⟩)
      refine Finset.mem_filter.mpr ⟨heH, ?_⟩
      intro x hx
      have hx' : x = e.out.1 ∨ x = e.out.2 := by
        rw [← e.out_eq, Sym2.toFinset_mk_eq] at hx
        simpa only [Finset.mem_insert, Finset.mem_singleton] using hx
      exact Finset.mem_inter.mpr ⟨heA hx, hx'.elim
        (fun h => h.symm ▸ hfirst) (fun h => h.symm ▸ hsecond)⟩
    · intro he
      obtain ⟨heH, heAU⟩ := Finset.mem_filter.mp he
      exact Finset.mem_filter.mpr ⟨heH,
        fun x hx => (Finset.mem_inter.mp (heAU hx)).1⟩
  have hA := H.card_filter_edgeFinset_toFinset_subset A
  have hAU := H.card_filter_edgeFinset_toFinset_subset (A ∩ U)
  unfold ryo.Planar.ChoiceCount.edgeCount
  rw [← hA, ← hAU, hfilter]

end ryo.Planar.TargetChoice

namespace ryo.Planar.TargetChoice
open ryo.Planar.BagState

/-- Every vertex incident to an actual co-occurrence edge is an active
one-bit target. -/
theorem cooccurrence_support_one_bit {n : ℕ}
    {G : SimpleGraph (Fin n)} (Q : State G)
    (r : ℕ) (bin : Fin n → ℕ) (bit : ℕ → Bool)
    (R : Finset (Fin n)) :
    (cooccurrence Q r bin bit R ⊓ Q.supportConflictᶜ).support ⊆
      (↑(Q.active.filter (fun x => bit (bin x) = true)) : Set (Fin n)) := by
  intro x hx
  obtain ⟨y, hxy⟩ :=
    ((cooccurrence Q r bin bit R ⊓ Q.supportConflictᶜ).mem_support).mp hx
  obtain ⟨hco, _⟩ := hxy
  obtain ⟨_, z, hz, hxT, _⟩ := hco
  have hs := highestTargets_reachable Q r bin bit z x hxT
  exact Finset.mem_filter.mpr ⟨hs.2.2, hs.2.1⟩

/-- It is enough to prove the hereditary edge estimate on one-bit targets,
because all other vertices are isolated in the actual co-occurrence graph. -/
theorem one_bit_hereditary_to_all {n : ℕ}
    {G : SimpleGraph (Fin n)} (Q : State G)
    (r : ℕ) (bin : Fin n → ℕ) (bit : ℕ → Bool)
    (R : Finset (Fin n)) (a : ℕ)
    (hbound : ∀ W : Finset (Fin n),
      W ⊆ Q.active.filter (fun x => bit (bin x) = true) →
      ryo.Planar.ChoiceCount.edgeCount
        (cooccurrence Q r bin bit R ⊓ Q.supportConflictᶜ) W ≤ a * W.card) :
    ∀ V : Finset (Fin n), V ⊆ Q.active →
      ryo.Planar.ChoiceCount.edgeCount
        (cooccurrence Q r bin bit R ⊓ Q.supportConflictᶜ) V ≤ a * V.card := by
  intro V hV
  let U := Q.active.filter (fun x => bit (bin x) = true)
  have hsame := edgeCount_inter_of_support
    (cooccurrence Q r bin bit R ⊓ Q.supportConflictᶜ) V U
    (cooccurrence_support_one_bit Q r bin bit R)
  rw [hsame]
  exact (hbound (V ∩ U) Finset.inter_subset_right).trans
    (Nat.mul_le_mul_left a (Finset.card_le_card Finset.inter_subset_left))

end ryo.Planar.TargetChoice

namespace ryo.Planar.TargetChoice
open ryo.Planar.BagState
open ryo.Planar.ExceptionalActualCenters

/-- The full hereditary co-occurrence edge bound for actual pre-round choices.
The bound covers every active target subset, including vertices of the
wrong bit, which are isolated in the co-occurrence graph. -/
theorem preRound_all_nonconflicting_choice_edges_le {n : ℕ}
    (g : AtlasA.Graph n) (hg : AtlasA.simple g) (hp : AtlasA.plane g)
    (S : State (ryo.PlaneDrawingBridge.graph g))
    (τ : ℝ) (k B T : ℕ) (s : Fin T) (hT : 0 < T) (hk : k < T)
    (hcompare : ∀ a b, S.supportConflict.Adj a b →
      S.mass a ≤ S.mass b * 2 ^ k)
    (bit : ℕ → Bool) (J A D r : ℕ)
    (hr : 1 ≤ r) (hrJ : r ≤ 5 ^ J) (hA : 1 ≤ A)
    (hD : ∀ x, (S.preRound τ k B T s).supportConflict.degree x ≤ D)
    (hlocal : ∀ z t, (S.preRound τ k B T s).auxiliary.Adj z t →
      (S.preRound τ k B T s).mass z ≤
        A * (S.preRound τ k B T s).mass t)
    (hheavy : ∀ z y, upward (S.preRound τ k B T s) z y →
      B * (S.preRound τ k B T s).mass z ≤
        (S.preRound τ k B T s).mass y)
    (R : Finset (Fin n))
    (hR : R ⊆ ((S.preRound τ k B T s).discard
      ((Finset.range (scaleCount (S.preRound τ k B T s))).biUnion
        (centers (S.preRound τ k B T s) (5 ^ J) A B))).active)
    (hzero : ∀ x ∈ R,
      bit ((Nat.log2 (S.mass x) + s.val) / T) = false)
    (hstable : ∀ x ∈ R,
      ryo.StableTargets.targets (S.preRound τ k B T s).auxiliary
        (upward (S.preRound τ k B T s)) r x =
      ryo.StableTargets.targets (S.preRound τ k B T s).auxiliary
        (upward (S.preRound τ k B T s)) (5 * r) x) :
    let Q := S.preRound τ k B T s
    let bin : Fin n → ℕ := fun z => (Nat.log2 (S.mass z) + s.val) / T
    ∀ V : Finset (Fin n), V ⊆ Q.active →
      ryo.Planar.ChoiceCount.edgeCount
        (cooccurrence Q r bin bit R ⊓ Q.supportConflictᶜ) V ≤
      (3 * 2 ^ (2 * (D + 1)) * (3 * (D + 1))) * V.card := by
  classical
  let Q := S.preRound τ k B T s
  let bin : Fin n → ℕ := fun z => (Nat.log2 (S.mass z) + s.val) / T
  dsimp only
  apply one_bit_hereditary_to_all Q r bin bit R
    (3 * 2 ^ (2 * (D + 1)) * (3 * (D + 1)))
  let V := Q.active.filter (fun x => bit (bin x) = true)
  have hV : V ⊆ Q.active := Finset.filter_subset _ _
  have hone : ∀ y ∈ V, bit (bin y) = true := by
    intro y hy
    exact (Finset.mem_filter.mp hy).2
  exact preRound_nonconflicting_choice_edges_le g hg hp S τ k B T s
    hT hk hcompare bit J A D r hr hrJ hA hD hlocal hheavy
    R V hR hV hzero hone hstable

end ryo.Planar.TargetChoice

namespace ryo.Planar.TargetChoice
open ryo.Planar.BagState
open ryo.Planar.ExceptionalActualCenters

/-- The concrete exceptional and unstable discards supply all the geometric
hypotheses for a hereditary planar bound on the corrected actual choices.
There is no externally assumed edge-count or corridor-separation premise. -/
theorem stable_preRound_survivor_edges_le {n : ℕ}
    (g : AtlasA.Graph n) (hg : AtlasA.simple g) (hp : AtlasA.plane g)
    (S : State (ryo.PlaneDrawingBridge.graph g))
    (τ : ℝ) (k B T : ℕ) (s : Fin T) (hT : 0 < T) (hk : k < T)
    (hcompare : ∀ a b, S.supportConflict.Adj a b →
      S.mass a ≤ S.mass b * 2 ^ k)
    (bit : ℕ → Bool) (J D i : ℕ) (hi : i < J)
    (hD : ∀ x, S.supportConflict.degree x ≤ D)
    (R : Finset (Fin n))
    (hR : R ⊆
      (let Q := S.preRound τ k B T s
       let P := Q.discard ((Finset.range (scaleCount Q)).biUnion
         (centers Q (5 ^ J) (2 ^ k) B))
       (P.discard (unstableCenters Q P i)).active))
    (hzero : ∀ x ∈ R,
      bit ((Nat.log2 (S.mass x) + s.val) / T) = false) :
    let Q := S.preRound τ k B T s
    let bin : Fin n → ℕ := fun z => (Nat.log2 (S.mass z) + s.val) / T
    ∀ V : Finset (Fin n), V ⊆ Q.active →
      ryo.Planar.ChoiceCount.edgeCount
        (cooccurrence Q (5 ^ i) bin bit R ⊓ Q.supportConflictᶜ) V ≤
      (3 * 2 ^ (2 * (D + 1)) * (3 * (D + 1))) * V.card := by
  classical
  let Q := S.preRound τ k B T s
  let P := Q.discard ((Finset.range (scaleCount Q)).biUnion
    (centers Q (5 ^ J) (2 ^ k) B))
  dsimp only
  have hRP : R ⊆ P.active := by
    intro x hx
    exact (Finset.mem_sdiff.mp (hR hx)).1
  have hstable : ∀ x ∈ R,
      ryo.StableTargets.targets Q.auxiliary (upward Q) (5 ^ i) x =
      ryo.StableTargets.targets Q.auxiliary (upward Q) (5 * 5 ^ i) x := by
    intro x hx
    have hxP : x ∈ P.active := hRP hx
    have hnot : x ∉ unstableCenters Q P i :=
      (Finset.mem_sdiff.mp (hR hx)).2
    have heqAt : ryo.StableScaleCount.targetsAt Q.auxiliary
        (upward Q) (5 ^ i) x =
      ryo.StableScaleCount.targetsAt Q.auxiliary
        (upward Q) (5 ^ (i + 1)) x := by
      by_contra hneq
      exact hnot (Finset.mem_filter.mpr ⟨hxP, hneq⟩)
    ext y
    have hy := congrArg (fun F : Finset (Fin n) => y ∈ F) heqAt
    simpa only [ryo.StableScaleCount.targetsAt, Finset.mem_filter,
      Finset.mem_univ, true_and, pow_succ, Nat.mul_comm] using
      (iff_of_eq hy)
  have hrJ : 5 ^ i ≤ 5 ^ J := pow_le_pow_right₀ (by omega) (Nat.le_of_lt hi)
  have hr : 1 ≤ 5 ^ i := by
    have hpos : 0 < 5 ^ i := pow_pos (by omega) i
    omega
  have hD' : ∀ x, Q.supportConflict.degree x ≤ D :=
    S.preRound_conflict_degree_le τ k B T s D hD
  have hlocal : ∀ z t, Q.auxiliary.Adj z t →
      Q.mass z ≤ (2 ^ k) * Q.mass t :=
    S.preRound_auxiliary_mass_comparison τ k B T s hcompare
  have hheavy : ∀ z y, upward Q z y → B * Q.mass z ≤ Q.mass y := by
    intro z y hzy
    have h := S.preRound_unmarked_heavy τ k B T s hzy.1 hzy.2.1
    have hle : Q.mass z ≤ Q.mass y := Nat.le_of_lt hzy.2.2
    have hz : Q.mass z = S.mass z := rfl
    have hy : Q.mass y = S.mass y := rfl
    rw [← hz, ← hy] at h
    rw [min_eq_left hle, max_eq_right hle] at h
    exact h
  exact preRound_all_nonconflicting_choice_edges_le g hg hp S τ k B T s
    hT hk hcompare bit J (2 ^ k) D (5 ^ i) hr hrJ Nat.one_le_two_pow
    hD' hlocal hheavy R hRP hzero hstable

end ryo.Planar.TargetChoice
end Unit120
section Unit121
-- ryo.SmallChoiceMass
open Finset
open scoped Classical BigOperators
namespace ryo.Planar.SmallChoiceMass

private theorem sum_range_indicator_eq (M m : ℕ) (h : m ≤ M) :
    (∑ t ∈ Finset.range M, if t < m then (1 : ℕ) else 0) = m := by
  have hf : (Finset.range M).filter (fun t => t < m) = Finset.range m := by
    ext t
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  simp only [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const,
    nsmul_eq_mul, mul_one]
  rw [hf]
  simp

private theorem sum_range_indicator_le (M m : ℕ) :
    (∑ t ∈ Finset.range M, if t < m then (1 : ℕ) else 0) ≤ m := by
  have hsub : (Finset.range M).filter (fun t => t < m) ⊆ Finset.range m := by
    intro t ht
    exact Finset.mem_range.mpr (Finset.mem_filter.mp ht).2
  simp only [Finset.sum_ite, Finset.sum_const_zero, add_zero,
    Finset.sum_const, nsmul_eq_mul, mul_one]
  simpa using Finset.card_le_card hsub

/-- A hereditary linear bound on the number of distinct choices converts
to a weighted bound for any threshold lying below every member mass.
This is the finite layer-cake step in the small-group charge. -/
theorem weighted_choice_bound {X Y : Type*} [DecidableEq X] [DecidableEq Y]
    (P : Finset X) (U : Finset Y) (choice : X → Finset Y)
    (threshold : X → ℕ) (mass : Y → ℕ) (F : ℕ)
    (hchoice : ∀ p ∈ P, choice p ⊆ U)
    (hthreshold : ∀ p ∈ P, ∀ y ∈ choice p, threshold p ≤ mass y)
    (hcount : ∀ V : Finset Y, V ⊆ U →
      (P.filter (fun p => choice p ⊆ V)).card ≤ F * V.card) :
    (∑ p ∈ P, threshold p) ≤ F * ∑ y ∈ U, mass y := by
  classical
  let M : ℕ := ∑ p ∈ P, threshold p
  let Pt (t : ℕ) : Finset X := P.filter (fun p => t < threshold p)
  let Ut (t : ℕ) : Finset Y := U.filter (fun y => t < mass y)
  have hper (t : ℕ) : (Pt t).card ≤ F * (Ut t).card := by
    have hsub : Pt t ⊆ P.filter (fun p => choice p ⊆ Ut t) := by
      intro p hp
      obtain ⟨hpP, hpt⟩ := Finset.mem_filter.mp hp
      apply Finset.mem_filter.mpr
      refine ⟨hpP, ?_⟩
      intro y hy
      exact Finset.mem_filter.mpr ⟨hchoice p hpP hy,
        lt_of_lt_of_le hpt (hthreshold p hpP y hy)⟩
    exact (Finset.card_le_card hsub).trans
      (hcount (Ut t) (Finset.filter_subset _ _))
  have hleft : (∑ p ∈ P, threshold p) =
      ∑ t ∈ Finset.range M, (Pt t).card := by
    calc
      _ = ∑ p ∈ P, ∑ t ∈ Finset.range M,
          if t < threshold p then (1 : ℕ) else 0 := by
          apply Finset.sum_congr rfl
          intro p hp
          exact (sum_range_indicator_eq M (threshold p)
            (Finset.single_le_sum (fun q hq => Nat.zero_le _) hp)).symm
      _ = ∑ t ∈ Finset.range M, ∑ p ∈ P,
          if t < threshold p then (1 : ℕ) else 0 := by
          rw [Finset.sum_comm]
      _ = ∑ t ∈ Finset.range M, (Pt t).card := by
          apply Finset.sum_congr rfl
          intro t ht
          simp [Pt]
  have hright : (∑ t ∈ Finset.range M, (Ut t).card) ≤
      ∑ y ∈ U, mass y := by
    calc
      _ = ∑ t ∈ Finset.range M, ∑ y ∈ U,
          if t < mass y then (1 : ℕ) else 0 := by
          apply Finset.sum_congr rfl
          intro t ht
          simp [Ut]
      _ = ∑ y ∈ U, ∑ t ∈ Finset.range M,
          if t < mass y then (1 : ℕ) else 0 := by
          rw [Finset.sum_comm]
      _ ≤ ∑ y ∈ U, mass y := by
          apply Finset.sum_le_sum
          intro y hy
          exact sum_range_indicator_le M (mass y)
  calc
    (∑ p ∈ P, threshold p) = ∑ t ∈ Finset.range M, (Pt t).card := hleft
    _ ≤ ∑ t ∈ Finset.range M, F * (Ut t).card := by
      apply Finset.sum_le_sum
      intro t ht
      exact hper t
    _ = F * ∑ t ∈ Finset.range M, (Ut t).card := by rw [Finset.mul_sum]
    _ ≤ F * ∑ y ∈ U, mass y := Nat.mul_le_mul_left F hright

/-- Choices with source mass at most `ρ/F` times a lower bound on every
target mass carry at most a `ρ` fraction of the target mass. -/
theorem small_group_total_mass_le {X Y : Type*} [DecidableEq X] [DecidableEq Y]
    (P : Finset X) (U : Finset Y) (choice : X → Finset Y)
    (threshold sourceMass : X → ℕ) (targetMass : Y → ℕ)
    (F : ℕ) (hF : 0 < F) (ρ : ℝ) (hρ : 0 ≤ ρ)
    (hchoice : ∀ p ∈ P, choice p ⊆ U)
    (hthreshold : ∀ p ∈ P, ∀ y ∈ choice p, threshold p ≤ targetMass y)
    (hcount : ∀ V : Finset Y, V ⊆ U →
      (P.filter (fun p => choice p ⊆ V)).card ≤ F * V.card)
    (hsmall : ∀ p ∈ P, (sourceMass p : ℝ) ≤
      (ρ / F) * (threshold p : ℝ)) :
    (∑ p ∈ P, (sourceMass p : ℝ)) ≤
      ρ * ∑ y ∈ U, (targetMass y : ℝ) := by
  have hweighted := weighted_choice_bound P U choice threshold targetMass F
    hchoice hthreshold hcount
  have hweightedR : (∑ p ∈ P, (threshold p : ℝ)) ≤
      (F : ℝ) * ∑ y ∈ U, (targetMass y : ℝ) := by
    exact_mod_cast hweighted
  have hsumsmall : (∑ p ∈ P, (sourceMass p : ℝ)) ≤
      (ρ / F) * ∑ p ∈ P, (threshold p : ℝ) := by
    calc
      _ ≤ ∑ p ∈ P, (ρ / F) * (threshold p : ℝ) := by
        apply Finset.sum_le_sum
        intro p hp
        exact hsmall p hp
      _ = _ := by rw [Finset.mul_sum]
  have hFreal : (0 : ℝ) < F := by exact_mod_cast hF
  have hratio : 0 ≤ ρ / F := div_nonneg hρ hFreal.le
  calc
    _ ≤ (ρ / F) * ∑ p ∈ P, (threshold p : ℝ) := hsumsmall
    _ ≤ (ρ / F) * ((F : ℝ) * ∑ y ∈ U, (targetMass y : ℝ)) :=
      mul_le_mul_of_nonneg_left hweightedR hratio
    _ = ρ * ∑ y ∈ U, (targetMass y : ℝ) := by field_simp

end ryo.Planar.SmallChoiceMass
end Unit121
section Unit122
-- ryo.SmallGroupChoiceBridge
open SimpleGraph Finset
open scoped Classical BigOperators
namespace ryo.Planar.SmallGroupChoiceBridge

/-- A hereditary co-occurrence edge bound and the no-large-independent-target
condition supply the choice count needed by the finite layer-cake charge. -/
theorem small_group_mass_of_choice_graph {Y : Type*} [Fintype Y] [DecidableEq Y]
    (H C : SimpleGraph Y) (U : Finset Y) (choices : Finset (Finset Y))
    (a k D : ℕ) (sourceMass threshold : Finset Y → ℕ)
    (targetMass : Y → ℕ) (ρ : ℝ) (hρ : 0 ≤ ρ)
    (hE : ∀ V : Finset Y, V ⊆ U →
      ryo.Planar.ChoiceCount.edgeCount H V ≤ a * V.card)
    (hD : ∀ y, C.degree y ≤ D)
    (hchoice : ∀ P ∈ choices, P.Nonempty ∧ P ⊆ U ∧
      (∀ I : Finset Y, I ⊆ P → C.IsIndepSet (I : Set Y) → I.card ≤ k) ∧
      (∀ x ∈ P, ∀ y ∈ P, x ≠ y → ¬ C.Adj x y → H.Adj x y))
    (hthreshold : ∀ P ∈ choices, ∀ y ∈ P, threshold P ≤ targetMass y)
    (hsmall : ∀ P ∈ choices, (sourceMass P : ℝ) ≤
      (ρ / (2 ^ (2 * a + k * (D + 1)) : ℕ)) * (threshold P : ℝ)) :
    (∑ P ∈ choices, (sourceMass P : ℝ)) ≤
      ρ * ∑ y ∈ U, (targetMass y : ℝ) := by
  classical
  let F := 2 ^ (2 * a + k * (D + 1))
  have hF : 0 < F := by positivity
  have hcount : ∀ V : Finset Y, V ⊆ U →
      (choices.filter (fun P => P ⊆ V)).card ≤ F * V.card := by
    intro V hVU
    have hEV : ∀ T : Finset Y, T ⊆ V →
        ryo.Planar.ChoiceCount.edgeCount H T ≤ a * T.card := by
      intro T hTV
      exact hE T (hTV.trans hVU)
    have hPV : ∀ P ∈ choices.filter (fun P => P ⊆ V),
        P.Nonempty ∧ P ⊆ V ∧
        (∀ I : Finset Y, I ⊆ P → C.IsIndepSet (I : Set Y) → I.card ≤ k) ∧
        (∀ x ∈ P, ∀ y ∈ P, x ≠ y → ¬ C.Adj x y → H.Adj x y) := by
      intro P hP
      obtain ⟨hmem, hsub⟩ := Finset.mem_filter.mp hP
      obtain ⟨hne, _, hsmallP, hpair⟩ := hchoice P hmem
      exact ⟨hne, hsub, hsmallP, hpair⟩
    have hbound := ryo.Planar.IndependentWitness.choice_family_bound
      H C V (choices.filter (fun P => P ⊆ V)) a k D hEV hD hPV
    simpa only [F, Nat.mul_comm] using hbound
  exact ryo.Planar.SmallChoiceMass.small_group_total_mass_le
    choices U (fun P => P) threshold sourceMass targetMass F hF ρ hρ
    (fun P hP => (hchoice P hP).2.1) hthreshold hcount hsmall

end ryo.Planar.SmallGroupChoiceBridge
end Unit122
section Unit123
-- ryo.TargetSmallGroupCharge
open Finset SimpleGraph
open scoped Classical BigOperators
namespace ryo.Planar.TargetChoice

open ryo.Planar.BagState
open ryo.Planar.ExceptionalActualCenters

/-- The actual highest-bin groups have a small total source mass once their
co-occurrence graph has the hereditary planar edge bound. The edge bound and
the small-group classification are the two unresolved geometric inputs. -/
theorem actual_small_group_source_mass_le
    {n : ℕ} {G : SimpleGraph (Fin n)} (Q : State G)
    (J A B D a r : ℕ) (hr : r ≤ 5 ^ J) (hA : 1 ≤ A)
    (hD : ∀ x, Q.supportConflict.degree x ≤ D)
    (hlocal : ∀ z t, Q.auxiliary.Adj z t → Q.mass z ≤ A * Q.mass t)
    (hheavy : ∀ z y, upward Q z y → B * Q.mass z ≤ Q.mass y)
    (bin : Fin n → ℕ) (bit : ℕ → Bool) (R : Finset (Fin n))
    (hR : R ⊆ (Q.discard ((Finset.range (scaleCount Q)).biUnion
      (centers Q (5 ^ J) A B))).active)
    (hnonempty : ∀ x ∈ R, (highestTargets Q r bin bit x).Nonempty)
    (hE : ∀ V : Finset (Fin n), V ⊆ Q.active →
      ryo.Planar.ChoiceCount.edgeCount
        (cooccurrence Q r bin bit R ⊓ Q.supportConflictᶜ) V ≤ a * V.card)
    (ρ : ℝ) (hρ : 0 ≤ ρ)
    (hsmall : ∀ P ∈ R.image (highestTargets Q r bin bit),
      ((∑ x ∈ R.filter (fun x => highestTargets Q r bin bit x = P),
        Q.mass x : ℕ) : ℝ) ≤
        (ρ / (2 ^ (2 * a + (3 * (D + 1)) * (D + 1)) : ℕ)) *
          (minTargetMass Q P : ℝ)) :
    (∑ x ∈ R, (Q.mass x : ℝ)) ≤
      ρ * ∑ y ∈ Q.active, (Q.mass y : ℝ) := by
  classical
  let choice := highestTargets Q r bin bit
  let sourceMass (P : Finset (Fin n)) : ℕ :=
    ∑ x ∈ R.filter (fun x => choice x = P), Q.mass x
  have hchoice : ∀ P ∈ R.image choice,
      P.Nonempty ∧ P ⊆ Q.active ∧
      (∀ I : Finset (Fin n), I ⊆ P →
        Q.supportConflict.IsIndepSet (I : Set (Fin n)) →
        I.card ≤ 3 * (D + 1)) ∧
      (∀ x ∈ P, ∀ y ∈ P, x ≠ y →
        ¬ Q.supportConflict.Adj x y →
        (cooccurrence Q r bin bit R ⊓ Q.supportConflictᶜ).Adj x y) := by
    intro P hP
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hP
    have hcard := highestTargets_card_le_after_exception Q J A B D r
      hr hA hD hlocal hheavy bin bit x (hR hx)
    refine ⟨hnonempty x hx, ?_, ?_, ?_⟩
    · intro y hy
      exact (highestTargets_reachable Q r bin bit x y hy).2.2
    · intro I hIP _
      exact (Finset.card_le_card hIP).trans hcard
    · intro y hy z hz hyz hnot
      exact ⟨cooccurrence_of_choice Q r bin bit R x hx y z hy hz hyz,
        (Q.supportConflict.compl_adj y z).2 ⟨hyz, hnot⟩⟩
  have hbound := ryo.Planar.SmallGroupChoiceBridge.small_group_mass_of_choice_graph
    (cooccurrence Q r bin bit R ⊓ Q.supportConflictᶜ)
    Q.supportConflict Q.active (R.image choice)
    a (3 * (D + 1)) D sourceMass (minTargetMass Q) Q.mass ρ hρ hE hD
    hchoice (by intro P hP y hy; exact minTargetMass_le Q P y hy) hsmall
  have hmass :
      (∑ P ∈ R.image choice, (sourceMass P : ℝ)) =
        ∑ x ∈ R, (Q.mass x : ℝ) := by
    exact_mod_cast ryo.Planar.ChoiceFamily.sum_mass_by_choice_fiber
      R choice Q.mass
  rw [← hmass]
  exact hbound

end ryo.Planar.TargetChoice
end Unit123
section Unit124
-- ryo.TargetSmallGroupActualCharge
open Finset SimpleGraph
open scoped Classical BigOperators
namespace ryo.Planar.TargetChoice
open ryo.Planar.BagState
open ryo.Planar.ExceptionalActualCenters

/-- The actual stable pre-round sources have the small-group mass charge
without an externally assumed hereditary co-occurrence edge bound. The
classification as small is still a separate sixth-stage task. -/
theorem stable_preRound_small_group_source_mass_le {n : ℕ}
    (g : AtlasA.Graph n) (hg : AtlasA.simple g) (hp : AtlasA.plane g)
    (S : State (ryo.PlaneDrawingBridge.graph g))
    (τ : ℝ) (k B T : ℕ) (s : Fin T) (hT : 0 < T) (hk : k < T)
    (hcompare : ∀ a b, S.supportConflict.Adj a b →
      S.mass a ≤ S.mass b * 2 ^ k)
    (bit : ℕ → Bool) (J D i : ℕ) (hi : i < J)
    (hD : ∀ x, S.supportConflict.degree x ≤ D)
    (R : Finset (Fin n))
    (hR : R ⊆
      (let Q := S.preRound τ k B T s
       let P := Q.discard ((Finset.range (scaleCount Q)).biUnion
         (centers Q (5 ^ J) (2 ^ k) B))
       (P.discard (unstableCenters Q P i)).active))
    (hzero : ∀ x ∈ R,
      bit ((Nat.log2 (S.mass x) + s.val) / T) = false)
    (hnonempty : ∀ x ∈ R,
      (highestTargets (S.preRound τ k B T s) (5 ^ i)
        (fun z => (Nat.log2 (S.mass z) + s.val) / T) bit x).Nonempty)
    (ρ : ℝ) (hρ : 0 ≤ ρ)
    (hsmall : ∀ P ∈ R.image
      (highestTargets (S.preRound τ k B T s) (5 ^ i)
        (fun z => (Nat.log2 (S.mass z) + s.val) / T) bit),
      ((∑ x ∈ R.filter (fun x =>
        highestTargets (S.preRound τ k B T s) (5 ^ i)
          (fun z => (Nat.log2 (S.mass z) + s.val) / T) bit x = P),
        (S.preRound τ k B T s).mass x : ℕ) : ℝ) ≤
        (ρ / (2 ^ (2 * (3 * 2 ^ (2 * (D + 1)) * (3 * (D + 1))) +
          (3 * (D + 1)) * (D + 1)) : ℕ)) *
          (minTargetMass (S.preRound τ k B T s) P : ℝ)) :
    let Q := S.preRound τ k B T s
    (∑ x ∈ R, (Q.mass x : ℝ)) ≤
      ρ * ∑ y ∈ Q.active, (Q.mass y : ℝ) := by
  classical
  let Q := S.preRound τ k B T s
  let P := Q.discard ((Finset.range (scaleCount Q)).biUnion
    (centers Q (5 ^ J) (2 ^ k) B))
  let bin : Fin n → ℕ := fun z => (Nat.log2 (S.mass z) + s.val) / T
  let a := 3 * 2 ^ (2 * (D + 1)) * (3 * (D + 1))
  dsimp only
  have hR' : R ⊆ P.active := by
    intro x hx
    exact (Finset.mem_sdiff.mp (hR hx)).1
  have hD' : ∀ x, Q.supportConflict.degree x ≤ D :=
    S.preRound_conflict_degree_le τ k B T s D hD
  have hlocal : ∀ z t, Q.auxiliary.Adj z t →
      Q.mass z ≤ (2 ^ k) * Q.mass t :=
    S.preRound_auxiliary_mass_comparison τ k B T s hcompare
  have hheavy : ∀ z y, upward Q z y → B * Q.mass z ≤ Q.mass y := by
    intro z y hzy
    have h := S.preRound_unmarked_heavy τ k B T s hzy.1 hzy.2.1
    have hle : Q.mass z ≤ Q.mass y := Nat.le_of_lt hzy.2.2
    have hz : Q.mass z = S.mass z := rfl
    have hy : Q.mass y = S.mass y := rfl
    rw [← hz, ← hy] at h
    rw [min_eq_left hle, max_eq_right hle] at h
    exact h
  have hrJ : 5 ^ i ≤ 5 ^ J := pow_le_pow_right₀ (by omega) (Nat.le_of_lt hi)
  have hE : ∀ V : Finset (Fin n), V ⊆ Q.active →
      ryo.Planar.ChoiceCount.edgeCount
        (cooccurrence Q (5 ^ i) bin bit R ⊓ Q.supportConflictᶜ) V ≤
        a * V.card :=
    stable_preRound_survivor_edges_le g hg hp S τ k B T s
      hT hk hcompare bit J D i hi hD R hR hzero
  exact actual_small_group_source_mass_le Q J (2 ^ k) B D a (5 ^ i)
    hrJ Nat.one_le_two_pow hD' hlocal hheavy bin bit R hR'
    hnonempty hE ρ hρ hsmall

end ryo.Planar.TargetChoice
end Unit124
section Unit125
-- ryo.TargetSmallGroupSelection
open Finset SimpleGraph
open scoped Classical BigOperators
namespace ryo.Planar.TargetChoice
open ryo.Planar.BagState

theorem smallSources_threshold {n : ℕ} {G : SimpleGraph (Fin n)}
    (Q : State G) (R : Finset (Fin n))
    (choice : Fin n → Finset (Fin n)) (ρ : ℝ) (F : ℕ)
    (P : Finset (Fin n)) (hP : P ∈ (smallSources Q R choice ρ F).image choice) :
    ((∑ x ∈ (smallSources Q R choice ρ F).filter
        (fun x => choice x = P), Q.mass x : ℕ) : ℝ) ≤
      (ρ / (F : ℝ)) * (minTargetMass Q P : ℝ) := by
  classical
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hP
  have hsmall :
      ((∑ z ∈ R.filter (fun z => choice z = choice x), Q.mass z : ℕ) : ℝ) ≤
        (ρ / (F : ℝ)) * (minTargetMass Q (choice x) : ℝ) :=
    (Finset.mem_filter.mp hx).2
  have hsub : (smallSources Q R choice ρ F).filter
      (fun z => choice z = choice x) ⊆
        R.filter (fun z => choice z = choice x) := by
    intro z hz
    obtain ⟨hzS, hzChoice⟩ := Finset.mem_filter.mp hz
    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hzS).1, hzChoice⟩
  have hle :
      (∑ z ∈ (smallSources Q R choice ρ F).filter
        (fun z => choice z = choice x), Q.mass z) ≤
      ∑ z ∈ R.filter (fun z => choice z = choice x), Q.mass z :=
    Finset.sum_le_sum_of_subset hsub
  exact (by exact_mod_cast hle :
    ((∑ z ∈ (smallSources Q R choice ρ F).filter
      (fun z => choice z = choice x), Q.mass z : ℕ) : ℝ) ≤
      ((∑ z ∈ R.filter (fun z => choice z = choice x), Q.mass z : ℕ) : ℝ)).trans hsmall

end ryo.Planar.TargetChoice

namespace ryo.Planar.TargetChoice
open ryo.Planar.BagState
open ryo.Planar.ExceptionalActualCenters

/-- The sixth discard has an actual edge-and-isolate cost bound. Sources are
classified by the total mass of their entire equal-choice fiber. -/
theorem stable_preRound_small_group_discard_cost_le {n : ℕ}
    (g : AtlasA.Graph n) (hg : AtlasA.simple g) (hp : AtlasA.plane g)
    (S : State (ryo.PlaneDrawingBridge.graph g))
    (τ : ℝ) (k B T : ℕ) (s : Fin T) (hT : 0 < T) (hk : k < T)
    (hcompare : ∀ a b, S.supportConflict.Adj a b →
      S.mass a ≤ S.mass b * 2 ^ k)
    (bit : ℕ → Bool) (J D i : ℕ) (hi : i < J)
    (hD : ∀ x, S.supportConflict.degree x ≤ D)
    (R₀ : Finset (Fin n))
    (hR₀ : R₀ ⊆
      (let Q := S.preRound τ k B T s
       let P := Q.discard ((Finset.range (scaleCount Q)).biUnion
         (centers Q (5 ^ J) (2 ^ k) B))
       (P.discard (unstableCenters Q P i)).active))
    (hzero : ∀ x ∈ R₀,
      bit ((Nat.log2 (S.mass x) + s.val) / T) = false)
    (hnonempty : ∀ x ∈ R₀,
      (highestTargets (S.preRound τ k B T s) (5 ^ i)
        (fun z => (Nat.log2 (S.mass z) + s.val) / T) bit x).Nonempty)
    (ρ : ℝ) (hρ : 0 ≤ ρ) :
    let Q := S.preRound τ k B T s
    let P := Q.discard ((Finset.range (scaleCount Q)).biUnion
      (centers Q (5 ^ J) (2 ^ k) B))
    let Z := P.discard (unstableCenters Q P i)
    let bin : Fin n → ℕ := fun z => (Nat.log2 (S.mass z) + s.val) / T
    let choice := highestTargets Q (5 ^ i) bin bit
    let a := 3 * 2 ^ (2 * (D + 1)) * (3 * (D + 1))
    let F := 2 ^ (2 * a + (3 * (D + 1)) * (D + 1))
    let R := smallSources Q R₀ choice ρ F
    (((Z.H.edgeFinset \ (Z.discard R).H.edgeFinset).card +
      ((Z.active ∩ R).biUnion Z.bag).card : ℕ) : ℝ) ≤
      ρ * ∑ y ∈ Q.active, (Q.mass y : ℝ) := by
  classical
  let Q := S.preRound τ k B T s
  let P := Q.discard ((Finset.range (scaleCount Q)).biUnion
    (centers Q (5 ^ J) (2 ^ k) B))
  let Z := P.discard (unstableCenters Q P i)
  let bin : Fin n → ℕ := fun z => (Nat.log2 (S.mass z) + s.val) / T
  let choice := highestTargets Q (5 ^ i) bin bit
  let a := 3 * 2 ^ (2 * (D + 1)) * (3 * (D + 1))
  let F := 2 ^ (2 * a + (3 * (D + 1)) * (D + 1))
  let R := smallSources Q R₀ choice ρ F
  dsimp only
  have hRR₀ : R ⊆ R₀ := Finset.filter_subset _ _
  have hR : R ⊆ Z.active := hRR₀.trans hR₀
  have hsmall : ∀ U ∈ R.image choice,
      ((∑ x ∈ R.filter (fun x => choice x = U), Q.mass x : ℕ) : ℝ) ≤
        (ρ / (F : ℝ)) * (minTargetMass Q U : ℝ) := by
    intro U hU
    exact smallSources_threshold Q R₀ choice ρ F U hU
  have hcharge : (∑ x ∈ R, (Q.mass x : ℝ)) ≤
      ρ * ∑ y ∈ Q.active, (Q.mass y : ℝ) :=
    stable_preRound_small_group_source_mass_le g hg hp S τ k B T s
      hT hk hcompare bit J D i hi hD R hR
      (fun x hx => hzero x (hRR₀ hx))
      (fun x hx => hnonempty x (hRR₀ hx)) ρ hρ hsmall
  have hcost := Z.discard_cost_le_mass R
  rw [Finset.inter_eq_right.mpr hR] at hcost
  have hmass : ∑ x ∈ R, (Z.mass x : ℝ) =
      ∑ x ∈ R, (Q.mass x : ℝ) := by
    apply Finset.sum_congr rfl
    intro x hx
    simp only [Z, P, State.discard_mass]
  have hcostR : (((Z.H.edgeFinset \ (Z.discard R).H.edgeFinset).card +
      ((Z.active ∩ R).biUnion Z.bag).card : ℕ) : ℝ) ≤
      ∑ x ∈ R, (Z.mass x : ℝ) := by
    rw [Finset.inter_eq_right.mpr hR]
    exact_mod_cast hcost
  rw [hmass] at hcostR
  exact hcostR.trans hcharge

end ryo.Planar.TargetChoice

namespace ryo.Planar.TargetChoice
open ryo.Planar.BagState
open ryo.Planar.ExceptionalActualCenters

/-- The small-group sixth discard is paid in the actual pre-round process
for the complete eligible zero-bit source set. -/
theorem preRound_sixth_discard_cost_le {n : ℕ}
    (g : AtlasA.Graph n) (hg : AtlasA.simple g) (hp : AtlasA.plane g)
    (S : State (ryo.PlaneDrawingBridge.graph g))
    (τ : ℝ) (k B T : ℕ) (s : Fin T) (hT : 0 < T) (hk : k < T)
    (hcompare : ∀ a b, S.supportConflict.Adj a b →
      S.mass a ≤ S.mass b * 2 ^ k)
    (bit : ℕ → Bool) (J D i : ℕ) (hi : i < J)
    (hD : ∀ x, S.supportConflict.degree x ≤ D)
    (ρ : ℝ) (hρ : 0 ≤ ρ) :
    let Q := S.preRound τ k B T s
    let P := Q.discard ((Finset.range (scaleCount Q)).biUnion
      (centers Q (5 ^ J) (2 ^ k) B))
    let Z := P.discard (unstableCenters Q P i)
    let bin : Fin n → ℕ := fun z => (Nat.log2 (S.mass z) + s.val) / T
    let R₀ := eligibleZeroSources Q Z (5 ^ i) bin bit
    let choice := highestTargets Q (5 ^ i) bin bit
    let a := 3 * 2 ^ (2 * (D + 1)) * (3 * (D + 1))
    let F := 2 ^ (2 * a + (3 * (D + 1)) * (D + 1))
    let R := smallSources Q R₀ choice ρ F
    (((Z.H.edgeFinset \ (Z.discard R).H.edgeFinset).card +
      ((Z.active ∩ R).biUnion Z.bag).card : ℕ) : ℝ) ≤
      ρ * ∑ y ∈ Q.active, (Q.mass y : ℝ) := by
  classical
  let Q := S.preRound τ k B T s
  let P := Q.discard ((Finset.range (scaleCount Q)).biUnion
    (centers Q (5 ^ J) (2 ^ k) B))
  let Z := P.discard (unstableCenters Q P i)
  let bin : Fin n → ℕ := fun z => (Nat.log2 (S.mass z) + s.val) / T
  let R₀ := eligibleZeroSources Q Z (5 ^ i) bin bit
  dsimp only
  have hR₀ : R₀ ⊆ Z.active := Finset.filter_subset _ _
  have hzero : ∀ x ∈ R₀, bit (bin x) = false := by
    intro x hx
    exact (Finset.mem_filter.mp hx).2.1
  have hnonempty : ∀ x ∈ R₀,
      (highestTargets Q (5 ^ i) bin bit x).Nonempty := by
    intro x hx
    exact (highestTargets_spec Q (5 ^ i) bin bit x).2
      (Finset.mem_filter.mp hx).2.2
  exact stable_preRound_small_group_discard_cost_le g hg hp S τ k B T s
    hT hk hcompare bit J D i hi hD R₀ hR₀ hzero hnonempty ρ hρ

end ryo.Planar.TargetChoice
end Unit125
section Unit141
-- ryo.PreRoundAllHeavy
open SimpleGraph
namespace ryo.Planar.BagState
variable {n : ℕ} {G : SimpleGraph (Fin n)}

/-- Every surviving quotient link, including an unmarked upward one, retains
the light-cut weight threshold through gap deletion and boundary discard. -/
theorem State.preRound_quotient_heavy (S : State G)
    (τ : ℝ) (k B T : ℕ) (s : Fin T) {x y : Fin n}
    (hxy : (quotient (S.preRound τ k B T s).H
      (S.preRound τ k B T s).active
      (S.preRound τ k B T s).bag).Adj x y) :
    τ * min ((S.preRound τ k B T s).mass x : ℝ)
      ((S.preRound τ k B T s).mass y : ℝ) ≤
      (ryo.BagMass.linkWeight
        (S.preRound τ k B T s).H
        (S.preRound τ k B T s).activeBag x y : ℝ) := by
  let X := S.cutLinks (S.lightPairs τ)
  let Y := X.cutGap k B
  let Z := Y.markComparable k
  let R := ryo.Planar.BinBoundary.logBoundaryBags Z T k s
  change (quotient (Z.discard R).H (Z.discard R).active
    (Z.discard R).bag).Adj x y at hxy
  obtain ⟨hne, hx, hy, u, hu, v, hv, huv⟩ := hxy
  have hYQ : (quotient Y.H Y.active Y.bag).Adj x y :=
    ⟨hne, (Finset.mem_sdiff.mp hx).1,
      (Finset.mem_sdiff.mp hy).1, u, hu, v, hv, huv.1⟩
  have hYcut := X.cutLinks_quotient (gapPairs X (2 ^ k) B)
  change (quotient (X.cutLinks (gapPairs X (2 ^ k) B)).H
    (X.cutLinks (gapPairs X (2 ^ k) B)).active
    (X.cutLinks (gapPairs X (2 ^ k) B)).bag).Adj x y at hYQ
  rw [hYcut] at hYQ
  have hXQ := (SimpleGraph.deleteEdges_adj.mp hYQ).1
  have hnotgap := (SimpleGraph.deleteEdges_adj.mp hYQ).2
  have hxX : x ∈ X.active := hXQ.2.1
  have hyX : y ∈ X.active := hXQ.2.2.1
  have hheavy := S.light_cut_survivor_heavy τ hXQ
  have hgapweight := X.cutLinks_linkWeight_eq_of_not_mem
    (gapPairs X (2 ^ k) B) hxX hyX hnotgap
  change ryo.BagMass.linkWeight Y.H Y.activeBag x y =
    ryo.BagMass.linkWeight X.H X.activeBag x y at hgapweight
  have hdiscardweight := Z.discard_linkWeight_eq_of_active R hx hy
  calc
    τ * min ((S.preRound τ k B T s).mass x : ℝ)
        ((S.preRound τ k B T s).mass y : ℝ) =
      τ * min (X.mass x : ℝ) (X.mass y : ℝ) := rfl
    _ ≤ (ryo.BagMass.linkWeight X.H X.activeBag x y : ℝ) := hheavy
    _ = (ryo.BagMass.linkWeight Y.H Y.activeBag x y : ℝ) := by
      exact_mod_cast hgapweight.symm
    _ = (ryo.BagMass.linkWeight
        (S.preRound τ k B T s).H
        (S.preRound τ k B T s).activeBag x y : ℝ) := by
      exact_mod_cast hdiscardweight.symm

/-- The upward target relation chooses the lighter endpoint of an
unmarked surviving link, so the full heavy-link charge uses source mass. -/
theorem State.preRound_upward_heavy (S : State G)
    (τ : ℝ) (k B T : ℕ) (s : Fin T) {z y : Fin n}
    (hzy : ryo.Planar.ExceptionalActualCenters.upward
      (S.preRound τ k B T s) z y) :
    τ * ((S.preRound τ k B T s).mass z : ℝ) ≤
      (ryo.BagMass.linkWeight
        (S.preRound τ k B T s).H
        (S.preRound τ k B T s).activeBag z y : ℝ) := by
  have hmin : min ((S.preRound τ k B T s).mass z : ℝ)
      ((S.preRound τ k B T s).mass y : ℝ) =
      ((S.preRound τ k B T s).mass z : ℝ) := by
    apply min_eq_left
    exact_mod_cast hzy.2.2.le
  simpa only [hmin] using S.preRound_quotient_heavy τ k B T s hzy.1

end ryo.Planar.BagState
end Unit141
section Unit142
-- ryo.TargetBinMass
namespace ryo.Planar.TargetChoice

/-- All targets selected by the highest-bin rule lie in its one chosen bin. -/
theorem highestTargets_same_bin
    {n : ℕ} {G : SimpleGraph (Fin n)}
    (Q : ryo.Planar.BagState.State G) (r : ℕ)
    (bin : Fin n → ℕ) (bit : ℕ → Bool)
    (x t u : Fin n)
    (ht : t ∈ highestTargets Q r bin bit x)
    (hu : u ∈ highestTargets Q r bin bit x) :
    bin t = bin u := by
  classical
  let A := candidates Q r bin bit x
  by_cases hA : A.Nonempty
  · have ht' : bin t = (A.image bin).max' (hA.image bin) := by
      exact (Finset.mem_filter.mp
        (show t ∈ A.filter (fun q => bin q = (A.image bin).max' (hA.image bin)) from
          by simpa [highestTargets, A, hA] using ht)).2
    have hu' : bin u = (A.image bin).max' (hA.image bin) := by
      exact (Finset.mem_filter.mp
        (show u ∈ A.filter (fun q => bin q = (A.image bin).max' (hA.image bin)) from
          by simpa [highestTargets, A, hA] using hu)).2
    exact ht'.trans hu'.symm
  · simp [highestTargets, A, hA] at ht

/-- Two shifted logarithmic levels in one bin differ by less than the bin width. -/
theorem shifted_same_bin_log_lt (a b s T : ℕ) (hT : 0 < T)
    (hbin : (a + s) / T = (b + s) / T) : a < b + T := by
  have ha := Nat.mod_add_div (a + s) T
  have hb := Nat.mod_add_div (b + s) T
  have hr := Nat.mod_lt (a + s) hT
  rw [← hbin] at hb
  omega

/-- The actual shifted log bins control the mass ratio of two positive bags. -/
theorem mass_le_pow_bin_width (a b s T : ℕ) (hb : 0 < b)
    (hT : 0 < T)
    (hbin : (Nat.log2 a + s) / T = (Nat.log2 b + s) / T) :
    a ≤ 2 ^ T * b := by
  have hlog := shifted_same_bin_log_lt (Nat.log2 a) (Nat.log2 b) s T hT hbin
  have haupper : a < 2 ^ (Nat.log2 a + 1) := Nat.lt_log2_self
  have hblower : 2 ^ Nat.log2 b ≤ b := Nat.log2_self_le (by omega)
  have hpow : 2 ^ (Nat.log2 a + 1) ≤ 2 ^ (Nat.log2 b + T) := by
    apply pow_le_pow_right₀ (by norm_num : 1 ≤ (2 : ℕ))
    omega
  calc
    a ≤ 2 ^ (Nat.log2 a + 1) := haupper.le
    _ ≤ 2 ^ (Nat.log2 b + T) := hpow
    _ = 2 ^ T * 2 ^ Nat.log2 b := by rw [pow_add, mul_comm]
    _ ≤ 2 ^ T * b := Nat.mul_le_mul_left _ hblower

/-- Every target in a selected single-bin choice has mass at most one bin
width times the minimum selected target mass. -/
theorem selected_mass_le_pow_bin_width_min
    {n : ℕ} {G : SimpleGraph (Fin n)}
    (Q : ryo.Planar.BagState.State G)
    (P : Finset (Fin n)) (hP : P.Nonempty) (hactive : P ⊆ Q.active)
    (bin : Fin n → ℕ) (s T : ℕ) (hT : 0 < T)
    (hbin : ∀ x ∈ P, bin x = (Nat.log2 (Q.mass x) + s) / T)
    (hone : ∀ x ∈ P, ∀ y ∈ P, bin x = bin y)
    (y : Fin n) (hy : y ∈ P) :
    Q.mass y ≤ 2 ^ T * minTargetMass Q P := by
  classical
  have hI : (P.image Q.mass).Nonempty := hP.image Q.mass
  have hminMem : (P.image Q.mass).min' hI ∈ P.image Q.mass :=
    Finset.min'_mem _ _
  obtain ⟨z, hz, hzm⟩ := Finset.mem_image.mp hminMem
  have hmin : Q.mass z = minTargetMass Q P := by
    simpa [minTargetMass, hP] using hzm
  have hzpos : 0 < Q.mass z := by
    unfold ryo.Planar.BagState.State.mass
    exact Finset.sum_pos (fun u hu => by omega) (Q.nonempty z (hactive hz))
  have hsame : (Nat.log2 (Q.mass y) + s) / T =
      (Nat.log2 (Q.mass z) + s) / T := by
    calc
      _ = bin y := (hbin y hy).symm
      _ = bin z := hone y hy z hz
      _ = _ := hbin z hz
  rw [← hmin]
  exact mass_le_pow_bin_width (Q.mass y) (Q.mass z) s T hzpos hT hsame

/-- A retained choice fiber above the small-group threshold can charge
each selected target to its total source mass, provided the chosen occupancy
factor pays for the logarithmic bin width. -/
theorem large_choice_target_mass_le
    {n : ℕ} {G : SimpleGraph (Fin n)}
    (Q : ryo.Planar.BagState.State G)
    (P : Finset (Fin n)) (hP : P.Nonempty) (hactive : P ⊆ Q.active)
    (bin : Fin n → ℕ) (s T : ℕ) (hT : 0 < T)
    (hbin : ∀ x ∈ P, bin x = (Nat.log2 (Q.mass x) + s) / T)
    (hone : ∀ x ∈ P, ∀ y ∈ P, bin x = bin y)
    (src : Finset (Fin n)) (ρ : ℝ) (hρ : 0 < ρ)
    (F t : ℕ) (hF : 0 < F)
    (hlarge : ¬ ((∑ x ∈ src, Q.mass x : ℕ) : ℝ) ≤
      (ρ / (F : ℝ)) * (minTargetMass Q P : ℝ))
    (ht : ((2 ^ T * F : ℕ) : ℝ) ≤ ρ * (t : ℝ))
    (y : Fin n) (hy : y ∈ P) :
    Q.mass y ≤ t * ∑ x ∈ src, Q.mass x := by
  have hbinmass := selected_mass_le_pow_bin_width_min Q P hP hactive
    bin s T hT hbin hone y hy
  let M : ℕ := ∑ x ∈ src, Q.mass x
  have hM : 0 ≤ (M : ℝ) := by positivity
  have hFreal : (0 : ℝ) < F := by exact_mod_cast hF
  have hlarge' : (ρ / (F : ℝ)) * (minTargetMass Q P : ℝ) < M :=
    lt_of_not_ge hlarge
  have hstep : ρ * (minTargetMass Q P : ℝ) ≤ (F : ℝ) * M := by
    have hmul := mul_le_mul_of_nonneg_left hlarge'.le hFreal.le
    calc
      ρ * (minTargetMass Q P : ℝ) =
          (F : ℝ) * ((ρ / (F : ℝ)) * (minTargetMass Q P : ℝ)) := by field_simp
      _ ≤ (F : ℝ) * M := hmul
  have hfactor : ((2 ^ T : ℕ) : ℝ) * (F : ℝ) ≤ ρ * (t : ℝ) := by
    simpa only [Nat.cast_mul] using ht
  have hreal : (Q.mass y : ℝ) ≤ (t : ℝ) * M := by
    have hbinreal : (Q.mass y : ℝ) ≤
        ((2 ^ T : ℕ) : ℝ) * (minTargetMass Q P : ℝ) := by
      exact_mod_cast hbinmass
    have ha := mul_le_mul_of_nonneg_left hstep
      (by positivity : (0 : ℝ) ≤ (2 ^ T : ℕ))
    have hb := mul_le_mul_of_nonneg_right hfactor hM
    nlinarith
  exact_mod_cast hreal

end ryo.Planar.TargetChoice
end Unit142
section Unit143
-- ryo.TargetGroupCapacity
open scoped Classical BigOperators
namespace ryo.Planar.BagState
open ryo.TargetOverlapCount
variable {n m : ℕ} {G : SimpleGraph (Fin n)}

/-- A target-capacity charge in one pre-discard state bounds how many
disjoint retained source groups may use that target. All route, threshold,
degree, and lower-group-mass inputs remain explicit round obligations. -/
theorem State.groupsAt_card_le_of_snapshot_capacity
    (S : State G) (I : Finset (Fin m))
    (P : Fin m → Finset (Fin n)) (src : Fin m → Finset (Fin n))
    (b : Fin n) (hb : b ∈ S.active)
    (t : ℕ) (hlower : ∀ i ∈ groupsAt I P b,
      S.mass b ≤ t * ∑ x ∈ src i, S.mass x)
    (hdisj : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (src i) (src j))
    (witness : Fin n → (↑S.active : Set (Fin n)))
    (M : SimpleGraph (Fin n)) (r A K D : ℕ) (τ : ℝ)
    (hA : 1 ≤ A) (hcover : 1 ≤ (K : ℝ) * τ)
    (hdegree : ∀ z, M.degree z ≤ D)
    (hcomparison : ∀ u v, M.Adj u v → S.mass u ≤ A * S.mass v)
    (hroute : ∀ x ∈ (groupsAt I P b).biUnion src,
      ryo.StableTargets.within M r x (witness x).1)
    (hheavy : ∀ x ∈ (groupsAt I P b).biUnion src,
      τ * (S.mass (witness x).1 : ℝ) ≤
        (ryo.BagMass.linkWeight S.H
          (fun w : (↑S.active : Set (Fin n)) => S.bag w.1)
          (witness x) ⟨b, hb⟩ : ℝ)) :
    (groupsAt I P b).card ≤
      t * (A ^ r * K * ryo.TargetCapacity.ballCapacity D r) := by
  have hpos : 0 < S.mass b := by
    unfold State.mass
    exact Finset.sum_pos (fun u hu => by omega) (S.nonempty b hb)
  apply groupsAt_card_le_of_source_capacity I P src S.mass S.mass t
    (A ^ r * K * ryo.TargetCapacity.ballCapacity D r)
    hdisj b hpos hlower ?_
  exact S.target_capacity_of_degree_comparison_and_real_heavy b hb
    ((groupsAt I P b).biUnion src) witness M r A K D τ hA hcover
    hdegree hcomparison hroute hheavy
end ryo.Planar.BagState
end Unit143
section Unit144
-- ryo.TargetBinCapacity
open Finset SimpleGraph
open scoped Classical BigOperators
namespace ryo.Planar.BagState
open ryo.TargetOverlapCount
open ryo.Planar.TargetChoice

/-- Large equal-choice groups have bounded occupancy at every target once
the actual auxiliary target-capacity inputs are supplied. -/
theorem State.groupsAt_card_le_of_large_bin_choices
    {n m : ℕ} {G : SimpleGraph (Fin n)}
    (S : State G) (I : Finset (Fin m))
    (P : Fin m → Finset (Fin n)) (src : Fin m → Finset (Fin n))
    (b : Fin n) (hb : b ∈ S.active)
    (bin : Fin n → ℕ) (s T : ℕ) (hT : 0 < T)
    (hP : ∀ i ∈ I, (P i).Nonempty)
    (hPactive : ∀ i ∈ I, P i ⊆ S.active)
    (hbin : ∀ i ∈ I, ∀ x ∈ P i,
      bin x = (Nat.log2 (S.mass x) + s) / T)
    (hone : ∀ i ∈ I, ∀ x ∈ P i, ∀ y ∈ P i, bin x = bin y)
    (ρ : ℝ) (hρ : 0 < ρ) (F t : ℕ) (hF : 0 < F)
    (hlarge : ∀ i ∈ I,
      ¬ ((∑ x ∈ src i, S.mass x : ℕ) : ℝ) ≤
        (ρ / (F : ℝ)) * (minTargetMass S (P i) : ℝ))
    (ht : ((2 ^ T * F : ℕ) : ℝ) ≤ ρ * (t : ℝ))
    (hdisj : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (src i) (src j))
    (witness : Fin n → (↑S.active : Set (Fin n)))
    (M : SimpleGraph (Fin n)) (r A K D : ℕ) (τ : ℝ)
    (hA : 1 ≤ A) (hcover : 1 ≤ (K : ℝ) * τ)
    (hdegree : ∀ z, M.degree z ≤ D)
    (hcomparison : ∀ u v, M.Adj u v → S.mass u ≤ A * S.mass v)
    (hroute : ∀ x ∈ (groupsAt I P b).biUnion src,
      ryo.StableTargets.within M r x (witness x).1)
    (hheavy : ∀ x ∈ (groupsAt I P b).biUnion src,
      τ * (S.mass (witness x).1 : ℝ) ≤
        (ryo.BagMass.linkWeight S.H
          (fun w : (↑S.active : Set (Fin n)) => S.bag w.1)
          (witness x) ⟨b, hb⟩ : ℝ)) :
    (groupsAt I P b).card ≤
      t * (A ^ r * K * ryo.TargetCapacity.ballCapacity D r) := by
  apply S.groupsAt_card_le_of_snapshot_capacity I P src b hb t ?_ hdisj
    witness M r A K D τ hA hcover hdegree hcomparison hroute hheavy
  intro i hi
  have hiI : i ∈ I := (Finset.mem_filter.mp hi).1
  have hbP : b ∈ P i := (Finset.mem_filter.mp hi).2
  exact large_choice_target_mass_le S (P i) (hP i hiI) (hPactive i hiI)
    bin s T hT (hbin i hiI) (hone i hiI) (src i) ρ hρ F t hF
    (hlarge i hiI) ht b hbP

end ryo.Planar.BagState
end Unit144
section Unit145
-- ryo.TargetActualCapacity
open Finset SimpleGraph
namespace ryo.Planar.TargetChoice
open ryo.Planar.BagState
open ryo.Planar.ExceptionalActualCenters

/-- Every source whose corrected choice contains one target has an active
auxiliary-ball witness on an upward link to that target. -/
theorem selected_target_witnesses
    {n : ℕ} {G : SimpleGraph (Fin n)}
    (Q : State G) (r : ℕ) (bin : Fin n → ℕ) (bit : ℕ → Bool)
    (sources : Finset (Fin n)) (b : Fin n) (hb : b ∈ Q.active)
    (hchoice : ∀ x ∈ sources, b ∈ highestTargets Q r bin bit x) :
    ∃ witness : Fin n → (↑Q.active : Set (Fin n)),
      ∀ x ∈ sources,
        ryo.StableTargets.within Q.auxiliary r x (witness x).1 ∧
        upward Q (witness x).1 b := by
  classical
  have hdata : ∀ x ∈ sources,
      ∃ z : (↑Q.active : Set (Fin n)),
        ryo.StableTargets.within Q.auxiliary r x z.1 ∧
        upward Q z.1 b := by
    intro x hx
    obtain ⟨z, hz, hzb⟩ := highestTargets_upward Q r bin bit x b
      (hchoice x hx)
    exact ⟨⟨z, hzb.1.2.1⟩, hz, hzb⟩
  let witness : Fin n → (↑Q.active : Set (Fin n)) := fun x =>
    if hx : x ∈ sources then Classical.choose (hdata x hx) else ⟨b, hb⟩
  refine ⟨witness, ?_⟩
  intro x hx
  simpa only [witness, dif_pos hx] using
    (Classical.choose_spec (hdata x hx))

end ryo.Planar.TargetChoice

namespace ryo.Planar.TargetChoice
open ryo.Planar.BagState
open ryo.Planar.ExceptionalActualCenters

/-- The actual pre-round choice supplies both the bounded auxiliary route
and the real heavy-link charge to a fixed selected target. -/
theorem preRound_selected_target_witnesses
    {n : ℕ} {G : SimpleGraph (Fin n)}
    (S : State G) (τ : ℝ) (k B T : ℕ) (s : Fin T)
    (r : ℕ) (bin : Fin n → ℕ) (bit : ℕ → Bool)
    (sources : Finset (Fin n)) (b : Fin n)
    (hb : b ∈ (S.preRound τ k B T s).active)
    (hchoice : ∀ x ∈ sources,
      b ∈ highestTargets (S.preRound τ k B T s) r bin bit x) :
    let Q := S.preRound τ k B T s
    ∃ witness : Fin n → (↑Q.active : Set (Fin n)),
      ∀ x ∈ sources,
        ryo.StableTargets.within Q.auxiliary r x (witness x).1 ∧
        τ * (Q.mass (witness x).1 : ℝ) ≤
          (ryo.BagMass.linkWeight Q.H
            (fun w : (↑Q.active : Set (Fin n)) => Q.bag w.1)
            (witness x) ⟨b, hb⟩ : ℝ) := by
  classical
  let Q := S.preRound τ k B T s
  dsimp only
  obtain ⟨witness, hw⟩ := selected_target_witnesses Q r bin bit sources
    b hb hchoice
  refine ⟨witness, ?_⟩
  intro x hx
  have hdata := hw x hx
  refine ⟨hdata.1, ?_⟩
  have hheavy := S.preRound_upward_heavy τ k B T s hdata.2
  simpa [ryo.BagMass.linkWeight, State.activeBag,
    (witness x).2, hb] using hheavy

end ryo.Planar.TargetChoice
end Unit145
section Unit146
-- ryo.TargetActualOccupancy
open Finset SimpleGraph
open scoped Classical BigOperators
namespace ryo.Planar.TargetChoice
open ryo.Planar.BagState
open ryo.TargetOverlapCount

/-- For one concrete pre-round snapshot, retaining only choice fibers above
the small-group threshold gives bounded target occupancy. The hypotheses
still have to be established for the actual post-discard family. -/
theorem preRound_large_choice_occupancy
    {n m : ℕ} {G : SimpleGraph (Fin n)}
    (S : State G) (τ : ℝ) (k B T : ℕ) (s : Fin T)
    (hT : 0 < T) (r : ℕ) (bit : ℕ → Bool)
    (I : Finset (Fin m)) (P : Fin m → Finset (Fin n))
    (src : Fin m → Finset (Fin n)) (rep : Fin m → Fin n)
    (hP : ∀ i ∈ I, (P i).Nonempty)
    (hrep : ∀ i ∈ I,
      P i = highestTargets (S.preRound τ k B T s) r
        (fun z => (Nat.log2 (S.mass z) + s.val) / T) bit (rep i))
    (hsourceChoice : ∀ i ∈ I, ∀ x ∈ src i,
      P i = highestTargets (S.preRound τ k B T s) r
        (fun z => (Nat.log2 (S.mass z) + s.val) / T) bit x)
    (ρ : ℝ) (hρ : 0 < ρ) (F t : ℕ) (hF : 0 < F)
    (hlarge : ∀ i ∈ I,
      ¬ ((∑ x ∈ src i, (S.preRound τ k B T s).mass x : ℕ) : ℝ) ≤
        (ρ / (F : ℝ)) *
          (minTargetMass (S.preRound τ k B T s) (P i) : ℝ))
    (ht : ((2 ^ T * F : ℕ) : ℝ) ≤ ρ * (t : ℝ))
    (hdisj : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (src i) (src j))
    (A K D : ℕ) (hA : 1 ≤ A) (hcover : 1 ≤ (K : ℝ) * τ)
    (hdegree : ∀ z, (S.preRound τ k B T s).auxiliary.degree z ≤ D)
    (hcomparison : ∀ u v, (S.preRound τ k B T s).auxiliary.Adj u v →
      (S.preRound τ k B T s).mass u ≤
        A * (S.preRound τ k B T s).mass v) :
    ∀ b ∈ (S.preRound τ k B T s).active,
      (groupsAt I P b).card ≤
        t * (A ^ r * K * ryo.TargetCapacity.ballCapacity D r) := by
  classical
  let Q := S.preRound τ k B T s
  let bin : Fin n → ℕ := fun z => (Nat.log2 (S.mass z) + s.val) / T
  intro b hb
  let sources := (groupsAt I P b).biUnion src
  have hchoice : ∀ x ∈ sources,
      b ∈ highestTargets Q r bin bit x := by
    intro x hx
    obtain ⟨i, hi, hxi⟩ := Finset.mem_biUnion.mp hx
    have hiI : i ∈ I := (Finset.mem_filter.mp hi).1
    have hbP : b ∈ P i := (Finset.mem_filter.mp hi).2
    rw [hsourceChoice i hiI x hxi] at hbP
    exact hbP
  obtain ⟨witness, hw⟩ :=
    preRound_selected_target_witnesses S τ k B T s r bin bit sources
      b hb hchoice
  apply Q.groupsAt_card_le_of_large_bin_choices I P src b hb bin
    s.val T hT hP ?_ ?_ ?_ ρ hρ F t hF hlarge ht hdisj
    witness Q.auxiliary r A K D τ hA hcover hdegree hcomparison
    (fun x hx => (hw x hx).1) (fun x hx => (hw x hx).2)
  · intro i hi y hy
    rw [hrep i hi] at hy
    exact (highestTargets_reachable Q r bin bit (rep i) y hy).2.2
  · intro i hi y hy
    rfl
  · intro i hi x hx y hy
    rw [hrep i hi] at hx hy
    exact highestTargets_same_bin Q r bin bit (rep i) x y hx hy

end ryo.Planar.TargetChoice
end Unit146
section Unit147
-- ryo.TargetLargeFiber
open Finset
namespace ryo.Planar.TargetChoice
open ryo.Planar.BagState
open ryo.Planar.ChoiceFamily

/-- The smallness test uses an entire choice fiber. Removing its small fibers
therefore leaves every surviving representative's full original fiber intact. -/
theorem nonSmall_indexed_fiber_eq_full
    {n : ℕ} {G : SimpleGraph (Fin n)}
    (Q : State G) (R₀ : Finset (Fin n))
    (choice : Fin n → Finset (Fin n)) (ρ : ℝ) (F : ℕ) :
    let R := R₀ \ smallSources Q R₀ choice ρ F
    let I := indices R choice
    let U := others R choice
    ∀ i ∈ I, insert i (U i) = R₀.filter (fun x => choice x = choice i) := by
  classical
  let small := smallSources Q R₀ choice ρ F
  let R := R₀ \ small
  let I := indices R choice
  let U := others R choice
  dsimp only
  obtain ⟨hrep, hcarrier, _, _⟩ := indexed_fibers R choice
  intro i hi
  have hiR : i ∈ R := (hrep i hi).1
  have hiR₀ : i ∈ R₀ := (Finset.mem_sdiff.mp hiR).1
  have hinot : i ∉ small := (Finset.mem_sdiff.mp hiR).2
  have hnotSmall : ∀ x ∈ R₀, choice x = choice i → x ∉ small := by
    intro x hx hchoice hxsmall
    have hxpred :
        ((∑ z ∈ R₀.filter (fun z => choice z = choice x), Q.mass z : ℕ) : ℝ) ≤
          (ρ / (F : ℝ)) * (minTargetMass Q (choice x) : ℝ) :=
      (Finset.mem_filter.mp (show x ∈ R₀.filter (fun z =>
        ((∑ w ∈ R₀.filter (fun v => choice v = choice z), Q.mass w : ℕ) : ℝ) ≤
          (ρ / (F : ℝ)) * (minTargetMass Q (choice z) : ℝ)) from hxsmall)).2
    apply hinot
    change i ∈ R₀.filter (fun z =>
      ((∑ w ∈ R₀.filter (fun v => choice v = choice z), Q.mass w : ℕ) : ℝ) ≤
        (ρ / (F : ℝ)) * (minTargetMass Q (choice z) : ℝ))
    exact Finset.mem_filter.mpr ⟨hiR₀, by simpa only [hchoice] using hxpred⟩
  ext x
  constructor
  · intro hx
    have hxr := hcarrier i hi x hx
    exact Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hxr.1).1, hxr.2⟩
  · intro hx
    obtain ⟨hxR₀, hxchoice⟩ := Finset.mem_filter.mp hx
    have hxR : x ∈ R := Finset.mem_sdiff.mpr
      ⟨hxR₀, hnotSmall x hxR₀ hxchoice⟩
    by_cases hxi : x = i
    · subst x
      exact Finset.mem_insert_self _ _
    · apply Finset.mem_insert_of_mem
      change x ∈ (R.filter (fun z => rep R choice z = i)).erase i
      apply Finset.mem_erase.mpr
      refine ⟨hxi, Finset.mem_filter.mpr ⟨hxR, ?_⟩⟩
      exact (rep_eq_of_choice_eq R choice hxR hiR hxchoice).trans
        (hrep i hi).2.1

end ryo.Planar.TargetChoice

namespace ryo.Planar.TargetChoice
open ryo.Planar.BagState
open ryo.Planar.ChoiceFamily

/-- Every retained indexed fiber is strictly above the small-group test
against the minimum mass of its common target set. -/
theorem nonSmall_indexed_fiber_large
    {n : ℕ} {G : SimpleGraph (Fin n)}
    (Q : State G) (R₀ : Finset (Fin n))
    (choice : Fin n → Finset (Fin n)) (ρ : ℝ) (F : ℕ) :
    let R := R₀ \ smallSources Q R₀ choice ρ F
    let I := indices R choice
    let U := others R choice
    ∀ i ∈ I,
      ¬ ((∑ x ∈ insert i (U i), Q.mass x : ℕ) : ℝ) ≤
        (ρ / (F : ℝ)) * (minTargetMass Q (choice i) : ℝ) := by
  classical
  let small := smallSources Q R₀ choice ρ F
  let R := R₀ \ small
  let I := indices R choice
  let U := others R choice
  dsimp only
  obtain ⟨hrep, _, _, _⟩ := indexed_fibers R choice
  intro i hi hsmall
  have hiR : i ∈ R := (hrep i hi).1
  have hiR₀ : i ∈ R₀ := (Finset.mem_sdiff.mp hiR).1
  have hinot : i ∉ small := (Finset.mem_sdiff.mp hiR).2
  have heq := nonSmall_indexed_fiber_eq_full Q R₀ choice ρ F i hi
  rw [heq] at hsmall
  apply hinot
  change i ∈ R₀.filter (fun z =>
    ((∑ w ∈ R₀.filter (fun v => choice v = choice z), Q.mass w : ℕ) : ℝ) ≤
      (ρ / (F : ℝ)) * (minTargetMass Q (choice z) : ℝ))
  exact Finset.mem_filter.mpr ⟨hiR₀, hsmall⟩

end ryo.Planar.TargetChoice
end Unit147
section Unit148
-- ryo.TargetConcreteOccupancy
open Finset SimpleGraph
open scoped Classical BigOperators
namespace ryo.Planar.TargetChoice
open ryo.Planar.BagState
open ryo.Planar.ChoiceFamily
open ryo.TargetOverlapCount

/-- The complete retained non-small highest-bin choice fibers in a concrete
pre-round snapshot have bounded occupancy at every active target. -/
theorem preRound_nonSmall_fiber_occupancy
    {n : ℕ} {G : SimpleGraph (Fin n)}
    (S : State G) (τ : ℝ) (k B T : ℕ) (s : Fin T)
    (hT : 0 < T) (r : ℕ) (bit : ℕ → Bool)
    (R₀ : Finset (Fin n))
    (hnonempty : ∀ x ∈ R₀,
      (highestTargets (S.preRound τ k B T s) r
        (fun z => (Nat.log2 (S.mass z) + s.val) / T) bit x).Nonempty)
    (ρ : ℝ) (hρ : 0 < ρ) (F t : ℕ) (hF : 0 < F)
    (ht : ((2 ^ T * F : ℕ) : ℝ) ≤ ρ * (t : ℝ))
    (A K D : ℕ) (hA : 1 ≤ A) (hcover : 1 ≤ (K : ℝ) * τ)
    (hdegree : ∀ z, (S.preRound τ k B T s).auxiliary.degree z ≤ D)
    (hcomparison : ∀ u v, (S.preRound τ k B T s).auxiliary.Adj u v →
      (S.preRound τ k B T s).mass u ≤
        A * (S.preRound τ k B T s).mass v) :
    let Q := S.preRound τ k B T s
    let bin : Fin n → ℕ := fun z => (Nat.log2 (S.mass z) + s.val) / T
    let choice := highestTargets Q r bin bit
    let R := R₀ \ smallSources Q R₀ choice ρ F
    let I := indices R choice
    let U := others R choice
    ∀ b ∈ Q.active,
      (groupsAt I choice b).card ≤
        t * (A ^ r * K * ryo.TargetCapacity.ballCapacity D r) := by
  classical
  let Q := S.preRound τ k B T s
  let bin : Fin n → ℕ := fun z => (Nat.log2 (S.mass z) + s.val) / T
  let choice := highestTargets Q r bin bit
  let R := R₀ \ smallSources Q R₀ choice ρ F
  let I := indices R choice
  let U := others R choice
  let src : Fin n → Finset (Fin n) := fun i => insert i (U i)
  dsimp only
  obtain ⟨hrep, hcarrier, hdisj, _⟩ := indexed_fibers R choice
  have hP : ∀ i ∈ I, (choice i).Nonempty := by
    intro i hi
    exact hnonempty i ((Finset.mem_sdiff.mp (hrep i hi).1).1)
  have hsourceChoice : ∀ i ∈ I, ∀ x ∈ src i, choice i = choice x := by
    intro i hi x hx
    exact (hcarrier i hi x hx).2.symm
  have hlarge : ∀ i ∈ I,
      ¬ ((∑ x ∈ src i, Q.mass x : ℕ) : ℝ) ≤
        (ρ / (F : ℝ)) * (minTargetMass Q (choice i) : ℝ) := by
    intro i hi
    exact nonSmall_indexed_fiber_large Q R₀ choice ρ F i hi
  exact preRound_large_choice_occupancy S τ k B T s hT r bit
    I choice src id hP (by intro i hi; rfl)
    hsourceChoice ρ hρ F t hF hlarge ht
    (fun i hi j hj hij => hdisj i hi j hj hij)
    A K D hA hcover hdegree hcomparison

end ryo.Planar.TargetChoice

namespace ryo.Planar.TargetChoice
open ryo.Planar.BagState
open ryo.TargetOverlapCount

/-- Old support-conflict control and the actual light-cut parameters supply
all capacity inputs for complete retained highest-bin choice fibers. -/
theorem preRound_nonSmall_fiber_occupancy_of_old_invariants
    {n : ℕ} {G : SimpleGraph (Fin n)}
    (S : State G) (τ : ℝ) (hτ : 0 < τ)
    (k B T : ℕ) (s : Fin T) (hT : 0 < T)
    (r : ℕ) (bit : ℕ → Bool) (R₀ : Finset (Fin n))
    (hnonempty : ∀ x ∈ R₀,
      (highestTargets (S.preRound τ k B T s) r
        (fun z => (Nat.log2 (S.mass z) + s.val) / T) bit x).Nonempty)
    (D K : ℕ)
    (hD : ∀ x, S.supportConflict.degree x ≤ D)
    (hcompare : ∀ x y, S.supportConflict.Adj x y →
      S.mass x ≤ S.mass y * 2 ^ k)
    (hK : (2 ^ k : ℝ) ≤ (K : ℝ) * τ)
    (ρ : ℝ) (hρ : 0 < ρ) (F t : ℕ) (hF : 0 < F)
    (ht : ((2 ^ T * F : ℕ) : ℝ) ≤ ρ * (t : ℝ)) :
    let Q := S.preRound τ k B T s
    let bin : Fin n → ℕ := fun z => (Nat.log2 (S.mass z) + s.val) / T
    let choice := highestTargets Q r bin bit
    let R := R₀ \ smallSources Q R₀ choice ρ F
    let I := ryo.Planar.ChoiceFamily.indices R choice
    ∀ b ∈ Q.active,
      (groupsAt I choice b).card ≤
        t * ((2 ^ k) ^ r * K *
          ryo.TargetCapacity.ballCapacity (D + K) r) := by
  have hA : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  have hcover : (1 : ℝ) ≤ (K : ℝ) * τ := by
    exact le_trans (by exact_mod_cast hA) hK
  exact preRound_nonSmall_fiber_occupancy S τ k B T s hT r bit R₀
    hnonempty ρ hρ F t hF ht (2 ^ k) K (D + K) hA hcover
    (S.preRound_auxiliary_degree_le τ hτ k B T s D K hD hK)
    (S.preRound_auxiliary_mass_comparison τ k B T s hcompare)

end ryo.Planar.TargetChoice
namespace ryo.Planar.TargetChoice
open ryo.Planar.BagState
open ryo.Planar.ExceptionalActualCenters
open ryo.TargetOverlapCount

/-- The sixth-discard source family and the occupancy family are the same
concrete collection of non-small highest-bin choice fibers. -/
theorem preRound_sixth_retained_occupancy
    {n : ℕ} {G : SimpleGraph (Fin n)}
    (S : State G) (τ : ℝ) (hτ : 0 < τ)
    (k B T : ℕ) (s : Fin T) (hT : 0 < T)
    (J i D K : ℕ) (bit : ℕ → Bool)
    (hD : ∀ x, S.supportConflict.degree x ≤ D)
    (hcompare : ∀ x y, S.supportConflict.Adj x y →
      S.mass x ≤ S.mass y * 2 ^ k)
    (hK : (2 ^ k : ℝ) ≤ (K : ℝ) * τ)
    (ρ : ℝ) (hρ : 0 < ρ) (t : ℕ)
    (ht :
      let a := 3 * 2 ^ (2 * (D + 1)) * (3 * (D + 1))
      let F := 2 ^ (2 * a + (3 * (D + 1)) * (D + 1))
      ((2 ^ T * F : ℕ) : ℝ) ≤ ρ * (t : ℝ)) :
    let Q := S.preRound τ k B T s
    let P := Q.discard ((Finset.range (scaleCount Q)).biUnion
      (centers Q (5 ^ J) (2 ^ k) B))
    let Z := P.discard (unstableCenters Q P i)
    let bin : Fin n → ℕ := fun z => (Nat.log2 (S.mass z) + s.val) / T
    let R₀ := eligibleZeroSources Q Z (5 ^ i) bin bit
    let choice := highestTargets Q (5 ^ i) bin bit
    let a := 3 * 2 ^ (2 * (D + 1)) * (3 * (D + 1))
    let F := 2 ^ (2 * a + (3 * (D + 1)) * (D + 1))
    let R := R₀ \ smallSources Q R₀ choice ρ F
    let I := ryo.Planar.ChoiceFamily.indices R choice
    ∀ b ∈ Q.active,
      (groupsAt I choice b).card ≤
        t * ((2 ^ k) ^ (5 ^ i) * K *
          ryo.TargetCapacity.ballCapacity (D + K) (5 ^ i)) := by
  classical
  let Q := S.preRound τ k B T s
  let P := Q.discard ((Finset.range (scaleCount Q)).biUnion
    (centers Q (5 ^ J) (2 ^ k) B))
  let Z := P.discard (unstableCenters Q P i)
  let bin : Fin n → ℕ := fun z => (Nat.log2 (S.mass z) + s.val) / T
  let R₀ := eligibleZeroSources Q Z (5 ^ i) bin bit
  let a := 3 * 2 ^ (2 * (D + 1)) * (3 * (D + 1))
  let F := 2 ^ (2 * a + (3 * (D + 1)) * (D + 1))
  dsimp only
  have hnonempty : ∀ x ∈ R₀,
      (highestTargets Q (5 ^ i) bin bit x).Nonempty := by
    intro x hx
    exact (highestTargets_spec Q (5 ^ i) bin bit x).2
      (Finset.mem_filter.mp hx).2.2
  have hF : 0 < F := by positivity
  exact preRound_nonSmall_fiber_occupancy_of_old_invariants S τ hτ k B T
    s hT (5 ^ i) bit R₀ hnonempty D K hD hcompare hK ρ hρ F t hF ht

end ryo.Planar.TargetChoice
end Unit148
section Unit149
-- ryo.TargetGroupGeometry
open Finset SimpleGraph
open scoped Classical BigOperators
namespace ryo.Planar.TargetChoice
open ryo.Planar.BagState
open ryo.Planar.ChoiceFamily
open ryo.Planar.ExceptionalActualCenters

/-- Entire source-corridor unions of two distinct selected choice fibers
are disjoint, not just their representative corridors. -/
theorem distinct_choice_group_corridors_disjoint
    {n : ℕ} {G : SimpleGraph (Fin n)}
    (Q : State G) (r : ℕ) (hr : 1 ≤ r)
    (bin : Fin n → ℕ) (bit : ℕ → Bool)
    (R : Finset (Fin n)) (hR : R ⊆ Q.active)
    (hstable : ∀ x ∈ R,
      ryo.StableTargets.targets Q.auxiliary (upward Q) r x =
      ryo.StableTargets.targets Q.auxiliary (upward Q) (5 * r) x)
    (i j : Fin n)
    (hi : i ∈ indices R (highestTargets Q r bin bit))
    (hj : j ∈ indices R (highestTargets Q r bin bit))
    (hij : i ≠ j) :
    let U := others R (highestTargets Q r bin bit)
    let src := fun q => (insert q (U q)).biUnion
      (ryo.StableCorridors.corridor Q.auxiliary Q.support r)
    Disjoint (src i) (src j) := by
  classical
  let choice := highestTargets Q r bin bit
  let U := others R choice
  let src := fun q => (insert q (U q)).biUnion
    (ryo.StableCorridors.corridor Q.auxiliary Q.support r)
  dsimp only
  obtain ⟨_, hcarrier, _, _⟩ := indexed_fibers R choice
  have hdiff : choice i ≠ choice j := by
    intro heq
    exact hij (choice_injective_on_indices R choice i j hi hj heq)
  apply Finset.disjoint_left.mpr
  intro v hvi hvj
  obtain ⟨x, hxi, hvx⟩ := Finset.mem_biUnion.mp hvi
  obtain ⟨y, hyj, hvy⟩ := Finset.mem_biUnion.mp hvj
  have hxc := hcarrier i hi x hxi
  have hyc := hcarrier j hj y hyj
  have hxy : choice x ≠ choice y := by
    intro heq
    apply hdiff
    calc
      choice i = choice x := hxc.2.symm
      _ = choice y := heq
      _ = choice j := hyc.2
  have hd := corridors_disjoint_of_distinct_highestTargets Q r hr bin bit
    x y (hR hxc.1) (hR hyc.1) (hstable x hxc.1) (hstable y hyc.1) hxy
  exact (Finset.disjoint_left.mp hd) hvx hvy

end ryo.Planar.TargetChoice

namespace ryo.Planar.TargetChoice
open ryo.Planar.BagState
open ryo.Planar.ChoiceFamily

/-- The full union of corridors in a selected zero-bit source fiber misses
every active one-bit target support in the same actual pre-round snapshot. -/
theorem preRound_group_corridor_disjoint_one_bit_target
    {n : ℕ} {G : SimpleGraph (Fin n)}
    (S : State G) (τ : ℝ) (k B T : ℕ) (s : Fin T)
    (hT : 0 < T) (hk : k < T)
    (hcompare : ∀ a b, S.supportConflict.Adj a b →
      S.mass a ≤ S.mass b * 2 ^ k)
    (bit : ℕ → Bool) (r : ℕ)
    (R : Finset (Fin n))
    (hR : R ⊆ (S.preRound τ k B T s).active)
    (hzero : ∀ x ∈ R,
      bit ((Nat.log2 (S.mass x) + s.val) / T) = false)
    (i : Fin n)
    (hi : i ∈ indices R (highestTargets (S.preRound τ k B T s) r
      (fun z => (Nat.log2 (S.mass z) + s.val) / T) bit))
    (y : Fin n) (hy : y ∈ (S.preRound τ k B T s).active)
    (hone : bit ((Nat.log2 (S.mass y) + s.val) / T) = true) :
    let Q := S.preRound τ k B T s
    let choice := highestTargets Q r
      (fun z => (Nat.log2 (S.mass z) + s.val) / T) bit
    let U := others R choice
    Disjoint ((insert i (U i)).biUnion
      (ryo.StableCorridors.corridor Q.auxiliary Q.support r))
      (Q.support y) := by
  classical
  let Q := S.preRound τ k B T s
  let choice := highestTargets Q r
    (fun z => (Nat.log2 (S.mass z) + s.val) / T) bit
  let U := others R choice
  dsimp only
  obtain ⟨_, hcarrier, _, _⟩ := indexed_fibers R choice
  apply Finset.disjoint_left.mpr
  intro v hv hvy
  obtain ⟨x, hx, hvx⟩ := Finset.mem_biUnion.mp hv
  have hxR := (hcarrier i hi x hx).1
  have hd := preRound_corridor_disjoint_one_bit_target S τ k B T s
    hT hk hcompare bit r x y (hR hxR) hy (hzero x hxR) hone
  exact (Finset.disjoint_left.mp hd) hvx hvy

end ryo.Planar.TargetChoice
namespace ryo.Planar.TargetChoice
open ryo.Planar.BagState
open ryo.Planar.ChoiceFamily
open ryo.Planar.ExceptionalActualCenters

/-- The actual sixth-discard survivor family has both corridor separations
needed by the simultaneous group conflict count. -/
theorem preRound_sixth_group_separations
    {n : ℕ} {G : SimpleGraph (Fin n)}
    (S : State G) (τ : ℝ) (k B T : ℕ) (s : Fin T)
    (hT : 0 < T) (hk : k < T)
    (hcompare : ∀ a b, S.supportConflict.Adj a b →
      S.mass a ≤ S.mass b * 2 ^ k)
    (J i : ℕ) (bit : ℕ → Bool) (ρ : ℝ) (F : ℕ) :
    let Q := S.preRound τ k B T s
    let P := Q.discard ((Finset.range (scaleCount Q)).biUnion
      (centers Q (5 ^ J) (2 ^ k) B))
    let Z := P.discard (unstableCenters Q P i)
    let bin : Fin n → ℕ := fun z => (Nat.log2 (S.mass z) + s.val) / T
    let R₀ := eligibleZeroSources Q Z (5 ^ i) bin bit
    let choice := highestTargets Q (5 ^ i) bin bit
    let R := R₀ \ smallSources Q R₀ choice ρ F
    let I := indices R choice
    let U := others R choice
    let src := fun q => (insert q (U q)).biUnion
      (ryo.StableCorridors.corridor Q.auxiliary Q.support (5 ^ i))
    (∀ a ∈ I, ∀ b ∈ I, a ≠ b → Disjoint (src a) (src b)) ∧
    (∀ a ∈ I, ∀ b ∈ I,
      Disjoint (src a) ((choice b).biUnion Q.support)) := by
  classical
  let Q := S.preRound τ k B T s
  let P := Q.discard ((Finset.range (scaleCount Q)).biUnion
    (centers Q (5 ^ J) (2 ^ k) B))
  let Z := P.discard (unstableCenters Q P i)
  let bin : Fin n → ℕ := fun z => (Nat.log2 (S.mass z) + s.val) / T
  let R₀ := eligibleZeroSources Q Z (5 ^ i) bin bit
  let choice := highestTargets Q (5 ^ i) bin bit
  let R := R₀ \ smallSources Q R₀ choice ρ F
  let I := indices R choice
  let U := others R choice
  let src := fun q => (insert q (U q)).biUnion
    (ryo.StableCorridors.corridor Q.auxiliary Q.support (5 ^ i))
  dsimp only
  have hRZ : R ⊆ Z.active := by
    intro x hx
    exact (Finset.mem_filter.mp (Finset.mem_sdiff.mp hx).1).1
  have hRQ : R ⊆ Q.active := by
    intro x hx
    have hxZ := hRZ hx
    have hxP : x ∈ P.active := (Finset.mem_sdiff.mp hxZ).1
    exact (Finset.mem_sdiff.mp hxP).1
  have hzero : ∀ x ∈ R, bit (bin x) = false := by
    intro x hx
    exact (Finset.mem_filter.mp (Finset.mem_sdiff.mp hx).1).2.1
  have hstable : ∀ x ∈ R,
      ryo.StableTargets.targets Q.auxiliary (upward Q) (5 ^ i) x =
      ryo.StableTargets.targets Q.auxiliary (upward Q) (5 * 5 ^ i) x := by
    intro x hx
    have hxZ := hRZ hx
    have hxP : x ∈ P.active := (Finset.mem_sdiff.mp hxZ).1
    have hnot : x ∉ unstableCenters Q P i :=
      (Finset.mem_sdiff.mp hxZ).2
    have heqAt : ryo.StableScaleCount.targetsAt Q.auxiliary
        (upward Q) (5 ^ i) x =
      ryo.StableScaleCount.targetsAt Q.auxiliary
        (upward Q) (5 ^ (i + 1)) x := by
      by_contra hneq
      exact hnot (Finset.mem_filter.mpr ⟨hxP, hneq⟩)
    ext y
    have hy := congrArg (fun F : Finset (Fin n) => y ∈ F) heqAt
    simpa only [ryo.StableScaleCount.targetsAt, Finset.mem_filter,
      Finset.mem_univ, true_and, pow_succ, Nat.mul_comm] using
      (iff_of_eq hy)
  have hr : 1 ≤ 5 ^ i := by
    have hpos : 0 < 5 ^ i := pow_pos (by omega) i
    omega
  constructor
  · intro a ha b hb hab
    exact distinct_choice_group_corridors_disjoint Q (5 ^ i) hr bin bit
      R hRQ hstable a b ha hb hab
  · intro a ha b hb
    apply Finset.disjoint_left.mpr
    intro v hva hvb
    obtain ⟨y, hy, hvy⟩ := Finset.mem_biUnion.mp hvb
    have hychoice : y ∈ choice b := hy
    have hyt := highestTargets_reachable Q (5 ^ i) bin bit b y hychoice
    have hd := preRound_group_corridor_disjoint_one_bit_target
      S τ k B T s hT hk hcompare bit (5 ^ i) R hRQ hzero
      a ha y hyt.2.2 hyt.2.1
    exact (Finset.disjoint_left.mp hd) hva hvy

end ryo.Planar.TargetChoice
end Unit149
section Unit150
-- ryo.TargetUnmergedGeometry
open Finset SimpleGraph
open scoped Classical BigOperators
namespace ryo.Planar.TargetChoice
open ryo.Planar.BagState
open ryo.Planar.ChoiceFamily
open ryo.Planar.ExceptionalActualCenters

/-- The actual unstable discard enforces stability for every survivor,
including a zero-bit bag with no selected target. -/
theorem stable_of_unstable_discard
    {n : ℕ} {G : SimpleGraph (Fin n)}
    (Q P : State G) (i : ℕ) (x : Fin n)
    (hx : x ∈ (P.discard (unstableCenters Q P i)).active) :
    ryo.StableTargets.targets Q.auxiliary (upward Q) (5 ^ i) x =
    ryo.StableTargets.targets Q.auxiliary (upward Q) (5 * 5 ^ i) x := by
  have hxP : x ∈ P.active := (Finset.mem_sdiff.mp hx).1
  have hnot : x ∉ unstableCenters Q P i := (Finset.mem_sdiff.mp hx).2
  have heqAt : ryo.StableScaleCount.targetsAt Q.auxiliary
      (upward Q) (5 ^ i) x =
    ryo.StableScaleCount.targetsAt Q.auxiliary
      (upward Q) (5 ^ (i + 1)) x := by
    by_contra hneq
    exact hnot (Finset.mem_filter.mpr ⟨hxP, hneq⟩)
  ext y
  have hy := congrArg (fun F : Finset (Fin n) => y ∈ F) heqAt
  simpa only [ryo.StableScaleCount.targetsAt, Finset.mem_filter,
    Finset.mem_univ, true_and, pow_succ, Nat.mul_comm] using
    (iff_of_eq hy)

/-- After the sixth discard, every unmerged active bag is separated from
the full corridor union of each non-small source group. -/
theorem preRound_sixth_group_unmerged_disjoint
    {n : ℕ} {G : SimpleGraph (Fin n)}
    (S : State G) (τ : ℝ) (k B T : ℕ) (s : Fin T)
    (hT : 0 < T) (hk : k < T)
    (hcompare : ∀ a b, S.supportConflict.Adj a b →
      S.mass a ≤ S.mass b * 2 ^ k)
    (J i : ℕ) (bit : ℕ → Bool) (ρ : ℝ) (F : ℕ) :
    let Q := S.preRound τ k B T s
    let P := Q.discard ((Finset.range (scaleCount Q)).biUnion
      (centers Q (5 ^ J) (2 ^ k) B))
    let Z := P.discard (unstableCenters Q P i)
    let bin : Fin n → ℕ := fun z => (Nat.log2 (S.mass z) + s.val) / T
    let R₀ := eligibleZeroSources Q Z (5 ^ i) bin bit
    let choice := highestTargets Q (5 ^ i) bin bit
    let small := smallSources Q R₀ choice ρ F
    let R := R₀ \ small
    let live := Z.discard small
    let I := indices R choice
    let U := others R choice
    let src := fun q => (insert q (U q)).biUnion
      (ryo.StableCorridors.corridor Q.auxiliary Q.support (5 ^ i))
    ∀ a ∈ I, ∀ b ∈ live.active \ R,
      Disjoint (src a) (live.support b) := by
  classical
  let Q := S.preRound τ k B T s
  let P := Q.discard ((Finset.range (scaleCount Q)).biUnion
    (centers Q (5 ^ J) (2 ^ k) B))
  let Z := P.discard (unstableCenters Q P i)
  let bin : Fin n → ℕ := fun z => (Nat.log2 (S.mass z) + s.val) / T
  let R₀ := eligibleZeroSources Q Z (5 ^ i) bin bit
  let choice := highestTargets Q (5 ^ i) bin bit
  let small := smallSources Q R₀ choice ρ F
  let R := R₀ \ small
  let live := Z.discard small
  let I := indices R choice
  let U := others R choice
  let src := fun q => (insert q (U q)).biUnion
    (ryo.StableCorridors.corridor Q.auxiliary Q.support (5 ^ i))
  dsimp only
  obtain ⟨hrep, hcarrier, _, _⟩ := indexed_fibers R choice
  have hRZ : R ⊆ Z.active := by
    intro x hx
    exact (Finset.mem_filter.mp (Finset.mem_sdiff.mp hx).1).1
  have hRQ : R ⊆ Q.active := by
    intro x hx
    have hxP : x ∈ P.active := (Finset.mem_sdiff.mp (hRZ hx)).1
    exact (Finset.mem_sdiff.mp hxP).1
  have hzero : ∀ x ∈ R, bit (bin x) = false := by
    intro x hx
    exact (Finset.mem_filter.mp (Finset.mem_sdiff.mp hx).1).2.1
  have hr : 1 ≤ 5 ^ i := by
    have hpos : 0 < 5 ^ i := pow_pos (by omega) i
    omega
  intro a ha b hb
  have hbLive : b ∈ live.active := (Finset.mem_sdiff.mp hb).1
  have hbNotR : b ∉ R := (Finset.mem_sdiff.mp hb).2
  have hbZ : b ∈ Z.active := (Finset.mem_sdiff.mp hbLive).1
  have hbNotSmall : b ∉ small := (Finset.mem_sdiff.mp hbLive).2
  have hbP : b ∈ P.active := (Finset.mem_sdiff.mp hbZ).1
  have hbQ : b ∈ Q.active := (Finset.mem_sdiff.mp hbP).1
  change Disjoint (src a) (Q.support b)
  by_cases hbit : bit (bin b) = true
  · exact preRound_group_corridor_disjoint_one_bit_target S τ k B T s
      hT hk hcompare bit (5 ^ i) R hRQ hzero a ha b hbQ hbit
  · have hbit0 : bit (bin b) = false := by
      cases hval : bit (bin b) with
      | false => rfl
      | true => exact False.elim (hbit hval)
    have hnone : ¬ (candidates Q (5 ^ i) bin bit b).Nonempty := by
      intro hc
      have hbR₀ : b ∈ R₀ := Finset.mem_filter.mpr ⟨hbZ, hbit0, hc⟩
      exact hbNotR (Finset.mem_sdiff.mpr ⟨hbR₀, hbNotSmall⟩)
    have hchoiceEmpty : choice b = ∅ := by
      simpa [choice, highestTargets, hnone]
    have hstableB := stable_of_unstable_discard Q P i b hbZ
    apply Finset.disjoint_left.mpr
    intro v hv hva
    obtain ⟨x, hx, hvx⟩ := Finset.mem_biUnion.mp hv
    have hxc := hcarrier a ha x hx
    have hchoiceNonempty : (choice a).Nonempty := by
      have haR₀ := (Finset.mem_sdiff.mp (hrep a ha).1).1
      exact (highestTargets_spec Q (5 ^ i) bin bit a).2
        (Finset.mem_filter.mp haR₀).2.2
    have hchoiceDiff : choice x ≠ choice b := by
      rw [hxc.2, hchoiceEmpty]
      exact hchoiceNonempty.ne_empty
    have hstableX := stable_of_unstable_discard Q P i x (hRZ hxc.1)
    have hd := corridors_disjoint_of_distinct_highestTargets Q (5 ^ i) hr
      bin bit x b (hRQ hxc.1) hbQ hstableX hstableB hchoiceDiff
    have hvb : v ∈ ryo.StableCorridors.corridor Q.auxiliary Q.support
        (5 ^ i) b :=
      (ryo.StableCorridors.mem_corridor_iff _ _ _ _ _).mpr
        ⟨b, ryo.StableTargets.within_mono
          (ryo.StableTargets.within_refl Q.auxiliary b) (by omega), hva⟩
    exact (Finset.disjoint_left.mp hd) hvx hvb

end ryo.Planar.TargetChoice
end Unit150
section Unit151
-- ryo.FamilyConflictDegree
open scoped Classical BigOperators
namespace ryo.Planar.BagState.FamilyConflictBridge
open ryo.Planar.BagState ryo.TargetOverlapCount

/-- The conditional overlap counts now bound the exact support-conflict graph
of one final bag state, provided that state's active labels are precisely the
group representatives and unmerged labels. -/
theorem final_support_conflict_degree {n m : ℕ} {G : SimpleGraph (Fin n)}
    (S Q : State G) (I : Finset (Fin m))
    (y : Fin m → Fin n) (P : Fin m → Finset (Fin n))
    (src : Fin m → Finset (Fin n)) (B : Finset (Fin n))
    (C : SimpleGraph (Fin n)) (D Z N : ℕ)
    (hactive : Q.active = I.image y ∪ B)
    (hgroup : ∀ i ∈ I, Q.support (y i) = groupSupport src P S.support i)
    (hB : ∀ b ∈ B, Q.support b = S.support b)
    (hconflict : ∀ a b, a ≠ b →
      ¬Disjoint (S.support a) (S.support b) → C.Adj a b)
    (hsrc : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (src i) (src j))
    (hcross : ∀ i ∈ I, ∀ j ∈ I, i ≠ j →
      Disjoint (src i) ((P j).biUnion S.support))
    (hsrcB : ∀ i ∈ I, ∀ b ∈ B, Disjoint (src i) (S.support b))
    (hdeg : ∀ a, C.degree a ≤ D)
    (hsize : ∀ i ∈ I, (P i).card ≤ Z)
    (hocc : ∀ a, (groupsAt I P a).card ≤ N) :
    ∀ x, Q.supportConflict.degree x ≤
      max (Z * (D + 1) * (N + 1)) ((D + 1) * N + D) := by
  obtain ⟨hg, hb⟩ := conflict_counts_in_final_state S Q I y P src B C D Z N
    hgroup hB hconflict hsrc hcross hsrcB hdeg hsize hocc
  apply Q.supportConflict_degree_le_of_partition I y B hactive _
  · intro i hi
    exact (hg i hi).trans (Nat.le_max_left _ _)
  · intro b hbB
    exact (hb b hbB).trans (Nat.le_max_right _ _)
end ryo.Planar.BagState.FamilyConflictBridge

namespace ryo.Planar.BagState.FamilyConflictBridge
open ryo.Planar.BagState ryo.Planar.BagState.FamilyGroup
open ryo.Planar.BagState.FamilySelected ryo.TargetOverlapCount

end ryo.Planar.BagState.FamilyConflictBridge
end Unit151
section Unit152
-- ryo.TargetGroupConflictBridge
open Finset SimpleGraph
open scoped Classical BigOperators
namespace ryo.Planar.TargetChoice
open ryo.Planar.BagState
open ryo.Planar.BagState.FamilyConflictBridge
open ryo.Planar.ChoiceFamily
open ryo.TargetOverlapCount

/-- Historical-corridor grouping plus the exact support-overlap count yields
a merged state with bounded support-conflict degree. This bridge keeps only
the geometric and occupancy inputs specific to the chosen family explicit. -/
theorem group_by_highest_targets_with_conflict_degree
    {n : ℕ} {G : SimpleGraph (Fin n)}
    (old live : State G) (r : ℕ)
    (bin : Fin n → ℕ) (bit : ℕ → Bool)
    (R : Finset (Fin n)) (L C : SimpleGraph (Fin n))
    (hsupport : live.support = old.support)
    (hRold : R ⊆ old.active) (hRlive : R ⊆ live.active)
    (hliveold : live.active ⊆ old.active)
    (hcandidates : ∀ x ∈ R, (candidates old r bin bit x).Nonempty)
    (hL : L ≤ quotient live.H live.active live.bag)
    (hC : old.supportConflict ≤ C)
    (D Z N : ℕ) (hdegree : ∀ x, C.degree x ≤ D)
    (hsrc :
      let choice := highestTargets old r bin bit
      let I := indices R choice
      let U := others R choice
      let src := fun i => (insert i (U i)).biUnion
        (ryo.StableCorridors.corridor old.auxiliary old.support r)
      ∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (src i) (src j))
    (hcross :
      let choice := highestTargets old r bin bit
      let I := indices R choice
      let U := others R choice
      let src := fun i => (insert i (U i)).biUnion
        (ryo.StableCorridors.corridor old.auxiliary old.support r)
      ∀ i ∈ I, ∀ j ∈ I, i ≠ j →
        Disjoint (src i) ((choice j).biUnion old.support))
    (hsrcB :
      let choice := highestTargets old r bin bit
      let I := indices R choice
      let U := others R choice
      let src := fun i => (insert i (U i)).biUnion
        (ryo.StableCorridors.corridor old.auxiliary old.support r)
      ∀ i ∈ I, ∀ b ∈ live.active \ R,
        Disjoint (src i) (old.support b))
    (hsize :
      let choice := highestTargets old r bin bit
      let I := indices R choice
      ∀ i ∈ I, (choice i).card ≤ Z)
    (hocc :
      let choice := highestTargets old r bin bit
      let I := indices R choice
      ∀ a, (groupsAt I choice a).card ≤ N) :
    let choice := highestTargets old r bin bit
    let I := indices R choice
    let U := others R choice
    let src := fun i => (insert i (U i)).biUnion
      (ryo.StableCorridors.corridor old.auxiliary old.support r)
    let B := live.active \ R
    ∃ (Q : State G) (f : Fin n → Fin n),
      Q.H = live.H ∧
      Q.active = I ∪ B ∧
      (∀ x, Q.supportConflict.degree x ≤
        max (Z * (D + 1) * (N + 1)) ((D + 1) * N + D)) ∧
      (∀ i ∈ I,
        Q.support i = groupSupport src choice live.support i ∧
        Q.mass i = live.mass i + ∑ x ∈ U i, live.mass x) ∧
      (∀ b ∈ B, Q.support b = live.support b ∧ Q.mass b = live.mass b) ∧
      (∀ p, p ∉ R → f p = p) ∧
      (∀ i ∈ I, ∀ p ∈ insert i (U i), f p = i) ∧
      (∀ p q, live.marked.Adj p q → f p ≠ f q →
        Q.marked.Adj (f p) (f q)) ∧
      (∀ p q, L.Adj p q → f p ≠ f q →
        Q.marked.Adj (f p) (f q)) ∧
      (∀ p ∈ live.active, f p ∈ Q.active ∧ live.bag p ⊆ Q.bag (f p)) ∧
      Q.marked = ryo.Planar.BagState.MarkedPushforward.pushMarked
        (live.marked ⊔ L) f := by
  classical
  let choice := highestTargets old r bin bit
  let I := indices R choice
  let U := others R choice
  let src := fun i => (insert i (U i)).biUnion
    (ryo.StableCorridors.corridor old.auxiliary old.support r)
  let B := live.active \ R
  dsimp only at hsrc hcross hsrcB hsize hocc ⊢
  have hB : B ⊆ live.active := Finset.sdiff_subset
  have hBaway : Disjoint B R := by
    apply Finset.disjoint_left.mpr
    intro x hxB hxR
    exact (Finset.mem_sdiff.mp hxB).2 hxR
  obtain ⟨Q, f, hH, hactive, hgroup, hBsupport, hout, hin, hmark, hselect, hbagmap, hmarkEq⟩ :=
    group_by_highest_targets old live r bin bit R B L hsupport
      hRold hRlive hcandidates hL hB hBaway
  refine ⟨Q, f, hH, hactive, ?_, hgroup, hBsupport, hout, hin, hmark, hselect,
    hbagmap, hmarkEq⟩
  let S' := old.trimInactiveSupports
  have hPactive : ∀ i ∈ I, choice i ⊆ old.active := by
    intro i hi y hy
    exact (highestTargets_reachable old r bin bit i y hy).2.2
  have hPbi (i : Fin n) (hi : i ∈ I) :
      (choice i).biUnion old.activeSupport =
        (choice i).biUnion old.support := by
    apply Finset.biUnion_congr rfl
    intro p hp
    exact old.activeSupport_eq p (hPactive i hi hp)
  apply final_support_conflict_degree S' Q I id choice src B C D Z N
  · simpa only [Finset.image_id] using hactive
  · intro i hi
    change Q.support i = groupSupport src choice old.activeSupport i
    rw [show groupSupport src choice old.activeSupport i =
      groupSupport src choice old.support i by
        simp [groupSupport, hPbi i hi]]
    rw [← hsupport]
    exact (hgroup i hi).1
  · intro b hb
    change Q.support b = old.activeSupport b
    rw [old.activeSupport_eq b (hliveold (hB hb))]
    rw [← hsupport]
    exact (hBsupport b hb).1
  · intro a b hab hdisj
    exact hC (old.supportConflict_of_activeSupport_overlap a b hab hdisj)
  · exact hsrc
  · intro i hi j hj hij
    change Disjoint (src i) ((choice j).biUnion old.activeSupport)
    rw [hPbi j hj]
    exact hcross i hi j hj hij
  · intro i hi b hb
    change Disjoint (src i) (old.activeSupport b)
    rw [old.activeSupport_eq b (hliveold (hB hb))]
    exact hsrcB i hi b hb
  · exact hdegree
  · exact hsize
  · exact hocc

end ryo.Planar.TargetChoice
end Unit152
section Unit154
-- ryo.ChoicePhysicalCoverage
open Finset SimpleGraph
open scoped Classical
namespace ryo.Planar.ChoiceFamily

open ryo.Planar.BagState

variable {n : ℕ} {G : SimpleGraph (Fin n)}

/-- Flattening the choice-fiber bag family counts exactly the source bags. -/
theorem fiber_bag_union_eq (R : Finset (Fin n))
    (choice : Fin n → Finset (Fin n)) (bag : Fin n → Finset (Fin n)) :
    (R.image (fun x => (fiber R choice x).biUnion bag)).biUnion id =
      R.biUnion bag := by
  classical
  ext v
  constructor
  · intro hv
    obtain ⟨B, hB, hvB⟩ := Finset.mem_biUnion.mp hv
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hB
    obtain ⟨p, hp, hvp⟩ := Finset.mem_biUnion.mp hvB
    exact Finset.mem_biUnion.mpr
      ⟨p, (Finset.mem_filter.mp hp).1, hvp⟩
  · intro hv
    obtain ⟨p, hp, hvp⟩ := Finset.mem_biUnion.mp hv
    exact Finset.mem_biUnion.mpr
      ⟨(fiber R choice p).biUnion bag,
        Finset.mem_image.mpr ⟨p, hp, rfl⟩,
        Finset.mem_biUnion.mpr
          ⟨p, Finset.mem_filter.mpr ⟨hp, rfl⟩, hvp⟩⟩

/-- Grouping by equal choices preserves the set of active original vertices. -/
theorem physicalBags_union_eq (S : State G) (R : Finset (Fin n))
    (choice : Fin n → Finset (Fin n)) (hR : R ⊆ S.active) :
    (physicalBags S R choice).biUnion id = S.active.biUnion S.bag := by
  classical
  unfold physicalBags
  rw [Finset.union_biUnion, Finset.image_biUnion,
    fiber_bag_union_eq]
  change (S.active \ R).biUnion S.bag ∪ R.biUnion S.bag = _
  rw [← Finset.union_biUnion, Finset.sdiff_union_of_subset hR]

/-- The actual merged state preserves the active vertex set, even if the
representative labels of merged groups depend on the ambient numbering. -/
theorem actual_active_union_eq (S M : State G) (R : Finset (Fin n))
    (choice : Fin n → Finset (Fin n)) (hR : R ⊆ S.active)
    (hphysical : M.active.image M.bag = physicalBags S R choice) :
    M.active.biUnion M.bag = S.active.biUnion S.bag := by
  classical
  calc
    M.active.biUnion M.bag = (M.active.image M.bag).biUnion id := by
      rw [Finset.image_biUnion]
      rfl
    _ = S.active.biUnion S.bag := by
      rw [hphysical]
      exact physicalBags_union_eq S R choice hR

end ryo.Planar.ChoiceFamily
end Unit154
section Unit155
-- ryo.TargetSixthMerge
open Finset SimpleGraph
open scoped Classical BigOperators
namespace ryo.Planar.TargetChoice
open ryo.Planar.BagState
open ryo.Planar.ChoiceFamily
open ryo.Planar.BagState.BagMassRigidity
open ryo.Planar.ExceptionalActualCenters
open ryo.TargetOverlapCount

theorem sixthPhysicalOutput_markComparable {n : ℕ}
    {G : SimpleGraph (Fin n)} (live M : State G)
    (R : Finset (Fin n)) (choice : Fin n → Finset (Fin n))
    (src : Fin n → Finset (Fin n)) (k' : ℕ)
    (h : SixthPhysicalOutput live M R choice src) :
    SixthPhysicalOutput live (M.markComparable k') R choice src := by
  simpa only [SixthPhysicalOutput, State.markComparable] using h

/-- The actual sixth-discard family can be merged simultaneously while
retaining a graph-order-independent support-conflict degree bound. -/
theorem preRound_sixth_merge_with_marks
    {n : ℕ} {G : SimpleGraph (Fin n)}
    (S : State G) (τ : ℝ) (hτ : 0 < τ)
    (k B T : ℕ) (s : Fin T) (hT : 0 < T) (hk : k < T)
    (J i D K : ℕ) (hi : i < J) (bit : ℕ → Bool)
    (L : SimpleGraph (Fin n))
    (hD : ∀ x, S.supportConflict.degree x ≤ D)
    (hcompare : ∀ x y, S.supportConflict.Adj x y →
      S.mass x ≤ S.mass y * 2 ^ k)
    (hK : (2 ^ k : ℝ) ≤ (K : ℝ) * τ)
    (ρ : ℝ) (hρ : 0 < ρ) (t : ℕ)
    (ht :
      let a := 3 * 2 ^ (2 * (D + 1)) * (3 * (D + 1))
      let F := 2 ^ (2 * a + (3 * (D + 1)) * (D + 1))
      ((2 ^ T * F : ℕ) : ℝ) ≤ ρ * (t : ℝ))
    (hL :
      let Q := S.preRound τ k B T s
      let P := Q.discard ((Finset.range (scaleCount Q)).biUnion
        (centers Q (5 ^ J) (2 ^ k) B))
      let Z := P.discard (unstableCenters Q P i)
      let bin : Fin n → ℕ := fun z => (Nat.log2 (S.mass z) + s.val) / T
      let R₀ := eligibleZeroSources Q Z (5 ^ i) bin bit
      let choice := highestTargets Q (5 ^ i) bin bit
      let a := 3 * 2 ^ (2 * (D + 1)) * (3 * (D + 1))
      let F := 2 ^ (2 * a + (3 * (D + 1)) * (D + 1))
      let small := smallSources Q R₀ choice ρ F
      let live := Z.discard small
      L ≤ quotient live.H live.active live.bag) :
    let Q := S.preRound τ k B T s
    let P := Q.discard ((Finset.range (scaleCount Q)).biUnion
      (centers Q (5 ^ J) (2 ^ k) B))
    let Z := P.discard (unstableCenters Q P i)
    let bin : Fin n → ℕ := fun z => (Nat.log2 (S.mass z) + s.val) / T
    let R₀ := eligibleZeroSources Q Z (5 ^ i) bin bit
    let choice := highestTargets Q (5 ^ i) bin bit
    let a := 3 * 2 ^ (2 * (D + 1)) * (3 * (D + 1))
    let F := 2 ^ (2 * a + (3 * (D + 1)) * (D + 1))
    let small := smallSources Q R₀ choice ρ F
    let R := R₀ \ small
    let live := Z.discard small
    let I := indices R choice
    let U := others R choice
    let src := fun x => (insert x (U x)).biUnion
      (ryo.StableCorridors.corridor Q.auxiliary Q.support (5 ^ i))
    let N := t * ((2 ^ k) ^ (5 ^ i) * K *
      ryo.TargetCapacity.ballCapacity (D + K) (5 ^ i))
    ∃ (M : State G) (f : Fin n → Fin n),
      M.H = live.H ∧
      M.active = I ∪ (live.active \ R) ∧
      (∀ x, M.supportConflict.degree x ≤
        max ((3 * (D + 1)) * (D + K + 1) * (N + 1))
          ((D + K + 1) * N + (D + K))) ∧
      (∀ x ∈ I,
        M.support x = groupSupport src choice live.support x ∧
        M.mass x = live.mass x + ∑ y ∈ U x, live.mass y) ∧
      (∀ b ∈ live.active \ R,
        M.support b = live.support b ∧ M.mass b = live.mass b) ∧
      (∀ p, p ∉ R → f p = p) ∧
      (∀ x ∈ I, ∀ p ∈ insert x (U x), f p = x) ∧
      (∀ p q, live.marked.Adj p q → f p ≠ f q →
        M.marked.Adj (f p) (f q)) ∧
      (∀ p q, L.Adj p q → f p ≠ f q →
        M.marked.Adj (f p) (f q)) ∧
      (∀ p ∈ live.active, f p ∈ M.active ∧ live.bag p ⊆ M.bag (f p)) ∧
      (∀ x ∈ I, M.bag x = live.bag x ∪ (U x).biUnion live.bag) ∧
      (∀ b ∈ live.active \ R, M.bag b = live.bag b) ∧
      M.active.image M.bag = physicalBags live R choice ∧
      M.active.biUnion M.bag = live.active.biUnion live.bag ∧
      M.marked = ryo.Planar.BagState.MarkedPushforward.pushMarked
        (live.marked ⊔ L) f := by
  classical
  let Q := S.preRound τ k B T s
  let P := Q.discard ((Finset.range (scaleCount Q)).biUnion
    (centers Q (5 ^ J) (2 ^ k) B))
  let Z := P.discard (unstableCenters Q P i)
  let bin : Fin n → ℕ := fun z => (Nat.log2 (S.mass z) + s.val) / T
  let R₀ := eligibleZeroSources Q Z (5 ^ i) bin bit
  let choice := highestTargets Q (5 ^ i) bin bit
  let a := 3 * 2 ^ (2 * (D + 1)) * (3 * (D + 1))
  let F := 2 ^ (2 * a + (3 * (D + 1)) * (D + 1))
  let small := smallSources Q R₀ choice ρ F
  let R := R₀ \ small
  let live := Z.discard small
  let I := indices R choice
  let U := others R choice
  let src := fun x => (insert x (U x)).biUnion
    (ryo.StableCorridors.corridor Q.auxiliary Q.support (5 ^ i))
  let N := t * ((2 ^ k) ^ (5 ^ i) * K *
    ryo.TargetCapacity.ballCapacity (D + K) (5 ^ i))
  dsimp only at hL ⊢
  have hRZ : R ⊆ Z.active := by
    intro x hx
    exact (Finset.mem_filter.mp (Finset.mem_sdiff.mp hx).1).1
  have hRQ : R ⊆ Q.active := by
    intro x hx
    have hxP : x ∈ P.active := (Finset.mem_sdiff.mp (hRZ hx)).1
    exact (Finset.mem_sdiff.mp hxP).1
  have hRlive : R ⊆ live.active := by
    intro x hx
    exact Finset.mem_sdiff.mpr ⟨hRZ hx, (Finset.mem_sdiff.mp hx).2⟩
  have hliveQ : live.active ⊆ Q.active := by
    intro x hx
    have hxZ : x ∈ Z.active := (Finset.mem_sdiff.mp hx).1
    have hxP : x ∈ P.active := (Finset.mem_sdiff.mp hxZ).1
    exact (Finset.mem_sdiff.mp hxP).1
  have hnonempty : ∀ x ∈ R,
      (candidates Q (5 ^ i) bin bit x).Nonempty := by
    intro x hx
    exact (Finset.mem_filter.mp (Finset.mem_sdiff.mp hx).1).2.2
  have hsep := preRound_sixth_group_separations S τ k B T s
    hT hk hcompare J i bit ρ F
  have hsrcB := preRound_sixth_group_unmerged_disjoint S τ k B T s
    hT hk hcompare J i bit ρ F
  have hdeg : ∀ x, Q.auxiliary.degree x ≤ D + K :=
    S.preRound_auxiliary_degree_le τ hτ k B T s D K hD hK
  have hsize : ∀ x ∈ I, (choice x).card ≤ 3 * (D + 1) := by
    intro x hx
    have hxR : x ∈ R := (indexed_fibers R choice).1 x hx |>.1
    have hxP : x ∈ P.active := (Finset.mem_sdiff.mp (hRZ hxR)).1
    have hrJ : 5 ^ i ≤ 5 ^ J :=
      pow_le_pow_right₀ (by omega) (Nat.le_of_lt hi)
    have hDQ : ∀ z, Q.supportConflict.degree z ≤ D :=
      S.preRound_conflict_degree_le τ k B T s D hD
    have hlocal : ∀ z y, Q.auxiliary.Adj z y →
        Q.mass z ≤ 2 ^ k * Q.mass y :=
      S.preRound_auxiliary_mass_comparison τ k B T s hcompare
    have hheavy : ∀ z y, upward Q z y → B * Q.mass z ≤ Q.mass y := by
      intro z y hzy
      have h := S.preRound_unmarked_heavy τ k B T s hzy.1 hzy.2.1
      have hle : Q.mass z ≤ Q.mass y := Nat.le_of_lt hzy.2.2
      have hz : Q.mass z = S.mass z := rfl
      have hy : Q.mass y = S.mass y := rfl
      rw [← hz, ← hy] at h
      rw [min_eq_left hle, max_eq_right hle] at h
      exact h
    exact highestTargets_card_le_after_exception Q J (2 ^ k) B D
      (5 ^ i) hrJ Nat.one_le_two_pow hDQ hlocal hheavy bin bit x hxP
  have hocc : ∀ b, (groupsAt I choice b).card ≤ N := by
    intro b
    by_cases hb : b ∈ Q.active
    · exact preRound_sixth_retained_occupancy S τ hτ k B T s hT
        J i D K bit hD hcompare hK ρ hρ t ht b hb
    · have he : groupsAt I choice b = ∅ := by
        ext x
        constructor
        · intro hx
          have hbx : b ∈ choice x := (Finset.mem_filter.mp hx).2
          exact False.elim (hb (highestTargets_reachable Q (5 ^ i) bin bit x b hbx).2.2)
        · intro hx
          simp at hx
      simp [he]
  have hC : Q.supportConflict ≤ Q.auxiliary := by
    intro x y hxy
    exact Or.inl hxy
  obtain ⟨M, f, hH, hactive, hD, hgroup, hB, hout, hin, hmark, hnew, hbagmap, hmarkEq⟩ :=
    group_by_highest_targets_with_conflict_degree Q live (5 ^ i)
    bin bit R L Q.auxiliary rfl hRQ hRlive hliveQ hnonempty
    hL hC (D + K) (3 * (D + 1)) N hdeg hsep.1
    (fun p hp q hq _ => hsep.2 p hp q hq) hsrcB hsize hocc
  have hExact := exact_bags_of_family_mass live M R I U f hRlive
    (fun x hx => ⟨(indexed_fibers R choice).1 x hx |>.1,
      (indexed_fibers R choice).1 x hx |>.2.2⟩)
    (fun x hx p hp => ((indexed_fibers R choice).2.1 x hx p
      (Finset.mem_insert_of_mem hp)).1)
    hin (fun p hp => (hbagmap p hp).2)
    (fun x hx => (hgroup x hx).2)
    (fun b hb => (hB b hb).2) hout
  have hPhysical : M.active.image M.bag = physicalBags live R choice :=
    physicalBags_eq_actual live M R choice hactive hExact.1 hExact.2
  have hVertices : M.active.biUnion M.bag =
      live.active.biUnion live.bag :=
    actual_active_union_eq live M R choice hRlive hPhysical
  exact ⟨M, f, hH, hactive, hD, hgroup, hB, hout, hin, hmark, hnew,
    hbagmap, hExact.1, hExact.2, hPhysical, hVertices, hmarkEq⟩

end ryo.Planar.TargetChoice
end Unit155
section Unit174
-- ryo.TargetSelectedLiveEdges
open Finset SimpleGraph
open scoped Classical BigOperators
namespace ryo.Planar.TargetChoice
open ryo.Planar.BagState
open ryo.Planar.ChoiceFamily

/-- A selected source and an unselected target cannot become one label
under the canonical simultaneous equal-choice merge. -/
theorem selected_source_target_noninternal
    {n : ℕ} (R : Finset (Fin n)) (choice : Fin n → Finset (Fin n))
    (f : Fin n → Fin n)
    (hout : ∀ p, p ∉ R → f p = p)
    (hin : ∀ i ∈ indices R choice,
      ∀ p ∈ insert i (others R choice i), f p = i)
    (p q : Fin n) (hp : p ∈ R) (hq : q ∉ R) :
    f p ≠ f q := by
  have hdata := indexed_fibers R choice
  obtain ⟨hrep, _, _, hunion⟩ := hdata
  have hpU : p ∈ (indices R choice).biUnion
      (fun i => insert i (others R choice i)) := by
    rw [← hunion]
    exact hp
  obtain ⟨i, hi, hpi⟩ := Finset.mem_biUnion.mp hpU
  have hfi : f p = i := hin i hi p hpi
  have hqi : f q = q := hout q hq
  rw [hfi, hqi]
  exact fun heq => hq (heq ▸ (hrep i hi).1)

/-- Exactly the chosen source-target links that still exist in the live
quotient, with both orientations supplied by symmetry. -/
def selectedLiveEdges {n : ℕ} {G : SimpleGraph (Fin n)}
    (live : State G) (R : Finset (Fin n))
    (choice : Fin n → Finset (Fin n)) : SimpleGraph (Fin n) where
  Adj p q := (quotient live.H live.active live.bag).Adj p q ∧
    ((p ∈ R ∧ q ∈ choice p) ∨ (q ∈ R ∧ p ∈ choice q))
  symm := ⟨by
    intro p q hpq
    exact ⟨hpq.1.symm, hpq.2.symm⟩⟩
  loopless := ⟨by
    intro p hpp
    exact ((quotient live.H live.active live.bag).ne_of_adj hpp.1) rfl⟩

theorem selectedLiveEdges_le {n : ℕ} {G : SimpleGraph (Fin n)}
    (live : State G) (R : Finset (Fin n))
    (choice : Fin n → Finset (Fin n)) :
    selectedLiveEdges live R choice ≤ quotient live.H live.active live.bag := by
  intro p q hpq
  exact hpq.1

theorem selectedLiveEdges_of {n : ℕ} {G : SimpleGraph (Fin n)}
    (live : State G) (R : Finset (Fin n))
    (choice : Fin n → Finset (Fin n))
    (p q : Fin n) (hpq : (quotient live.H live.active live.bag).Adj p q)
    (hp : p ∈ R) (hq : q ∈ choice p) :
    (selectedLiveEdges live R choice).Adj p q := by
  exact ⟨hpq, Or.inl ⟨hp, hq⟩⟩

/-- A selected live edge from a merged source to a target outside the source
family is actually marked in the merged state. -/
theorem selected_live_edge_marked
    {n : ℕ} {G : SimpleGraph (Fin n)}
    (live M : State G) (R : Finset (Fin n))
    (choice : Fin n → Finset (Fin n)) (f : Fin n → Fin n)
    (hout : ∀ p, p ∉ R → f p = p)
    (hin : ∀ i ∈ indices R choice,
      ∀ p ∈ insert i (others R choice i), f p = i)
    (hmark : ∀ p q,
      (selectedLiveEdges live R choice).Adj p q →
      f p ≠ f q → M.marked.Adj (f p) (f q))
    (p q : Fin n) (hp : p ∈ R) (hq : q ∉ R)
    (hpq : (quotient live.H live.active live.bag).Adj p q)
    (hchoice : q ∈ choice p) :
    M.marked.Adj (f p) q := by
  have hne := selected_source_target_noninternal R choice f hout hin p q hp hq
  have hm := hmark p q (selectedLiveEdges_of live R choice p q hpq hp hchoice) hne
  simpa only [hout q hq] using hm

end ryo.Planar.TargetChoice
end Unit174
section Unit199
-- ryo.TargetBitProgress
open Finset SimpleGraph
open scoped Classical BigOperators
namespace ryo.Planar.TargetChoice
open ryo.Planar.BagState
open ryo.Planar.ExceptionalActualCenters

/-- A visible target is selected whenever its bit is one and every other
visible one-bit target lies in the same logarithmic bin. This is the
pointwise deterministic part of the round-progress event. -/
theorem highestTargets_contains_of_unique_on_bit_bin
    {n : ℕ} {G : SimpleGraph (Fin n)}
    (Q : State G) (r : ℕ) (bin : Fin n → ℕ) (bit : ℕ → Bool)
    (x y : Fin n)
    (hy : y ∈ ryo.StableTargets.targets Q.auxiliary (upward Q) r x)
    (hbit : bit (bin y) = true)
    (hunique : ∀ z ∈ ryo.StableTargets.targets Q.auxiliary
      (upward Q) r x, bit (bin z) = true → bin z = bin y) :
    y ∈ highestTargets Q r bin bit x := by
  classical
  let A := candidates Q r bin bit x
  have hyA : y ∈ A := by
    simp only [A, candidates, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨hy, hbit⟩
  have hA : A.Nonempty := ⟨y, hyA⟩
  have hsame : ∀ z ∈ A, bin z = bin y := by
    intro z hz
    have hz' : z ∈ ryo.StableTargets.targets Q.auxiliary
        (upward Q) r x ∧ bit (bin z) = true := by
      simpa only [A, candidates, Finset.mem_filter, Finset.mem_univ, true_and] using hz
    exact hunique z hz'.1 hz'.2
  have himage : A.image bin = {bin y} := by
    ext z
    constructor
    · intro hz
      obtain ⟨w, hw, hwz⟩ := Finset.mem_image.mp hz
      simpa [← hwz, hsame w hw]
    · intro hz
      have hzy : z = bin y := by simpa using hz
      subst z
      exact Finset.mem_image.mpr ⟨y, hyA, rfl⟩
  have hyFilter : y ∈ A.filter
      (fun z => bin z = (A.image bin).max' (hA.image bin)) :=
    Finset.mem_filter.mpr ⟨hyA, by simpa [himage]⟩
  simpa [highestTargets, A, hA] using hyFilter

end ryo.Planar.TargetChoice

namespace ryo.Planar.TargetChoice
open Finset
open scoped Classical

/-- Among uniform bit subsets of a finite bin universe, the event that one
specified target bin is on while its other represented target bins and a
distinct source bin are off has probability at least `2^(-(k+1))` when at
most `k` target bins are represented. -/
theorem unique_target_bin_bit_fraction
    {W : Type*} [Fintype W] [DecidableEq W]
    (I : Finset W) (source target : W)
    (hneq : source ≠ target) (htarget : target ∈ I)
    (k : ℕ) (hcard : I.card ≤ k) :
    2 ^ Fintype.card W ≤ 2 ^ (k + 1) *
      ((Finset.univ.powerset).filter (fun bits : Finset W =>
        source ∉ bits ∧ target ∈ bits ∧
        ∀ z ∈ I, z ≠ target → z ∉ bits)).card := by
  classical
  let J := insert source (I.erase target)
  have hdisj : Disjoint ({target} : Finset W) J := by
    apply Finset.disjoint_left.mpr
    intro z hz hzJ
    have hzt : z = target := by simpa using hz
    subst z
    rcases Finset.mem_insert.mp hzJ with hs | hrest
    · exact hneq hs.symm
    · exact (Finset.mem_erase.mp hrest).1 rfl
  have hJcard : J.card ≤ I.card := by
    have hpos : 0 < I.card := Finset.card_pos.mpr ⟨target, htarget⟩
    by_cases hs : source ∈ I.erase target
    · simp [J, hs, Finset.card_erase_of_mem htarget]
    · simp [J, hs, Finset.card_erase_of_mem htarget]
      exact ⟨target, htarget⟩
  have hbound : ({target} : Finset W).card + J.card ≤ k + 1 := by
    simp only [Finset.card_singleton]
    omega
  have hcount := ryo.SamplingCount.sample_count_fraction
    ({target} : Finset W) J hdisj (k + 1) hbound
  have hsub :
      (Finset.univ.powerset).filter
        (fun bits => ({target} : Finset W) ⊆ bits ∧ Disjoint bits J) ⊆
      (Finset.univ.powerset).filter (fun bits : Finset W =>
        source ∉ bits ∧ target ∈ bits ∧
        ∀ z ∈ I, z ≠ target → z ∉ bits) := by
    intro bits hbits
    obtain ⟨hpow, hI, hdis⟩ := Finset.mem_filter.mp hbits
    apply Finset.mem_filter.mpr
    refine ⟨hpow, ?_, hI (by simp), ?_⟩
    · intro hsb
      exact (Finset.disjoint_left.mp hdis) hsb
        (Finset.mem_insert_self _ _)
    · intro z hzI hzt
      intro hzb
      exact (Finset.disjoint_left.mp hdis) hzb
        (Finset.mem_insert_of_mem
          (Finset.mem_erase.mpr ⟨hzt, hzI⟩))
  exact hcount.trans
    (Nat.mul_le_mul_left _ (Finset.card_le_card hsub))

end ryo.Planar.TargetChoice

namespace ryo.Planar.TargetChoice

end ryo.Planar.TargetChoice

namespace ryo.Planar.TargetChoice

/-- A heavy link seen from an auxiliary-ball center crosses a logarithmic bin
provided the gap beats both the ball mass variation and one bin width. -/
theorem heavy_reachable_target_bin_ne
    (center witness target s T B C : ℕ)
    (hcenter : 0 < center) (hT : 0 < T)
    (hlocal : center ≤ C * witness)
    (hheavy : B * witness ≤ target)
    (hstrong : 2 ^ T * C < B) :
    (Nat.log2 center + s) / T ≠
      (Nat.log2 target + s) / T := by
  intro hsame
  have hbin := mass_le_pow_bin_width target center s T hcenter hT hsame.symm
  have hwitness : 0 < witness := by
    have hC : 0 < C := by
      by_contra hnot
      have hzero : C = 0 := by omega
      simp [hzero] at hlocal
      omega
    by_contra hnot
    have hzero : witness = 0 := by omega
    simp [hzero] at hlocal
    omega
  have hmul : 2 ^ T * center ≤ (2 ^ T * C) * witness := by
    have h := Nat.mul_le_mul_left (2 ^ T) hlocal
    simpa [mul_assoc] using h
  have hstrict : (2 ^ T * C) * witness < B * witness :=
    Nat.mul_lt_mul_of_pos_right hstrong hwitness
  omega

end ryo.Planar.TargetChoice
end Unit199
section Unit200
-- ryo.TargetBitProgressActual
open Finset SimpleGraph
open scoped Classical BigOperators
namespace ryo.Planar.TargetChoice
open ryo.Planar.BagState
open ryo.Planar.ExceptionalActualCenters

/-- An actual upward target in the pre-round state lies in a bin distinct
from its surviving auxiliary-ball center when the strengthened gap holds. -/
theorem preRound_visible_target_bin_ne {n : ℕ} {G : SimpleGraph (Fin n)}
    (S : State G) (τ : ℝ) (k B T : ℕ) (s : Fin T) (r : ℕ)
    (hT : 0 < T)
    (hcompare : ∀ x y, S.supportConflict.Adj x y →
      S.mass x ≤ S.mass y * 2 ^ k)
    (hstrong : 2 ^ T * (2 ^ k) ^ r < B)
    (x y : Fin n)
    (hx : x ∈ (S.preRound τ k B T s).active)
    (hy : y ∈ ryo.StableTargets.targets
      (S.preRound τ k B T s).auxiliary
      (upward (S.preRound τ k B T s)) r x) :
    (Nat.log2 (S.mass x) + s.val) / T ≠
      (Nat.log2 (S.mass y) + s.val) / T := by
  let Q := S.preRound τ k B T s
  obtain ⟨z, hroute, hzy⟩ := hy
  have hlocal : ∀ u v, Q.auxiliary.Adj u v →
      Q.mass u ≤ 2 ^ k * Q.mass v :=
    S.preRound_auxiliary_mass_comparison τ k B T s hcompare
  have hpath : Q.mass x ≤ (2 ^ k) ^ r * Q.mass z :=
    ryo.TargetCapacity.mass_growth_of_within Q.auxiliary Q.mass
      (2 ^ k) r Nat.one_le_two_pow hlocal x z hroute
  have hheavy : B * Q.mass z ≤ Q.mass y := by
    have h := S.preRound_unmarked_heavy τ k B T s hzy.1 hzy.2.1
    have hle : Q.mass z ≤ Q.mass y := Nat.le_of_lt hzy.2.2
    have hz : Q.mass z = S.mass z := rfl
    have hy' : Q.mass y = S.mass y := rfl
    rw [← hz, ← hy'] at h
    rw [min_eq_left hle, max_eq_right hle] at h
    exact h
  have hpos : 0 < Q.mass x := active_mass_pos Q hx
  have hne := heavy_reachable_target_bin_ne
    (Q.mass x) (Q.mass z) (Q.mass y) s.val T B ((2 ^ k) ^ r)
    hpos hT hpath hheavy hstrong
  exact hne

end ryo.Planar.TargetChoice
end Unit200
section Unit202
-- ryo.TargetFiniteBitUniverse
open Finset
open scoped Classical
namespace ryo.Planar.TargetChoice

theorem finite_bin_event_fraction (U I : Finset ℕ) (src tgt : ℕ)
    (hI : I ⊆ U) (hsrc : src ∈ U) (htgt : tgt ∈ I)
    (hneq : src ≠ tgt) (k : ℕ) (hcard : I.card ≤ k) :
    let W := {b : ℕ // b ∈ U}
    let IW : Finset W := I.attach.image
      (fun b : {z : ℕ // z ∈ I} => (⟨b.val, hI b.property⟩ : W))
    let srcW : W := ⟨src, hsrc⟩
    let tgtW : W := ⟨tgt, hI htgt⟩
    2 ^ U.card ≤ 2 ^ (k + 1) *
      ((Finset.univ.powerset).filter (fun bits : Finset W =>
        srcW ∉ bits ∧ tgtW ∈ bits ∧
        ∀ b ∈ IW, b ≠ tgtW → b ∉ bits)).card := by
  classical
  let W := {b : ℕ // b ∈ U}
  let IW : Finset W := I.attach.image
    (fun b : {z : ℕ // z ∈ I} => (⟨b.val, hI b.property⟩ : W))
  let srcW : W := ⟨src, hsrc⟩
  let tgtW : W := ⟨tgt, hI htgt⟩
  dsimp only
  have hcardW : Fintype.card W = U.card := by simp [W]
  have hsrcneq : srcW ≠ tgtW := by
    intro heq
    exact hneq (congrArg Subtype.val heq)
  have htgtW : tgtW ∈ IW := by
    apply Finset.mem_image.mpr
    exact ⟨⟨tgt, htgt⟩, Finset.mem_attach I ⟨tgt, htgt⟩, rfl⟩
  have hIW : IW.card ≤ k :=
    (Finset.card_image_le).trans (by simpa [IW] using hcard)
  simpa only [hcardW] using
    unique_target_bin_bit_fraction IW srcW tgtW hsrcneq htgtW k hIW

end ryo.Planar.TargetChoice
end Unit202
section Unit203
-- ryo.TargetBitFunction
open Finset
open scoped Classical
namespace ryo.Planar.TargetChoice

theorem finite_bin_event_good_bits (U I : Finset ℕ) (src tgt : ℕ)
    (hI : I ⊆ U) (hsrc : src ∈ U) (htgt : tgt ∈ I)
    (bits : Finset {b : ℕ // b ∈ U})
    (hevent :
      let W := {b : ℕ // b ∈ U}
      let IW : Finset W := I.attach.image
        (fun b : {z : ℕ // z ∈ I} => (⟨b.val, hI b.property⟩ : W))
      let srcW : W := ⟨src, hsrc⟩
      let tgtW : W := ⟨tgt, hI htgt⟩
      srcW ∉ bits ∧ tgtW ∈ bits ∧
        ∀ b ∈ IW, b ≠ tgtW → b ∉ bits) :
    finiteBinBits U bits src = false ∧
      finiteBinBits U bits tgt = true ∧
      ∀ z ∈ I, finiteBinBits U bits z = true → z = tgt := by
  classical
  let W := {b : ℕ // b ∈ U}
  let IW : Finset W := I.attach.image
    (fun b : {z : ℕ // z ∈ I} => (⟨b.val, hI b.property⟩ : W))
  let srcW : W := ⟨src, hsrc⟩
  let tgtW : W := ⟨tgt, hI htgt⟩
  dsimp only at hevent
  obtain ⟨hsrcOff, htgtOn, hothersOff⟩ := hevent
  refine ⟨?_, ?_, ?_⟩
  · simpa [finiteBinBits, hsrc, srcW] using hsrcOff
  · simpa [finiteBinBits, hI htgt, tgtW] using htgtOn
  · intro z hz hzon
    have hzU := hI hz
    have hzW : (⟨z, hzU⟩ : W) ∈ IW := by
      apply Finset.mem_image.mpr
      exact ⟨⟨z, hz⟩, Finset.mem_attach I ⟨z, hz⟩, rfl⟩
    have hzOn : (⟨z, hzU⟩ : W) ∈ bits := by
      simpa [finiteBinBits, hzU] using hzon
    by_contra hne
    have hzNe : (⟨z, hzU⟩ : W) ≠ tgtW := by
      intro heq
      exact hne (congrArg Subtype.val heq)
    exact (hothersOff _ hzW hzNe) hzOn

end ryo.Planar.TargetChoice
end Unit203
section Unit206
-- ryo.TargetGroupMassUpper
open Finset SimpleGraph
open scoped Classical BigOperators
namespace ryo.Planar.TargetChoice
open ryo.Planar.BagState
open ryo.Planar.ChoiceFamily

/-- Every complete equal-choice source group has mass bounded by each of its
selected targets, at the actual pre-round snapshot. No small-group threshold
is needed for this direction of the comparison. -/
theorem preRound_choice_fiber_mass_upper
    {n : ℕ} {G : SimpleGraph (Fin n)}
    (S : State G) (τ : ℝ) (hτ : 0 < τ)
    (k B T : ℕ) (s : Fin T)
    (r D K : ℕ) (bin : Fin n → ℕ) (bit : ℕ → Bool)
    (R : Finset (Fin n))
    (hD : ∀ x, S.supportConflict.degree x ≤ D)
    (hcompare : ∀ x y, S.supportConflict.Adj x y →
      S.mass x ≤ S.mass y * 2 ^ k)
    (hK : (2 ^ k : ℝ) ≤ (K : ℝ) * τ) :
    let Q := S.preRound τ k B T s
    let choice := highestTargets Q r bin bit
    let I := indices R choice
    let U := others R choice
    ∀ x ∈ I, ∀ b ∈ choice x,
      (∑ z ∈ insert x (U x), Q.mass z) ≤
        ((2 ^ k) ^ r * K *
          ryo.TargetCapacity.ballCapacity (D + K) r) * Q.mass b := by
  classical
  let Q := S.preRound τ k B T s
  let choice := highestTargets Q r bin bit
  let I := indices R choice
  let U := others R choice
  dsimp only
  obtain ⟨_, hcarrier, _, _⟩ := indexed_fibers R choice
  intro x hx b hb
  have hbactive : b ∈ Q.active :=
    (highestTargets_reachable Q r bin bit x b hb).2.2
  have hchoice : ∀ z ∈ insert x (U x), b ∈ choice z := by
    intro z hz
    rw [(hcarrier x hx z hz).2]
    exact hb
  obtain ⟨witness, hw⟩ := preRound_selected_target_witnesses
    S τ k B T s r bin bit (insert x (U x)) b hbactive hchoice
  have hdeg : ∀ z, Q.auxiliary.degree z ≤ D + K :=
    S.preRound_auxiliary_degree_le τ hτ k B T s D K hD hK
  have hlocal : ∀ z y, Q.auxiliary.Adj z y →
      Q.mass z ≤ (2 ^ k) * Q.mass y :=
    S.preRound_auxiliary_mass_comparison τ k B T s hcompare
  have hcover : (1 : ℝ) ≤ (K : ℝ) * τ := by
    exact le_trans (by exact_mod_cast (Nat.one_le_two_pow)) hK
  exact Q.target_capacity_of_degree_comparison_and_real_heavy
    b hbactive (insert x (U x)) witness Q.auxiliary r (2 ^ k) K
    (D + K) τ (Nat.one_le_two_pow) hcover hdeg hlocal
    (fun z hz => (hw z hz).1) (fun z hz => (hw z hz).2)

/-- Surviving non-small fibers and their actual targets have two-sided mass
comparison in the pre-round snapshot. The upper side is a capacity charge,
while the lower side is the explicit small-group threshold. -/
theorem preRound_nonSmall_fiber_target_comparison
    {n : ℕ} {G : SimpleGraph (Fin n)}
    (S : State G) (τ : ℝ) (hτ : 0 < τ)
    (k B T : ℕ) (s : Fin T) (hT : 0 < T)
    (r D K : ℕ) (bit : ℕ → Bool) (R₀ : Finset (Fin n))
    (hD : ∀ x, S.supportConflict.degree x ≤ D)
    (hcompare : ∀ x y, S.supportConflict.Adj x y →
      S.mass x ≤ S.mass y * 2 ^ k)
    (hK : (2 ^ k : ℝ) ≤ (K : ℝ) * τ)
    (ρ : ℝ) (hρ : 0 < ρ) (F t : ℕ) (hF : 0 < F)
    (ht : ((2 ^ T * F : ℕ) : ℝ) ≤ ρ * (t : ℝ)) :
    let Q := S.preRound τ k B T s
    let bin : Fin n → ℕ := fun z => (Nat.log2 (S.mass z) + s.val) / T
    let choice := highestTargets Q r bin bit
    let R := R₀ \ smallSources Q R₀ choice ρ F
    let I := indices R choice
    let U := others R choice
    ∀ x ∈ I, ∀ b ∈ choice x,
      Q.mass b ≤ t * (∑ z ∈ insert x (U x), Q.mass z) ∧
      (∑ z ∈ insert x (U x), Q.mass z) ≤
        ((2 ^ k) ^ r * K *
          ryo.TargetCapacity.ballCapacity (D + K) r) * Q.mass b := by
  classical
  let Q := S.preRound τ k B T s
  let bin : Fin n → ℕ := fun z => (Nat.log2 (S.mass z) + s.val) / T
  let choice := highestTargets Q r bin bit
  let R := R₀ \ smallSources Q R₀ choice ρ F
  let I := indices R choice
  let U := others R choice
  dsimp only
  intro x hx b hb
  have hPactive : choice x ⊆ Q.active := by
    intro z hz
    exact (highestTargets_reachable Q r bin bit x z hz).2.2
  have hlarge := nonSmall_indexed_fiber_large Q R₀ choice ρ F x hx
  constructor
  · apply large_choice_target_mass_le Q (choice x) ⟨b, hb⟩
      hPactive bin s.val T hT
      (by intro z hz; rfl)
      (by
        intro z hz y hy
        exact highestTargets_same_bin Q r bin bit x z y hz hy)
      (insert x (U x)) ρ hρ F t hF hlarge ht b hb
  · exact preRound_choice_fiber_mass_upper S τ hτ k B T s r D K
      bin bit R hD hcompare hK x hx b hb

end ryo.Planar.TargetChoice
end Unit206
section Unit207
-- ryo.MarkedChoiceStability
open SimpleGraph
namespace ryo.Planar.TargetChoice
open ryo.Planar.BagState
open ryo.Planar.ExceptionalActualCenters

/-- Stable endpoints of any auxiliary edge choose the same highest targets. -/
theorem highestTargets_eq_of_stable_auxiliary_adj
    {n : ℕ} {G : SimpleGraph (Fin n)} (Q : State G)
    (r : ℕ) (hr : 1 ≤ r) (bin : Fin n → ℕ) (bit : ℕ → Bool)
    (x y : Fin n) (hxy : Q.auxiliary.Adj x y)
    (hx : ryo.StableTargets.targets Q.auxiliary (upward Q) r x =
      ryo.StableTargets.targets Q.auxiliary (upward Q) (5 * r) x)
    (hy : ryo.StableTargets.targets Q.auxiliary (upward Q) r y =
      ryo.StableTargets.targets Q.auxiliary (upward Q) (5 * r) y) :
    highestTargets Q r bin bit x = highestTargets Q r bin bit y := by
  have hd : ryo.StableTargets.within Q.auxiliary (2 * r + 1) x y :=
    ryo.StableTargets.within_mono
      (ryo.StableTargets.within_adj hxy) (by omega)
  exact highestTargets_eq_of_target_eq Q r bin bit x y
    (ryo.StableTargets.stable_targets_eq Q.auxiliary (upward Q)
      r hr x y hd hx hy)

/-- Marked pre-round endpoints receive the same bit of the shifted mass bin. -/
theorem preRound_marked_same_bit
    {n : ℕ} {G : SimpleGraph (Fin n)} (S : State G)
    (τ : ℝ) (k B T : ℕ) (s : Fin T) (hT : 0 < T) (hk : k < T)
    (hcompare : ∀ x y, S.supportConflict.Adj x y →
      S.mass x ≤ S.mass y * 2 ^ k)
    (bit : ℕ → Bool) {x y : Fin n}
    (hmark : (S.preRound τ k B T s).marked.Adj x y) :
    bit ((Nat.log2 (S.mass x) + s.val) / T) =
      bit ((Nat.log2 (S.mass y) + s.val) / T) := by
  congr 1
  apply S.preRound_auxiliary_same_bin τ k B T s hT hk hcompare
  exact Or.inr hmark

/-- Two retained ends of an old mark have the same selected targets after
exceptional and instability discards, using the frozen pre-round state. -/
theorem highestTargets_eq_of_surviving_marked_edge
    {n : ℕ} {G : SimpleGraph (Fin n)} (Q : State G)
    (E : Finset (Fin n)) (i : ℕ)
    (bin : Fin n → ℕ) (bit : ℕ → Bool)
    (x y : Fin n)
    (hmark : ((Q.discard E).discard
      (unstableCenters Q (Q.discard E) i)).marked.Adj x y) :
    highestTargets Q (5 ^ i) bin bit x =
      highestTargets Q (5 ^ i) bin bit y := by
  classical
  let P := Q.discard E
  let Z := P.discard (unstableCenters Q P i)
  have hmP : P.marked.Adj x y :=
    ((P.discard_marked_iff (unstableCenters Q P i) x y).mp hmark).1
  have hmQ : Q.marked.Adj x y :=
    ((Q.discard_marked_iff E x y).mp hmP).1
  have haux : Q.auxiliary.Adj x y := Or.inr hmQ
  have hx : x ∈ Z.active := (Z.marks hmark).2.1
  have hy : y ∈ Z.active := (Z.marks hmark).2.2.1
  have hstable (z : Fin n) (hz : z ∈ Z.active) :
      ryo.StableTargets.targets Q.auxiliary (upward Q) (5 ^ i) z =
      ryo.StableTargets.targets Q.auxiliary (upward Q) (5 * (5 ^ i)) z := by
    have hp : z ∈ P.active := (Finset.mem_sdiff.mp hz).1
    have hn : z ∉ unstableCenters Q P i := (Finset.mem_sdiff.mp hz).2
    have heq :
        ryo.StableScaleCount.targetsAt Q.auxiliary (upward Q) (5 ^ i) z =
        ryo.StableScaleCount.targetsAt Q.auxiliary (upward Q) (5 ^ (i + 1)) z := by
      by_contra hne
      exact hn (Finset.mem_filter.mpr ⟨hp, hne⟩)
    ext v
    have hmem := congrArg (fun A : Finset (Fin n) => v ∈ A) heq
    simpa only [ryo.StableScaleCount.targetsAt,
      Finset.mem_filter, Finset.mem_univ, true_and,
      pow_succ, mul_comm] using Iff.of_eq hmem
  exact highestTargets_eq_of_stable_auxiliary_adj Q (5 ^ i)
    (by
      have hp : 0 < 5 ^ i := by positivity
      omega) bin bit x y haux
    (hstable x hx) (hstable y hy)

end ryo.Planar.TargetChoice
end Unit207
section Unit208
-- ryo.MarkedSourceCoherence
namespace ryo.Planar.TargetChoice
open ryo.Planar.BagState
open ryo.Planar.ExceptionalActualCenters

/-- An old marked edge surviving the first five operations is either
selected at both endpoints or at neither endpoint for the sixth merge. -/
theorem preRound_surviving_marked_same_source_status
    {n : ℕ} {G : SimpleGraph (Fin n)} (S : State G)
    (τ : ℝ) (k B T : ℕ) (s : Fin T) (hT : 0 < T) (hk : k < T)
    (hcompare : ∀ x y, S.supportConflict.Adj x y →
      S.mass x ≤ S.mass y * 2 ^ k)
    (E : Finset (Fin n)) (i : ℕ) (bit : ℕ → Bool)
    (ρ : ℝ) (F : ℕ) (x y : Fin n)
    (hmark :
      (((S.preRound τ k B T s).discard E).discard
        (unstableCenters (S.preRound τ k B T s)
          ((S.preRound τ k B T s).discard E) i)).marked.Adj x y) :
    let Q := S.preRound τ k B T s
    let Z := (Q.discard E).discard (unstableCenters Q (Q.discard E) i)
    let bin : Fin n → ℕ := fun z => (Nat.log2 (S.mass z) + s.val) / T
    let R₀ := eligibleZeroSources Q Z (5 ^ i) bin bit
    let choice := highestTargets Q (5 ^ i) bin bit
    let R := R₀ \ smallSources Q R₀ choice ρ F
    (x ∈ R ↔ y ∈ R) := by
  classical
  let Q := S.preRound τ k B T s
  let Z := (Q.discard E).discard (unstableCenters Q (Q.discard E) i)
  let bin : Fin n → ℕ := fun z => (Nat.log2 (S.mass z) + s.val) / T
  let R₀ := eligibleZeroSources Q Z (5 ^ i) bin bit
  let choice := highestTargets Q (5 ^ i) bin bit
  let R := R₀ \ smallSources Q R₀ choice ρ F
  dsimp only
  have hxZ : x ∈ Z.active := (Z.marks hmark).2.1
  have hyZ : y ∈ Z.active := (Z.marks hmark).2.2.1
  have hQmark : Q.marked.Adj x y := by
    have hmP := ((Q.discard E).discard_marked_iff
      (unstableCenters Q (Q.discard E) i) x y).mp hmark |>.1
    exact ((Q.discard_marked_iff E x y).mp hmP).1
  have hbit : bit (bin x) = bit (bin y) :=
    preRound_marked_same_bit S τ k B T s hT hk hcompare bit hQmark
  have hchoice : choice x = choice y :=
    highestTargets_eq_of_surviving_marked_edge Q E i bin bit x y hmark
  have hcand : (candidates Q (5 ^ i) bin bit x).Nonempty ↔
      (candidates Q (5 ^ i) bin bit y).Nonempty := by
    rw [← highestTargets_spec, ← highestTargets_spec]
    simpa only [choice] using (Iff.of_eq (congrArg Finset.Nonempty hchoice))
  have hR₀ : x ∈ R₀ ↔ y ∈ R₀ := by
    simp only [R₀, eligibleZeroSources, Finset.mem_filter, hxZ, hyZ,
      true_and]
    exact and_congr (by rw [hbit]) hcand
  have hsmall : x ∈ smallSources Q R₀ choice ρ F ↔
      y ∈ smallSources Q R₀ choice ρ F := by
    simp only [smallSources, Finset.mem_filter]
    exact and_congr hR₀ (by rw [hchoice])
  exact Finset.mem_sdiff.trans (and_congr hR₀ (not_congr hsmall)) |>.trans
    Finset.mem_sdiff.symm

end ryo.Planar.TargetChoice

namespace ryo.Planar.TargetChoice
open ryo.Planar.ChoiceFamily

/-- Equal-choice retained sources become the same vertex in the simultaneous
sixth merge, using the actual representative and carrier map. -/
theorem equal_choice_sources_same_image
    {n : ℕ} (R : Finset (Fin n))
    (choice : Fin n → Finset (Fin n)) (f : Fin n → Fin n)
    (hf : ∀ j ∈ indices R choice,
      ∀ p ∈ insert j (others R choice j), f p = j)
    (x y : Fin n) (hx : x ∈ R) (hy : y ∈ R)
    (hchoice : choice x = choice y) : f x = f y := by
  classical
  let j := rep R choice x
  have hj : j ∈ indices R choice := by
    change j ∈ R.image (rep R choice)
    exact Finset.mem_image.mpr ⟨x, hx, rfl⟩
  have hrep : rep R choice y = j :=
    (rep_eq_of_choice_eq R choice hx hy hchoice).symm
  have hmem (p : Fin n) (hp : p ∈ R) (hjp : rep R choice p = j) :
      p ∈ insert j (others R choice j) := by
    by_cases hpj : p = j
    · subst p
      exact Finset.mem_insert_self _ _
    · apply Finset.mem_insert_of_mem
      change p ∈ (R.filter (fun z => rep R choice z = j)).erase j
      exact Finset.mem_erase.mpr
        ⟨hpj, Finset.mem_filter.mpr ⟨hp, hjp⟩⟩
  calc
    f x = j := hf j hj x (hmem x hx rfl)
    _ = f y := (hf j hj y (hmem y hy hrep)).symm

end ryo.Planar.TargetChoice
namespace ryo.Planar.TargetChoice
open ryo.Planar.BagState
open ryo.Planar.ExceptionalActualCenters
open ryo.Planar.ChoiceFamily

end ryo.Planar.TargetChoice

namespace ryo.Planar.TargetChoice
open ryo.Planar.BagState
open ryo.Planar.ExceptionalActualCenters
open ryo.Planar.ChoiceFamily

/-- If an old mark survives the discard and remains external after the sixth
merge, its endpoint masses are unchanged from the frozen pre-round state. -/
theorem preRound_surviving_old_mark_distinct_mass
    {n : ℕ} {G : SimpleGraph (Fin n)} (S : State G)
    (τ : ℝ) (k B T : ℕ) (s : Fin T) (hT : 0 < T) (hk : k < T)
    (hcompare : ∀ x y, S.supportConflict.Adj x y →
      S.mass x ≤ S.mass y * 2 ^ k)
    (E : Finset (Fin n)) (i : ℕ) (bit : ℕ → Bool)
    (ρ : ℝ) (F : ℕ) (M : State G) (f : Fin n → Fin n)
    (hfix :
      let Q := S.preRound τ k B T s
      let Z := (Q.discard E).discard (unstableCenters Q (Q.discard E) i)
      let bin : Fin n → ℕ := fun z => (Nat.log2 (S.mass z) + s.val) / T
      let R₀ := eligibleZeroSources Q Z (5 ^ i) bin bit
      let choice := highestTargets Q (5 ^ i) bin bit
      let R := R₀ \ smallSources Q R₀ choice ρ F
      ∀ p, p ∉ R → f p = p)
    (hgroup :
      let Q := S.preRound τ k B T s
      let Z := (Q.discard E).discard (unstableCenters Q (Q.discard E) i)
      let bin : Fin n → ℕ := fun z => (Nat.log2 (S.mass z) + s.val) / T
      let R₀ := eligibleZeroSources Q Z (5 ^ i) bin bit
      let choice := highestTargets Q (5 ^ i) bin bit
      let R := R₀ \ smallSources Q R₀ choice ρ F
      ∀ j ∈ indices R choice,
        ∀ p ∈ insert j (others R choice j), f p = j)
    (hmass :
      let Q := S.preRound τ k B T s
      let Z := (Q.discard E).discard (unstableCenters Q (Q.discard E) i)
      let bin : Fin n → ℕ := fun z => (Nat.log2 (S.mass z) + s.val) / T
      let R₀ := eligibleZeroSources Q Z (5 ^ i) bin bit
      let choice := highestTargets Q (5 ^ i) bin bit
      let small := smallSources Q R₀ choice ρ F
      let R := R₀ \ small
      let live := Z.discard small
      ∀ p ∈ live.active \ R, M.mass p = live.mass p)
    (x y : Fin n)
    (hmark :
      let Q := S.preRound τ k B T s
      let Z := (Q.discard E).discard (unstableCenters Q (Q.discard E) i)
      let bin : Fin n → ℕ := fun z => (Nat.log2 (S.mass z) + s.val) / T
      let R₀ := eligibleZeroSources Q Z (5 ^ i) bin bit
      (Z.discard (smallSources Q R₀
        (highestTargets Q (5 ^ i) bin bit) ρ F)).marked.Adj x y)
    (hne : f x ≠ f y) :
    M.mass (f x) = (S.preRound τ k B T s).mass x ∧
    M.mass (f y) = (S.preRound τ k B T s).mass y := by
  classical
  let Q := S.preRound τ k B T s
  let Z := (Q.discard E).discard (unstableCenters Q (Q.discard E) i)
  let bin : Fin n → ℕ := fun z => (Nat.log2 (S.mass z) + s.val) / T
  let R₀ := eligibleZeroSources Q Z (5 ^ i) bin bit
  let choice := highestTargets Q (5 ^ i) bin bit
  let small := smallSources Q R₀ choice ρ F
  let R := R₀ \ small
  let live := Z.discard small
  dsimp only at hfix hgroup hmass hmark
  have hZmark : Z.marked.Adj x y :=
    ((Z.discard_marked_iff small x y).mp hmark).1
  have hxLive : x ∈ live.active := (live.marks hmark).2.1
  have hyLive : y ∈ live.active := (live.marks hmark).2.2.1
  have hstatus : x ∈ R ↔ y ∈ R :=
    preRound_surviving_marked_same_source_status S τ k B T s hT hk
      hcompare E i bit ρ F x y hZmark
  have hxNotR : x ∉ R := by
    intro hxR
    have hc : choice x = choice y :=
      highestTargets_eq_of_surviving_marked_edge Q E i bin bit x y hZmark
    exact hne (equal_choice_sources_same_image R choice f hgroup x y hxR
      (hstatus.mp hxR) hc)
  have hyNotR : y ∉ R := fun hyR => hxNotR (hstatus.mpr hyR)
  have hfx : f x = x := hfix x hxNotR
  have hfy : f y = y := hfix y hyNotR
  constructor
  · rw [hfx, hmass x (Finset.mem_sdiff.mpr ⟨hxLive, hxNotR⟩)]
    rfl
  · rw [hfy, hmass y (Finset.mem_sdiff.mpr ⟨hyLive, hyNotR⟩)]
    rfl

end ryo.Planar.TargetChoice
end Unit208
section Unit209
-- ryo.MarkedTargetMass
open Finset SimpleGraph
open scoped Classical
namespace ryo.Planar.TargetChoice
open ryo.Planar.BagState
open ryo.Planar.ChoiceFamily

/-- In an actual equal-choice merge, every selected source-to-target link
has quantitatively comparable endpoint masses. -/
theorem selected_group_target_mass_after_merge
    {n : ℕ} {G : SimpleGraph (Fin n)}
    (S : State G) (τ : ℝ) (hτ : 0 < τ)
    (k B T : ℕ) (s : Fin T) (hT : 0 < T)
    (r D K : ℕ) (bit : ℕ → Bool) (R₀ : Finset (Fin n))
    (hD : ∀ x, S.supportConflict.degree x ≤ D)
    (hcompare : ∀ x y, S.supportConflict.Adj x y →
      S.mass x ≤ S.mass y * 2 ^ k)
    (hK : (2 ^ k : ℝ) ≤ (K : ℝ) * τ)
    (ρ : ℝ) (hρ : 0 < ρ) (F t : ℕ) (hF : 0 < F)
    (ht : ((2 ^ T * F : ℕ) : ℝ) ≤ ρ * (t : ℝ))
    (live M : State G) (f : Fin n → Fin n)
    (hlive : ∀ z, live.mass z = (S.preRound τ k B T s).mass z)
    (hgroup :
      let Q := S.preRound τ k B T s
      let bin : Fin n → ℕ := fun z => (Nat.log2 (S.mass z) + s.val) / T
      let choice := highestTargets Q r bin bit
      let R := R₀ \ smallSources Q R₀ choice ρ F
      let I := indices R choice
      let U := others R choice
      ∀ j ∈ I, M.mass j = live.mass j + ∑ z ∈ U j, live.mass z)
    (hB :
      let Q := S.preRound τ k B T s
      let bin : Fin n → ℕ := fun z => (Nat.log2 (S.mass z) + s.val) / T
      let choice := highestTargets Q r bin bit
      let R := R₀ \ smallSources Q R₀ choice ρ F
      ∀ q ∈ live.active \ R, M.mass q = live.mass q)
    (hmap :
      let Q := S.preRound τ k B T s
      let bin : Fin n → ℕ := fun z => (Nat.log2 (S.mass z) + s.val) / T
      let choice := highestTargets Q r bin bit
      let R := R₀ \ smallSources Q R₀ choice ρ F
      let I := indices R choice
      let U := others R choice
      ∀ j ∈ I, ∀ p ∈ insert j (U j), f p = j)
    (p q : Fin n)
    (hp :
      let Q := S.preRound τ k B T s
      let bin : Fin n → ℕ := fun z => (Nat.log2 (S.mass z) + s.val) / T
      let choice := highestTargets Q r bin bit
      let R := R₀ \ smallSources Q R₀ choice ρ F
      p ∈ R)
    (hq :
      let Q := S.preRound τ k B T s
      let bin : Fin n → ℕ := fun z => (Nat.log2 (S.mass z) + s.val) / T
      let choice := highestTargets Q r bin bit
      let R := R₀ \ smallSources Q R₀ choice ρ F
      q ∈ live.active \ R)
    (hpq :
      let Q := S.preRound τ k B T s
      let bin : Fin n → ℕ := fun z => (Nat.log2 (S.mass z) + s.val) / T
      q ∈ highestTargets Q r bin bit p) :
    let C := (2 ^ k) ^ r * K *
      ryo.TargetCapacity.ballCapacity (D + K) r
    M.mass q ≤ t * M.mass (f p) ∧
    M.mass (f p) ≤ C * M.mass q := by
  classical
  let Q := S.preRound τ k B T s
  let bin : Fin n → ℕ := fun z => (Nat.log2 (S.mass z) + s.val) / T
  let choice := highestTargets Q r bin bit
  let R := R₀ \ smallSources Q R₀ choice ρ F
  let I := indices R choice
  let U := others R choice
  let C := (2 ^ k) ^ r * K *
    ryo.TargetCapacity.ballCapacity (D + K) r
  dsimp only at hgroup hB hmap hp hq hpq ⊢
  let j := rep R choice p
  have hj : j ∈ I := by
    change j ∈ R.image (rep R choice)
    exact Finset.mem_image.mpr ⟨p, hp, rfl⟩
  have hfj : f j = j := hmap j hj j (Finset.mem_insert_self _ _)
  have hfp : f p = j := by
    have hsame := equal_choice_sources_same_image R choice f hmap p j
      hp (rep_mem R choice hp) (rep_choice R choice hp).symm
    exact hsame.trans hfj
  have hjchoice : q ∈ choice j := by
    rw [rep_choice R choice hp]
    exact hpq
  have hmassj : M.mass j = ∑ z ∈ insert j (U j), Q.mass z := by
    rw [hgroup j hj]
    have hjnot : j ∉ U j := ((indexed_fibers R choice).1 j hj).2.2
    rw [Finset.sum_insert hjnot]
    simp only [hlive]
    rfl
  have hmassq : M.mass q = Q.mass q := (hB q hq).trans (hlive q)
  have hcmp := preRound_nonSmall_fiber_target_comparison S τ hτ
    k B T s hT r D K bit R₀ hD hcompare hK ρ hρ F t hF ht
    j hj q hjchoice
  rw [hfp, hmassj, hmassq]
  exact hcmp

end ryo.Planar.TargetChoice
end Unit209
section Unit210
-- ryo.TargetSelectedMarkMass
open Finset SimpleGraph
open scoped Classical BigOperators
namespace ryo.Planar.TargetChoice
open ryo.Planar.BagState
open ryo.Planar.ChoiceFamily
open ryo.Planar.ExceptionalActualCenters
open ryo.TargetOverlapCount

theorem preRound_sixth_merge_selected_links_marked_with_mass
    {n : ℕ} {G : SimpleGraph (Fin n)}
    (S : State G) (τ : ℝ) (hτ : 0 < τ)
    (k B T : ℕ) (s : Fin T) (hT : 0 < T) (hk : k < T)
    (J i D K : ℕ) (hi : i < J) (bit : ℕ → Bool)
    (hD : ∀ x, S.supportConflict.degree x ≤ D)
    (hcompare : ∀ x y, S.supportConflict.Adj x y →
      S.mass x ≤ S.mass y * 2 ^ k)
    (hK : (2 ^ k : ℝ) ≤ (K : ℝ) * τ)
    (ρ : ℝ) (hρ : 0 < ρ) (t : ℕ)
    (ht :
      let a := 3 * 2 ^ (2 * (D + 1)) * (3 * (D + 1))
      let F := 2 ^ (2 * a + (3 * (D + 1)) * (D + 1))
      ((2 ^ T * F : ℕ) : ℝ) ≤ ρ * (t : ℝ)) :
    let Q := S.preRound τ k B T s
    let P := Q.discard ((Finset.range (scaleCount Q)).biUnion
      (centers Q (5 ^ J) (2 ^ k) B))
    let Z := P.discard (unstableCenters Q P i)
    let bin : Fin n → ℕ := fun z => (Nat.log2 (S.mass z) + s.val) / T
    let R₀ := eligibleZeroSources Q Z (5 ^ i) bin bit
    let choice := highestTargets Q (5 ^ i) bin bit
    let a := 3 * 2 ^ (2 * (D + 1)) * (3 * (D + 1))
    let F := 2 ^ (2 * a + (3 * (D + 1)) * (D + 1))
    let small := smallSources Q R₀ choice ρ F
    let R := R₀ \ small
    let live := Z.discard small
    let I := indices R choice
    let U := others R choice
    let src := fun x => (insert x (U x)).biUnion
      (ryo.StableCorridors.corridor Q.auxiliary Q.support (5 ^ i))
    let N := t * ((2 ^ k) ^ (5 ^ i) * K *
      ryo.TargetCapacity.ballCapacity (D + K) (5 ^ i))
    let C := (2 ^ k) ^ (5 ^ i) * K *
      ryo.TargetCapacity.ballCapacity (D + K) (5 ^ i)
    ∃ (M : State G) (f : Fin n → Fin n),
      M.H = live.H ∧
      M.active = I ∪ (live.active \ R) ∧
      (∀ x, M.supportConflict.degree x ≤
        max ((3 * (D + 1)) * (D + K + 1) * (N + 1))
          ((D + K + 1) * N + (D + K))) ∧
      (∀ x ∈ I,
        M.support x = groupSupport src choice live.support x ∧
        M.mass x = live.mass x + ∑ y ∈ U x, live.mass y) ∧
      (∀ b ∈ live.active \ R,
        M.support b = live.support b ∧ M.mass b = live.mass b) ∧
      (∀ p, p ∉ R → f p = p) ∧
      (∀ p q, live.marked.Adj p q → f p ≠ f q →
        M.marked.Adj (f p) (f q) ∧
        M.mass (f p) = Q.mass p ∧ M.mass (f q) = Q.mass q ∧
        M.mass (f p) ≤ 2 ^ k * M.mass (f q) ∧
        M.mass (f q) ≤ 2 ^ k * M.mass (f p)) ∧
      (∀ p ∈ R, ∀ q, q ∉ R →
        (quotient live.H live.active live.bag).Adj p q →
        q ∈ choice p →
        M.marked.Adj (f p) q ∧
        M.mass q ≤ t * M.mass (f p) ∧
        M.mass (f p) ≤ C * M.mass q) ∧
      (∀ p ∈ live.active, f p ∈ M.active ∧ live.bag p ⊆ M.bag (f p)) ∧
      SixthPhysicalOutput live M R choice src := by
  classical
  let Q := S.preRound τ k B T s
  let P := Q.discard ((Finset.range (scaleCount Q)).biUnion
    (centers Q (5 ^ J) (2 ^ k) B))
  let Z := P.discard (unstableCenters Q P i)
  let bin : Fin n → ℕ := fun z => (Nat.log2 (S.mass z) + s.val) / T
  let R₀ := eligibleZeroSources Q Z (5 ^ i) bin bit
  let choice := highestTargets Q (5 ^ i) bin bit
  let a := 3 * 2 ^ (2 * (D + 1)) * (3 * (D + 1))
  let F := 2 ^ (2 * a + (3 * (D + 1)) * (D + 1))
  let small := smallSources Q R₀ choice ρ F
  let R := R₀ \ small
  let live := Z.discard small
  let L := selectedLiveEdges live R choice
  have hL : L ≤ quotient live.H live.active live.bag :=
    selectedLiveEdges_le live R choice
  obtain ⟨M, f, hH, hactive, hdegree, hgroup, hB,
      hout, hin, hmark, hnew, hbagmap, hgroupBag, hstableBag,
      hphysical, hvertices, _⟩ :=
    preRound_sixth_merge_with_marks S τ hτ k B T s hT hk
      J i D K hi bit L hD hcompare hK ρ hρ t ht hL
  refine ⟨M, f, hH, hactive, hdegree, hgroup, hB, hout, ?_, ?_,
    hbagmap, ?_⟩
  · intro p q hpq hne
    let E := (Finset.range (scaleCount Q)).biUnion
      (centers Q (5 ^ J) (2 ^ k) B)
    have hmass := preRound_surviving_old_mark_distinct_mass S τ k B T s
      hT hk hcompare E i bit ρ F M f hout hin
      (fun b hb => (hB b hb).2) p q hpq hne
    have hZmark : Z.marked.Adj p q :=
      ((Z.discard_marked_iff small p q).mp hpq).1
    have hPmark : P.marked.Adj p q :=
      ((P.discard_marked_iff (unstableCenters Q P i) p q).mp hZmark).1
    have hQmark : Q.marked.Adj p q :=
      ((Q.discard_marked_iff E p q).mp hPmark).1
    have hcmp₁ := S.preRound_auxiliary_mass_comparison τ k B T s
      hcompare p q (Or.inr hQmark)
    have hcmp₂ := S.preRound_auxiliary_mass_comparison τ k B T s
      hcompare q p (Or.inr hQmark.symm)
    refine ⟨hmark p q hpq hne, hmass.1, hmass.2, ?_, ?_⟩
    · simpa only [hmass.1, hmass.2] using hcmp₁
    · simpa only [hmass.1, hmass.2] using hcmp₂
  · intro p hp q hq hpq hchoice
    have hqB : q ∈ live.active \ R := Finset.mem_sdiff.mpr ⟨hpq.2.2.1, hq⟩
    have hcmp := selected_group_target_mass_after_merge S τ hτ k B T s hT
      (5 ^ i) D K bit R₀ hD hcompare hK ρ hρ F t (by positivity) ht
      live M f (fun z => rfl) (fun j hj => (hgroup j hj).2)
      (fun z hz => (hB z hz).2) hin p q hp hqB hchoice
    exact ⟨selected_live_edge_marked live M R choice f hout hin hnew
      p q hp hq hpq hchoice, hcmp.1, hcmp.2⟩
  · exact ⟨hactive,
      (fun x hx => ⟨(hgroup x hx).1, hgroupBag x hx⟩),
      (fun b hb => ⟨(hB b hb).1, hstableBag b hb⟩),
      hphysical, hvertices⟩

end ryo.Planar.TargetChoice
end Unit210
section Unit211
-- ryo.TargetGroupMassComparison
open Finset SimpleGraph
open scoped Classical BigOperators
namespace ryo.TargetOverlapCount

/-- If group masses are comparable with every chosen target, then overlap of
two separated group supports forces comparable group masses. The near-target
step is the only use of the old conflict graph. -/
theorem group_mass_compare_of_overlap
    {A W V : Type*} [DecidableEq A] [Fintype W] [DecidableEq W]
    [DecidableEq V]
    (C : SimpleGraph W) (support : W → Finset V)
    (I : Finset A) (P : A → Finset W) (src : A → Finset V)
    (mass : W → ℕ) (groupMass : A → ℕ)
    (D T K : ℕ)
    (hsrc : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (src i) (src j))
    (hcross : ∀ i ∈ I, ∀ j ∈ I, i ≠ j →
      Disjoint (src i) ((P j).biUnion support))
    (htarget : ∀ a b v, v ∈ support a → v ∈ support b → b ∈ near C a)
    (hnear : ∀ a b, b ∈ near C a → mass a ≤ D * mass b)
    (hupper : ∀ i ∈ I, ∀ a ∈ P i, groupMass i ≤ K * mass a)
    (hlower : ∀ i ∈ I, ∀ a ∈ P i, mass a ≤ T * groupMass i)
    (i : A) (hi : i ∈ I) (j : A) (hj : j ∈ I) (hij : i ≠ j)
    (hoverlap : ¬Disjoint (groupSupport src P support i)
      (groupSupport src P support j)) :
    groupMass i ≤ K * D * T * groupMass j := by
  obtain ⟨a, ha, b, hb, hab⟩ :=
    overlap_forces_near_targets I P src support C hsrc hcross htarget
      i hi j hj hij hoverlap
  calc
    groupMass i ≤ K * mass a := hupper i hi a ha
    _ ≤ K * (D * mass b) := Nat.mul_le_mul_left _ (hnear a b hab)
    _ = K * D * mass b := by ring
    _ ≤ K * D * (T * groupMass j) :=
      Nat.mul_le_mul_left _ (hlower j hj b hb)
    _ = K * D * T * groupMass j := by ring

/-- Source corridors do not touch unmerged bags. Hence a group/unmerged
support intersection comes from a selected target meeting that bag. -/
theorem group_unmerged_mass_compare_of_overlap
    {A W V : Type*} [DecidableEq A] [Fintype W] [DecidableEq W]
    [DecidableEq V]
    (C : SimpleGraph W) (support : W → Finset V)
    (I : Finset A) (P : A → Finset W) (src : A → Finset V)
    (B : Finset W) (mass : W → ℕ) (groupMass : A → ℕ)
    (D T K : ℕ)
    (hsrcB : ∀ i ∈ I, ∀ b ∈ B, Disjoint (src i) (support b))
    (htarget : ∀ a b v, v ∈ support a → v ∈ support b → b ∈ near C a)
    (hnear : ∀ a b, b ∈ near C a →
      mass a ≤ D * mass b ∧ mass b ≤ D * mass a)
    (hupper : ∀ i ∈ I, ∀ a ∈ P i, groupMass i ≤ K * mass a)
    (hlower : ∀ i ∈ I, ∀ a ∈ P i, mass a ≤ T * groupMass i)
    (i : A) (hi : i ∈ I) (b : W) (hb : b ∈ B)
    (hoverlap : ¬Disjoint (groupSupport src P support i) (support b)) :
    groupMass i ≤ K * D * mass b ∧
      mass b ≤ D * T * groupMass i := by
  obtain ⟨v, hv⟩ := Finset.not_disjoint_iff_nonempty_inter.mp hoverlap
  obtain ⟨hvi, hvb⟩ := Finset.mem_inter.mp hv
  have htargetSupport : v ∈ (P i).biUnion support := by
    rcases Finset.mem_union.mp hvi with hsrc | htgt
    · exact False.elim ((Finset.disjoint_left.mp (hsrcB i hi b hb)) hsrc hvb)
    · exact htgt
  obtain ⟨a, ha, hva⟩ := Finset.mem_biUnion.mp htargetSupport
  have hnearAB := htarget a b v hva hvb
  constructor
  · calc
      groupMass i ≤ K * mass a := hupper i hi a ha
      _ ≤ K * (D * mass b) := Nat.mul_le_mul_left _ (hnear a b hnearAB).1
      _ = K * D * mass b := by ring
  · calc
      mass b ≤ D * mass a := (hnear a b hnearAB).2
      _ ≤ D * (T * groupMass i) := Nat.mul_le_mul_left _ (hlower i hi a ha)
      _ = D * T * groupMass i := by ring

end ryo.TargetOverlapCount
end Unit211
section Unit212
-- ryo.TargetSixthMass
open Finset SimpleGraph
open scoped Classical BigOperators
namespace ryo.Planar.TargetChoice
open ryo.Planar.BagState
open ryo.Planar.ChoiceFamily
open ryo.Planar.ExceptionalActualCenters
open ryo.TargetOverlapCount

set_option maxHeartbeats 1000000

/-- Different retained groups whose extended supports meet have comparable
source mass at the actual sixth-discard snapshot. -/
theorem preRound_sixth_group_group_mass_comparison
    {n : ℕ} {G : SimpleGraph (Fin n)}
    (S : State G) (τ : ℝ) (hτ : 0 < τ)
    (k B T : ℕ) (s : Fin T) (hT : 0 < T) (hk : k < T)
    (J i D K : ℕ) (bit : ℕ → Bool)
    (hD : ∀ x, S.supportConflict.degree x ≤ D)
    (hcompare : ∀ x y, S.supportConflict.Adj x y →
      S.mass x ≤ S.mass y * 2 ^ k)
    (hK : (2 ^ k : ℝ) ≤ (K : ℝ) * τ)
    (ρ : ℝ) (hρ : 0 < ρ) (t : ℕ)
    (ht :
      let a := 3 * 2 ^ (2 * (D + 1)) * (3 * (D + 1))
      let F := 2 ^ (2 * a + (3 * (D + 1)) * (D + 1))
      ((2 ^ T * F : ℕ) : ℝ) ≤ ρ * (t : ℝ)) :
    let Q := S.preRound τ k B T s
    let P := Q.discard ((Finset.range (scaleCount Q)).biUnion
      (centers Q (5 ^ J) (2 ^ k) B))
    let Z := P.discard (unstableCenters Q P i)
    let bin : Fin n → ℕ := fun z => (Nat.log2 (S.mass z) + s.val) / T
    let R₀ := eligibleZeroSources Q Z (5 ^ i) bin bit
    let choice := highestTargets Q (5 ^ i) bin bit
    let a := 3 * 2 ^ (2 * (D + 1)) * (3 * (D + 1))
    let F := 2 ^ (2 * a + (3 * (D + 1)) * (D + 1))
    let R := R₀ \ smallSources Q R₀ choice ρ F
    let I := indices R choice
    let U := others R choice
    let src := fun x => (insert x (U x)).biUnion
      (ryo.StableCorridors.corridor Q.auxiliary Q.support (5 ^ i))
    let C := (2 ^ k) ^ (5 ^ i) * K *
      ryo.TargetCapacity.ballCapacity (D + K) (5 ^ i)
    ∀ x ∈ I, ∀ y ∈ I, x ≠ y →
      ¬Disjoint (groupSupport src choice Q.support x)
        (groupSupport src choice Q.support y) →
      (∑ z ∈ insert x (U x), Q.mass z) ≤
        C * (2 ^ k) * t * (∑ z ∈ insert y (U y), Q.mass z) := by
  classical
  let Q := S.preRound τ k B T s
  let P := Q.discard ((Finset.range (scaleCount Q)).biUnion
    (centers Q (5 ^ J) (2 ^ k) B))
  let Z := P.discard (unstableCenters Q P i)
  let bin : Fin n → ℕ := fun z => (Nat.log2 (S.mass z) + s.val) / T
  let R₀ := eligibleZeroSources Q Z (5 ^ i) bin bit
  let choice := highestTargets Q (5 ^ i) bin bit
  let a := 3 * 2 ^ (2 * (D + 1)) * (3 * (D + 1))
  let F := 2 ^ (2 * a + (3 * (D + 1)) * (D + 1))
  let R := R₀ \ smallSources Q R₀ choice ρ F
  let I := indices R choice
  let U := others R choice
  let src := fun x => (insert x (U x)).biUnion
    (ryo.StableCorridors.corridor Q.auxiliary Q.support (5 ^ i))
  let C := (2 ^ k) ^ (5 ^ i) * K *
    ryo.TargetCapacity.ballCapacity (D + K) (5 ^ i)
  dsimp only
  have hsep := preRound_sixth_group_separations S τ k B T s
    hT hk hcompare J i bit ρ F
  have hbi : ∀ x ∈ I,
      (choice x).biUnion Q.activeSupport =
      (choice x).biUnion Q.support := by
    intro x hx
    apply Finset.biUnion_congr rfl
    intro z hz
    exact Q.activeSupport_eq z
      (highestTargets_reachable Q (5 ^ i) bin bit x z hz).2.2
  have hcross : ∀ x ∈ I, ∀ y ∈ I, x ≠ y →
      Disjoint (src x) ((choice y).biUnion Q.activeSupport) := by
    intro x hx y hy hxy
    rw [hbi y hy]
    exact hsep.2 x hx y hy
  have htarget : ∀ a b v, v ∈ Q.activeSupport a →
      v ∈ Q.activeSupport b → b ∈ near Q.auxiliary a := by
    intro a b v hva hvb
    by_cases hab : a = b
    · subst b
      exact Finset.mem_insert_self _ _
    · have hc : Q.supportConflict.Adj a b :=
        Q.supportConflict_of_activeSupport_overlap a b hab
          (Finset.not_disjoint_iff_nonempty_inter.mpr
            ⟨v, Finset.mem_inter.mpr ⟨hva, hvb⟩⟩)
      exact Finset.mem_insert_of_mem (by simpa using
        (show Q.auxiliary.Adj a b from Or.inl hc))
  have hnear : ∀ a b, b ∈ near Q.auxiliary a →
      Q.mass a ≤ (2 ^ k) * Q.mass b := by
    intro a b hb
    rcases Finset.mem_insert.mp hb with heq | hadj
    · subst b
      exact Nat.le_mul_of_pos_left _ (by positivity)
    · exact S.preRound_auxiliary_mass_comparison τ k B T s hcompare
        a b (by simpa using hadj)
  have htwoside := preRound_nonSmall_fiber_target_comparison S τ hτ
    k B T s hT (5 ^ i) D K bit R₀ hD hcompare hK
    ρ hρ F t (by positivity) ht
  have hupper : ∀ x ∈ I, ∀ b ∈ choice x,
      (∑ z ∈ insert x (U x), Q.mass z) ≤ C * Q.mass b := by
    intro x hx b hb
    exact (htwoside x hx b hb).2
  have hlower : ∀ x ∈ I, ∀ b ∈ choice x,
      Q.mass b ≤ t * (∑ z ∈ insert x (U x), Q.mass z) := by
    intro x hx b hb
    exact (htwoside x hx b hb).1
  intro x hx y hy hxy hoverlap
  have hbi' (z : Fin n) (hz : z ∈ I) :
      groupSupport src choice Q.activeSupport z =
      groupSupport src choice Q.support z := by
    simp only [groupSupport, hbi z hz]
  rw [← hbi' x hx, ← hbi' y hy] at hoverlap
  exact group_mass_compare_of_overlap Q.auxiliary Q.activeSupport I
    choice src Q.mass (fun z => ∑ q ∈ insert z (U z), Q.mass q)
    (2 ^ k) t C hsep.1 hcross htarget hnear hupper hlower
    x hx y hy hxy hoverlap

end ryo.Planar.TargetChoice
end Unit212
section Unit214
-- ryo.TargetSixthUnmergedMass
open Finset SimpleGraph
open scoped Classical BigOperators
namespace ryo.Planar.TargetChoice
open ryo.Planar.BagState
open ryo.Planar.ChoiceFamily
open ryo.Planar.ExceptionalActualCenters
open ryo.TargetOverlapCount

set_option maxHeartbeats 1000000

/-- If a retained group support meets an unmerged bag support, the source
mass and that bag's mass have explicit two-sided comparison. -/
theorem preRound_sixth_group_unmerged_mass_comparison
    {n : ℕ} {G : SimpleGraph (Fin n)}
    (S : State G) (τ : ℝ) (hτ : 0 < τ)
    (k B T : ℕ) (s : Fin T) (hT : 0 < T) (hk : k < T)
    (J i D K : ℕ) (bit : ℕ → Bool)
    (hD : ∀ x, S.supportConflict.degree x ≤ D)
    (hcompare : ∀ x y, S.supportConflict.Adj x y →
      S.mass x ≤ S.mass y * 2 ^ k)
    (hK : (2 ^ k : ℝ) ≤ (K : ℝ) * τ)
    (ρ : ℝ) (hρ : 0 < ρ) (t : ℕ)
    (ht :
      let a := 3 * 2 ^ (2 * (D + 1)) * (3 * (D + 1))
      let F := 2 ^ (2 * a + (3 * (D + 1)) * (D + 1))
      ((2 ^ T * F : ℕ) : ℝ) ≤ ρ * (t : ℝ)) :
    let Q := S.preRound τ k B T s
    let P := Q.discard ((Finset.range (scaleCount Q)).biUnion
      (centers Q (5 ^ J) (2 ^ k) B))
    let Z := P.discard (unstableCenters Q P i)
    let bin : Fin n → ℕ := fun z => (Nat.log2 (S.mass z) + s.val) / T
    let R₀ := eligibleZeroSources Q Z (5 ^ i) bin bit
    let choice := highestTargets Q (5 ^ i) bin bit
    let a := 3 * 2 ^ (2 * (D + 1)) * (3 * (D + 1))
    let F := 2 ^ (2 * a + (3 * (D + 1)) * (D + 1))
    let small := smallSources Q R₀ choice ρ F
    let R := R₀ \ small
    let live := Z.discard small
    let I := indices R choice
    let U := others R choice
    let src := fun x => (insert x (U x)).biUnion
      (ryo.StableCorridors.corridor Q.auxiliary Q.support (5 ^ i))
    let C := (2 ^ k) ^ (5 ^ i) * K *
      ryo.TargetCapacity.ballCapacity (D + K) (5 ^ i)
    ∀ x ∈ I, ∀ b ∈ live.active \ R,
      ¬Disjoint (groupSupport src choice Q.support x) (Q.support b) →
      (∑ z ∈ insert x (U x), Q.mass z) ≤ C * (2 ^ k) * Q.mass b ∧
      Q.mass b ≤ (2 ^ k) * t *
        (∑ z ∈ insert x (U x), Q.mass z) := by
  classical
  let Q := S.preRound τ k B T s
  let P := Q.discard ((Finset.range (scaleCount Q)).biUnion
    (centers Q (5 ^ J) (2 ^ k) B))
  let Z := P.discard (unstableCenters Q P i)
  let bin : Fin n → ℕ := fun z => (Nat.log2 (S.mass z) + s.val) / T
  let R₀ := eligibleZeroSources Q Z (5 ^ i) bin bit
  let choice := highestTargets Q (5 ^ i) bin bit
  let a := 3 * 2 ^ (2 * (D + 1)) * (3 * (D + 1))
  let F := 2 ^ (2 * a + (3 * (D + 1)) * (D + 1))
  let small := smallSources Q R₀ choice ρ F
  let R := R₀ \ small
  let live := Z.discard small
  let I := indices R choice
  let U := others R choice
  let src := fun x => (insert x (U x)).biUnion
    (ryo.StableCorridors.corridor Q.auxiliary Q.support (5 ^ i))
  let C := (2 ^ k) ^ (5 ^ i) * K *
    ryo.TargetCapacity.ballCapacity (D + K) (5 ^ i)
  dsimp only
  have hsrcB := preRound_sixth_group_unmerged_disjoint S τ k B T s
    hT hk hcompare J i bit ρ F
  have hBactive : live.active \ R ⊆ Q.active := by
    intro b hb
    have hbZ : b ∈ Z.active := (Finset.mem_sdiff.mp hb).1 |> Finset.mem_sdiff.mp |>.1
    have hbP : b ∈ P.active := (Finset.mem_sdiff.mp hbZ).1
    exact (Finset.mem_sdiff.mp hbP).1
  have hbi : ∀ x ∈ I,
      (choice x).biUnion Q.activeSupport =
      (choice x).biUnion Q.support := by
    intro x hx
    apply Finset.biUnion_congr rfl
    intro z hz
    exact Q.activeSupport_eq z
      (highestTargets_reachable Q (5 ^ i) bin bit x z hz).2.2
  have htarget : ∀ a b v, v ∈ Q.activeSupport a →
      v ∈ Q.activeSupport b → b ∈ near Q.auxiliary a := by
    intro a b v hva hvb
    by_cases hab : a = b
    · subst b
      exact Finset.mem_insert_self _ _
    · have hc : Q.supportConflict.Adj a b :=
        Q.supportConflict_of_activeSupport_overlap a b hab
          (Finset.not_disjoint_iff_nonempty_inter.mpr
            ⟨v, Finset.mem_inter.mpr ⟨hva, hvb⟩⟩)
      exact Finset.mem_insert_of_mem (by simpa using
        (show Q.auxiliary.Adj a b from Or.inl hc))
  have hnear : ∀ a b, b ∈ near Q.auxiliary a →
      Q.mass a ≤ (2 ^ k) * Q.mass b ∧
      Q.mass b ≤ (2 ^ k) * Q.mass a := by
    intro a b hb
    rcases Finset.mem_insert.mp hb with heq | hadj
    · subst b
      exact ⟨Nat.le_mul_of_pos_left _ (by positivity),
        Nat.le_mul_of_pos_left _ (by positivity)⟩
    · have hab : Q.auxiliary.Adj a b := by simpa using hadj
      constructor
      · exact S.preRound_auxiliary_mass_comparison τ k B T s
          hcompare a b hab
      · exact S.preRound_auxiliary_mass_comparison τ k B T s
          hcompare b a hab.symm
  have htwoside := preRound_nonSmall_fiber_target_comparison S τ hτ
    k B T s hT (5 ^ i) D K bit R₀ hD hcompare hK
    ρ hρ F t (by positivity) ht
  intro x hx b hb hoverlap
  have hbi' : groupSupport src choice Q.activeSupport x =
      groupSupport src choice Q.support x := by
    simp only [groupSupport, hbi x hx]
  have hbQ : b ∈ Q.active := hBactive hb
  have hsrcB' : ∀ z ∈ I, ∀ q ∈ live.active \ R,
      Disjoint (src z) (Q.activeSupport q) := by
    intro z hz q hq
    rw [Q.activeSupport_eq q (hBactive hq)]
    exact hsrcB z hz q hq
  have hoverlap' : ¬Disjoint (groupSupport src choice Q.activeSupport x)
      (Q.activeSupport b) := by
    rw [hbi', Q.activeSupport_eq b hbQ]
    exact hoverlap
  exact group_unmerged_mass_compare_of_overlap Q.auxiliary Q.activeSupport
    I choice src (live.active \ R) Q.mass
    (fun z => ∑ q ∈ insert z (U z), Q.mass q)
    (2 ^ k) t C hsrcB' htarget hnear
    (fun z hz q hq => (htwoside z hz q hq).2)
    (fun z hz q hq => (htwoside z hz q hq).1)
    x hx b hb hoverlap'

end ryo.Planar.TargetChoice
end Unit214
section Unit215
-- ryo.TargetAllConflictMass
open Finset SimpleGraph
open scoped Classical BigOperators
namespace ryo.Planar.TargetChoice
open ryo.Planar.BagState
open ryo.Planar.ChoiceFamily
open ryo.Planar.ExceptionalActualCenters
open ryo.TargetOverlapCount

set_option maxHeartbeats 1000000

/-- The actual sixth-discard merge preserves a uniform mass-comparison
invariant on every support conflict, including unmerged bags, in the
same merged state that marks selected surviving links. -/
theorem preRound_sixth_combined_mass_invariant
    {n : ℕ} {G : SimpleGraph (Fin n)}
    (S : State G) (τ : ℝ) (hτ : 0 < τ)
    (k B T : ℕ) (s : Fin T) (hT : 0 < T) (hk : k < T)
    (J i D K : ℕ) (hi : i < J) (bit : ℕ → Bool)
    (hD : ∀ x, S.supportConflict.degree x ≤ D)
    (hcompare : ∀ x y, S.supportConflict.Adj x y →
      S.mass x ≤ S.mass y * 2 ^ k)
    (hK : (2 ^ k : ℝ) ≤ (K : ℝ) * τ)
    (ρ : ℝ) (hρ : 0 < ρ) (t : ℕ)
    (ht :
      let a := 3 * 2 ^ (2 * (D + 1)) * (3 * (D + 1))
      let F := 2 ^ (2 * a + (3 * (D + 1)) * (D + 1))
      ((2 ^ T * F : ℕ) : ℝ) ≤ ρ * (t : ℝ)) :
    let Q := S.preRound τ k B T s
    let P := Q.discard ((Finset.range (scaleCount Q)).biUnion
      (centers Q (5 ^ J) (2 ^ k) B))
    let Z := P.discard (unstableCenters Q P i)
    let bin : Fin n → ℕ := fun z => (Nat.log2 (S.mass z) + s.val) / T
    let R₀ := eligibleZeroSources Q Z (5 ^ i) bin bit
    let choice := highestTargets Q (5 ^ i) bin bit
    let a := 3 * 2 ^ (2 * (D + 1)) * (3 * (D + 1))
    let F := 2 ^ (2 * a + (3 * (D + 1)) * (D + 1))
    let small := smallSources Q R₀ choice ρ F
    let R := R₀ \ small
    let live := Z.discard small
    let I := indices R choice
    let U := others R choice
    let src := fun x => (insert x (U x)).biUnion
      (ryo.StableCorridors.corridor Q.auxiliary Q.support (5 ^ i))
    let N := t * ((2 ^ k) ^ (5 ^ i) * K *
      ryo.TargetCapacity.ballCapacity (D + K) (5 ^ i))
    let C := (2 ^ k) ^ (5 ^ i) * K *
      ryo.TargetCapacity.ballCapacity (D + K) (5 ^ i)
    let H := max (C * (2 ^ k) * t)
      (max (C * (2 ^ k)) (max ((2 ^ k) * t) (2 ^ k)))
    ∃ (M : State G) (f : Fin n → Fin n),
      M.H = live.H ∧
      M.active = I ∪ (live.active \ R) ∧
      (∀ x, M.supportConflict.degree x ≤
        max ((3 * (D + 1)) * (D + K + 1) * (N + 1))
          ((D + K + 1) * N + (D + K))) ∧
      (∀ x y, M.supportConflict.Adj x y → M.mass x ≤ H * M.mass y) ∧
      (∀ p, p ∉ R → f p = p) ∧
      (∀ p q, live.marked.Adj p q → f p ≠ f q →
        M.marked.Adj (f p) (f q) ∧
        M.mass (f p) ≤ 2 ^ k * M.mass (f q) ∧
        M.mass (f q) ≤ 2 ^ k * M.mass (f p)) ∧
      (∀ p ∈ R, ∀ q, q ∉ R →
        (quotient live.H live.active live.bag).Adj p q →
        q ∈ choice p →
        M.marked.Adj (f p) q ∧
        M.mass q ≤ t * M.mass (f p) ∧
        M.mass (f p) ≤ C * M.mass q) ∧
      (∀ p ∈ live.active, f p ∈ M.active ∧ live.bag p ⊆ M.bag (f p)) ∧
      SixthPhysicalOutput live M R choice src := by
  classical
  let Q := S.preRound τ k B T s
  let P := Q.discard ((Finset.range (scaleCount Q)).biUnion
    (centers Q (5 ^ J) (2 ^ k) B))
  let Z := P.discard (unstableCenters Q P i)
  let bin : Fin n → ℕ := fun z => (Nat.log2 (S.mass z) + s.val) / T
  let R₀ := eligibleZeroSources Q Z (5 ^ i) bin bit
  let choice := highestTargets Q (5 ^ i) bin bit
  let a := 3 * 2 ^ (2 * (D + 1)) * (3 * (D + 1))
  let F := 2 ^ (2 * a + (3 * (D + 1)) * (D + 1))
  let small := smallSources Q R₀ choice ρ F
  let R := R₀ \ small
  let live := Z.discard small
  let I := indices R choice
  let U := others R choice
  let src := fun x => (insert x (U x)).biUnion
    (ryo.StableCorridors.corridor Q.auxiliary Q.support (5 ^ i))
  let B₀ := live.active \ R
  let N := t * ((2 ^ k) ^ (5 ^ i) * K *
    ryo.TargetCapacity.ballCapacity (D + K) (5 ^ i))
  let C := (2 ^ k) ^ (5 ^ i) * K *
    ryo.TargetCapacity.ballCapacity (D + K) (5 ^ i)
  let H := max (C * (2 ^ k) * t)
    (max (C * (2 ^ k)) (max ((2 ^ k) * t) (2 ^ k)))
  dsimp only
  obtain ⟨M, f, hH, hactive, hdeg, hgroup, hB, hfix,
      hOld, hNew, hbagmap, hphysical⟩ :=
    preRound_sixth_merge_selected_links_marked_with_mass S τ hτ k B T s hT hk
      J i D K hi bit hD hcompare hK ρ hρ t ht
  refine ⟨M, f, hH, hactive, hdeg, ?_, hfix,
    (fun p q hpq hne =>
      ⟨(hOld p q hpq hne).1, (hOld p q hpq hne).2.2.2.1,
        (hOld p q hpq hne).2.2.2.2⟩), hNew, hbagmap, hphysical⟩
  have hmGroup (z : Fin n) (hz : z ∈ I) :
      M.mass z = ∑ q ∈ insert z (U z), Q.mass q := by
    rw [(hgroup z hz).2]
    have hznot : z ∉ U z := ((indexed_fibers R choice).1 z hz).2.2
    rw [Finset.sum_insert hznot]
    rfl
  have hmB (z : Fin n) (hz : z ∈ B₀) : M.mass z = Q.mass z :=
    (hB z hz).2
  have hsB (z : Fin n) (hz : z ∈ B₀) : M.support z = Q.support z :=
    (hB z hz).1
  have hBactive : B₀ ⊆ Q.active := by
    intro z hz
    have hzZ : z ∈ Z.active :=
      (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hz).1).1
    have hzP : z ∈ P.active := (Finset.mem_sdiff.mp hzZ).1
    exact (Finset.mem_sdiff.mp hzP).1
  intro x y hxy
  have hxPart : x ∈ I ∨ x ∈ B₀ := by
    have hxact := hxy.2.1
    rw [hactive] at hxact
    exact Finset.mem_union.mp hxact
  have hyPart : y ∈ I ∨ y ∈ B₀ := by
    have hyact := hxy.2.2.1
    rw [hactive] at hyact
    exact Finset.mem_union.mp hyact
  rcases hxPart with hxI | hxB
  · rcases hyPart with hyI | hyB
    · have hov : ¬Disjoint (groupSupport src choice Q.support x)
          (groupSupport src choice Q.support y) := by
        have h := hxy.2.2.2
        rw [(hgroup x hxI).1, (hgroup y hyI).1] at h
        exact h
      have hm := preRound_sixth_group_group_mass_comparison S τ hτ
        k B T s hT hk J i D K bit hD hcompare hK ρ hρ t ht
        x hxI y hyI hxy.1 hov
      rw [← hmGroup x hxI, ← hmGroup y hyI] at hm
      exact hm.trans (Nat.mul_le_mul_right _ (Nat.le_max_left _ _))
    · have hov : ¬Disjoint (groupSupport src choice Q.support x)
          (Q.support y) := by
        have h := hxy.2.2.2
        rw [(hgroup x hxI).1, hsB y hyB] at h
        exact h
      have hm := (preRound_sixth_group_unmerged_mass_comparison S τ hτ
        k B T s hT hk J i D K bit hD hcompare hK ρ hρ t ht
        x hxI y hyB hov).1
      rw [← hmGroup x hxI, ← hmB y hyB] at hm
      have hfac : C * 2 ^ k ≤ H :=
        le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)
      exact hm.trans (Nat.mul_le_mul_right _ hfac)
  · rcases hyPart with hyI | hyB
    · have hov : ¬Disjoint (groupSupport src choice Q.support y)
          (Q.support x) := by
        have h : ¬Disjoint (M.support y) (M.support x) := by
          intro hdisj
          exact hxy.2.2.2 hdisj.symm
        rw [(hgroup y hyI).1, hsB x hxB] at h
        exact h
      have hm := (preRound_sixth_group_unmerged_mass_comparison S τ hτ
        k B T s hT hk J i D K bit hD hcompare hK ρ hρ t ht
        y hyI x hxB hov).2
      rw [← hmB x hxB, ← hmGroup y hyI] at hm
      have hfac : 2 ^ k * t ≤ H :=
        le_trans (le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _))
          (Nat.le_max_right _ _)
      exact hm.trans (Nat.mul_le_mul_right _ hfac)
    · have hQxy : Q.supportConflict.Adj x y := by
        refine ⟨hxy.1, hBactive hxB, hBactive hyB, ?_⟩
        simpa only [hsB x hxB, hsB y hyB] using hxy.2.2.2
      have hm := S.preRound_auxiliary_mass_comparison τ k B T s
        hcompare x y (Or.inl hQxy)
      rw [← hmB x hxB, ← hmB y hyB] at hm
      have hfac : 2 ^ k ≤ H :=
        le_trans (le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))
          (Nat.le_max_right _ _)
      exact hm.trans (Nat.mul_le_mul_right _ hfac)

end ryo.Planar.TargetChoice
end Unit215
section Unit216
-- ryo.EdgeOwner
open SimpleGraph
open scoped Classical
namespace ryo.Planar.BagState

/-- Each endpoint of an edge in the live graph belongs to exactly one active bag. -/
theorem State.edge_source_has_unique_bag
    {n : ℕ} {G : SimpleGraph (Fin n)} (S : State G)
    {u v : Fin n} (huv : S.H.Adj u v) :
    ∃! x : Fin n, x ∈ S.active ∧ u ∈ S.bag x := by
  obtain ⟨hu, _⟩ := S.edge_covered u v huv
  obtain ⟨x, hx, hux⟩ := Finset.mem_biUnion.mp hu
  refine ⟨x, ⟨hx, hux⟩, ?_⟩
  intro y ⟨hy, huy⟩
  exact S.bag_unique hx hy hux huy |>.symm

theorem State.edge_target_has_unique_bag
    {n : ℕ} {G : SimpleGraph (Fin n)} (S : State G)
    {u v : Fin n} (huv : S.H.Adj u v) :
    ∃! y : Fin n, y ∈ S.active ∧ v ∈ S.bag y := by
  exact S.edge_source_has_unique_bag huv.symm

end ryo.Planar.BagState
end Unit216
section Unit217
-- ryo.ResidualPushforward
open SimpleGraph
open scoped Classical
namespace ryo.Planar.BagState

/-- Edge deletion and bag merging cannot create an unmarked crossing edge
when old marks are pushed forward. -/
theorem State.unmarked_cross_edge_reflects
    {n : ℕ} {G : SimpleGraph (Fin n)}
    (S Q : State G) (f : Fin n → Fin n)
    (hH : Q.H ≤ S.H)
    (hactive : ∀ p ∈ S.active, f p ∈ Q.active)
    (hbag : ∀ p ∈ S.active, S.bag p ⊆ Q.bag (f p))
    (hmark : ∀ p q, S.marked.Adj p q → f p ≠ f q →
      Q.marked.Adj (f p) (f q))
    {u v : Fin n} (hres : Q.UnmarkedCrossEdge u v) :
    S.UnmarkedCrossEdge u v := by
  obtain ⟨huv, p, q, hp, hq, hpq, hup, hvq, hnot⟩ := hres
  have hSuv : S.H.Adj u v := hH huv
  obtain ⟨a, ⟨ha, hua⟩, _⟩ := S.edge_source_has_unique_bag hSuv
  obtain ⟨b, ⟨hb, hvb⟩, _⟩ := S.edge_target_has_unique_bag hSuv
  have hfa : f a = p := Q.bag_unique (hactive a ha) hp (hbag a ha hua) hup
  have hfb : f b = q := Q.bag_unique (hactive b hb) hq (hbag b hb hvb) hvq
  have hab : a ≠ b := by
    intro heq
    apply hpq
    calc
      p = f a := hfa.symm
      _ = f b := by rw [heq]
      _ = q := hfb
  have hnotOld : ¬S.marked.Adj a b := by
    intro hmarked
    apply hnot
    rw [← hfa, ← hfb]
    exact hmark a b hmarked (by simpa [hfa, hfb] using hpq)
  exact ⟨hSuv, a, b, ha, hb, hab, hua, hvb, hnotOld⟩

/-- If the old endpoint bags collapse together or their images are marked,
the original edge cannot remain an unmarked crossing edge. -/
theorem State.unmarked_cross_edge_killed_of_mapped_owners
    {n : ℕ} {G : SimpleGraph (Fin n)}
    (S Q : State G) (f : Fin n → Fin n)
    (hactive : ∀ p ∈ S.active, f p ∈ Q.active)
    (hbag : ∀ p ∈ S.active, S.bag p ⊆ Q.bag (f p))
    {u v p q : Fin n}
    (hp : p ∈ S.active) (hq : q ∈ S.active)
    (hup : u ∈ S.bag p) (hvq : v ∈ S.bag q)
    (hkill : f p = f q ∨ Q.marked.Adj (f p) (f q)) :
    ¬ Q.UnmarkedCrossEdge u v := by
  rintro ⟨_, a, b, ha, hb, hab, hua, hvb, hnot⟩
  have hfa : f p = a := Q.bag_unique (hactive p hp) ha (hbag p hp hup) hua
  have hfb : f q = b := Q.bag_unique (hactive q hq) hb (hbag q hq hvq) hvb
  rcases hkill with heq | hmarked
  · exact hab (hfa.symm.trans (heq.trans hfb))
  · exact hnot (by simpa only [hfa, hfb] using hmarked)

/-- A discard cannot create a new unmarked crossing original edge, even
though the discarded active bags have no image in the new active family. -/
theorem State.unmarked_cross_edge_reflects_discard
    {n : ℕ} {G : SimpleGraph (Fin n)}
    (S : State G) (R : Finset (Fin n)) {u v : Fin n}
    (hres : (S.discard R).UnmarkedCrossEdge u v) :
    S.UnmarkedCrossEdge u v := by
  obtain ⟨huv, p, q, hp, hq, hpq, hup, hvq, hnot⟩ := hres
  refine ⟨huv.1, p, q, (Finset.mem_sdiff.mp hp).1,
    (Finset.mem_sdiff.mp hq).1, hpq, hup, hvq, ?_⟩
  intro hm
  exact hnot ⟨hm, hp, hq⟩

/-- The sixth-stage success event, expressed in terms of old endpoint bags,
eliminates a particular original edge from the unmarked crossing residual. -/
theorem State.unmarked_cross_edge_killed_after_discard_merge
    {n : ℕ} {G : SimpleGraph (Fin n)}
    (S M : State G) (R : Finset (Fin n)) (f : Fin n → Fin n)
    (hH : M.H = (S.discard R).H)
    (hactive : ∀ p ∈ (S.discard R).active, f p ∈ M.active)
    (hbag : ∀ p ∈ (S.discard R).active,
      (S.discard R).bag p ⊆ M.bag (f p))
    {u v x y : Fin n}
    (hx : x ∈ S.active) (hy : y ∈ S.active)
    (hu : u ∈ S.bag x) (hv : v ∈ S.bag y)
    (hgood : x ∉ (S.discard R).active ∨
      y ∉ (S.discard R).active ∨ M.marked.Adj (f x) (f y)) :
    ¬ M.UnmarkedCrossEdge u v := by
  rcases hgood with hxout | hyout | hmark
  · have hxR : x ∈ R := by
      by_contra hnot
      exact hxout (Finset.mem_sdiff.mpr ⟨hx, hnot⟩)
    intro hres
    exact S.discard_isolates_bag R hx hxR hu v (hH ▸ hres.1)
  · have hyR : y ∈ R := by
      by_contra hnot
      exact hyout (Finset.mem_sdiff.mpr ⟨hy, hnot⟩)
    intro hres
    exact S.discard_isolates_bag R hy hyR hv u ((hH ▸ hres.1).symm)
  · by_cases hxlive : x ∈ (S.discard R).active
    · by_cases hylive : y ∈ (S.discard R).active
      · exact (S.discard R).unmarked_cross_edge_killed_of_mapped_owners M f
          hactive hbag hxlive hylive hu hv (Or.inr hmark)
      · have hyR : y ∈ R := by
          by_contra hnot
          exact hylive (Finset.mem_sdiff.mpr ⟨hy, hnot⟩)
        intro hres
        exact S.discard_isolates_bag R hy hyR hv u ((hH ▸ hres.1).symm)
    · have hxR : x ∈ R := by
        by_contra hnot
        exact hxlive (Finset.mem_sdiff.mpr ⟨hx, hnot⟩)
      intro hres
      exact S.discard_isolates_bag R hx hxR hu v (hH ▸ hres.1)

end ryo.Planar.BagState
end Unit217
section Unit218
-- ryo.ResidualPreRound
open SimpleGraph
open scoped Classical
namespace ryo.Planar.BagState

theorem State.unmarked_cross_edge_reflects_cutLinks
    {n : ℕ} {G : SimpleGraph (Fin n)}
    (S : State G) (K : Set (Sym2 (Fin n))) {u v : Fin n}
    (hres : (S.cutLinks K).UnmarkedCrossEdge u v) :
    S.UnmarkedCrossEdge u v := by
  obtain ⟨huv, p, q, hp, hq, hpq, hup, hvq, hnot⟩ := hres
  have hparts := SimpleGraph.deleteEdges_adj.mp huv
  refine ⟨hparts.1, p, q, hp, hq, hpq, hup, hvq, ?_⟩
  intro hm
  have hnotK : s(p, q) ∉ K := by
    intro hk
    exact hparts.2 ((S.cutLinksEdges_iff K hp hq hup hvq).mpr hk)
  exact hnot (SimpleGraph.deleteEdges_adj.mpr ⟨hm, hnotK⟩)

theorem State.unmarked_cross_edge_reflects_markComparable
    {n : ℕ} {G : SimpleGraph (Fin n)}
    (S : State G) (k : ℕ)
    (hcomp : ∀ p q, S.marked.Adj p q →
      S.mass p ≤ S.mass q * 2 ^ k)
    {u v : Fin n}
    (hres : (S.markComparable k).UnmarkedCrossEdge u v) :
    S.UnmarkedCrossEdge u v := by
  obtain ⟨huv, p, q, hp, hq, hpq, hup, hvq, hnot⟩ := hres
  refine ⟨huv, p, q, hp, hq, hpq, hup, hvq, ?_⟩
  intro hm
  exact hnot (S.markComparable_preserves_old_marks k hcomp hm)

/-- Old comparable marks cannot turn into newly unmarked original edges
through the first four pre-round updates. -/
theorem State.unmarked_cross_edge_reflects_preRound
    {n : ℕ} {G : SimpleGraph (Fin n)}
    (S : State G) (τ : ℝ) (k B T : ℕ) (s : Fin T)
    (hcomp : ∀ p q, S.marked.Adj p q →
      S.mass p ≤ S.mass q * 2 ^ k)
    {u v : Fin n}
    (hres : (S.preRound τ k B T s).UnmarkedCrossEdge u v) :
    S.UnmarkedCrossEdge u v := by
  let X := S.cutLinks (S.lightPairs τ)
  let Y := X.cutGap k B
  let Z := Y.markComparable k
  have hZ : Z.UnmarkedCrossEdge u v :=
    Z.unmarked_cross_edge_reflects_discard
      (ryo.Planar.BinBoundary.logBoundaryBags Z T k s) hres
  have hYcomp : ∀ p q, Y.marked.Adj p q →
      Y.mass p ≤ Y.mass q * 2 ^ k := by
    intro p q hm
    have hXmark : X.marked.Adj p q := (SimpleGraph.deleteEdges_adj.mp hm).1
    have hSmark : S.marked.Adj p q := (SimpleGraph.deleteEdges_adj.mp hXmark).1
    simpa [Y, X, State.cutGap_mass, State.cutLinks_mass] using hcomp p q hSmark
  have hY : Y.UnmarkedCrossEdge u v :=
    Y.unmarked_cross_edge_reflects_markComparable k hYcomp hZ
  have hX : X.UnmarkedCrossEdge u v :=
    X.unmarked_cross_edge_reflects_cutLinks (gapPairs X (2 ^ k) B) hY
  exact S.unmarked_cross_edge_reflects_cutLinks (S.lightPairs τ) hX

end ryo.Planar.BagState
end Unit218
section Unit219
-- ryo.TargetMarkNormalization
open Finset SimpleGraph
open scoped Classical
namespace ryo.Planar.TargetChoice
open ryo.Planar.BagState
open ryo.Planar.ChoiceFamily
open ryo.Planar.ExceptionalActualCenters

/-- A uniform post-merge mass window retains every surviving old mark and
every newly selected mark, while putting all output marks under one bound. -/
theorem preRound_sixth_normalized_marking
    {n : ℕ} {G : SimpleGraph (Fin n)}
    (S : State G) (τ : ℝ) (hτ : 0 < τ)
    (k B T : ℕ) (s : Fin T) (hT : 0 < T) (hk : k < T)
    (J i D K : ℕ) (hi : i < J) (bit : ℕ → Bool)
    (hD : ∀ x, S.supportConflict.degree x ≤ D)
    (hcompare : ∀ x y, S.supportConflict.Adj x y →
      S.mass x ≤ S.mass y * 2 ^ k)
    (hmarkCompare : ∀ x y, S.marked.Adj x y →
      S.mass x ≤ S.mass y * 2 ^ k)
    (hK : (2 ^ k : ℝ) ≤ (K : ℝ) * τ)
    (ρ : ℝ) (hρ : 0 < ρ) (t : ℕ)
    (ht :
      let a := 3 * 2 ^ (2 * (D + 1)) * (3 * (D + 1))
      let F := 2 ^ (2 * a + (3 * (D + 1)) * (D + 1))
      ((2 ^ T * F : ℕ) : ℝ) ≤ ρ * (t : ℝ))
    (k' : ℕ) (hOld : 2 ^ k ≤ 2 ^ k')
    (hTarget : t ≤ 2 ^ k')
    (hGroup : (2 ^ k) ^ (5 ^ i) * K *
      ryo.TargetCapacity.ballCapacity (D + K) (5 ^ i) ≤ 2 ^ k')
    (hConflict :
      let C := (2 ^ k) ^ (5 ^ i) * K *
        ryo.TargetCapacity.ballCapacity (D + K) (5 ^ i)
      let H := max (C * (2 ^ k) * t)
        (max (C * (2 ^ k)) (max ((2 ^ k) * t) (2 ^ k)))
      H ≤ 2 ^ k') :
    let Q := S.preRound τ k B T s
    let P := Q.discard ((Finset.range (scaleCount Q)).biUnion
      (centers Q (5 ^ J) (2 ^ k) B))
    let Z := P.discard (unstableCenters Q P i)
    let bin : Fin n → ℕ := fun z => (Nat.log2 (S.mass z) + s.val) / T
    let R₀ := eligibleZeroSources Q Z (5 ^ i) bin bit
    let choice := highestTargets Q (5 ^ i) bin bit
    let a := 3 * 2 ^ (2 * (D + 1)) * (3 * (D + 1))
    let F := 2 ^ (2 * a + (3 * (D + 1)) * (D + 1))
    let small := smallSources Q R₀ choice ρ F
    let R := R₀ \ small
    let live := Z.discard small
    let I := indices R choice
    let U := others R choice
    let src := fun x => (insert x (U x)).biUnion
      (ryo.StableCorridors.corridor Q.auxiliary Q.support (5 ^ i))
    let N₀ := t * ((2 ^ k) ^ (5 ^ i) * K *
      ryo.TargetCapacity.ballCapacity (D + K) (5 ^ i))
    ∃ (N : State G) (f : Fin n → Fin n),
      N.H = live.H ∧
      N.active = I ∪ (live.active \ R) ∧
      (∀ x, N.supportConflict.degree x ≤
        max ((3 * (D + 1)) * (D + K + 1) * (N₀ + 1))
          ((D + K + 1) * N₀ + (D + K))) ∧
      (∀ x y, N.supportConflict.Adj x y →
        N.mass x ≤ N.mass y * 2 ^ k') ∧
      (∀ x y, N.marked.Adj x y → N.mass x ≤ N.mass y * 2 ^ k') ∧
      (∀ p, p ∉ R → f p = p) ∧
      (∀ p q, live.marked.Adj p q → f p ≠ f q →
        N.marked.Adj (f p) (f q)) ∧
      (∀ p ∈ R, ∀ q, q ∉ R →
        (quotient live.H live.active live.bag).Adj p q →
        q ∈ choice p → N.marked.Adj (f p) q) ∧
      (∀ p ∈ live.active, f p ∈ N.active ∧
        live.bag p ⊆ N.bag (f p)) ∧
      (∀ u v, N.UnmarkedCrossEdge u v →
        Z.UnmarkedCrossEdge u v ∧ S.UnmarkedCrossEdge u v) ∧
      SixthPhysicalOutput live N R choice src ∧
      (∀ x y, N.marked.Adj x y ↔
        (quotient N.H N.active N.bag).Adj x y ∧
          N.mass x ≤ N.mass y * 2 ^ k' ∧
          N.mass y ≤ N.mass x * 2 ^ k') := by
  classical
  let Q := S.preRound τ k B T s
  let P := Q.discard ((Finset.range (scaleCount Q)).biUnion
    (centers Q (5 ^ J) (2 ^ k) B))
  let Z := P.discard (unstableCenters Q P i)
  let bin : Fin n → ℕ := fun z => (Nat.log2 (S.mass z) + s.val) / T
  let R₀ := eligibleZeroSources Q Z (5 ^ i) bin bit
  let choice := highestTargets Q (5 ^ i) bin bit
  let a := 3 * 2 ^ (2 * (D + 1)) * (3 * (D + 1))
  let F := 2 ^ (2 * a + (3 * (D + 1)) * (D + 1))
  let small := smallSources Q R₀ choice ρ F
  let R := R₀ \ small
  let live := Z.discard small
  let I := indices R choice
  let U := others R choice
  let src := fun x => (insert x (U x)).biUnion
    (ryo.StableCorridors.corridor Q.auxiliary Q.support (5 ^ i))
  let N₀ := t * ((2 ^ k) ^ (5 ^ i) * K *
    ryo.TargetCapacity.ballCapacity (D + K) (5 ^ i))
  let C := (2 ^ k) ^ (5 ^ i) * K *
    ryo.TargetCapacity.ballCapacity (D + K) (5 ^ i)
  let H := max (C * (2 ^ k) * t)
    (max (C * (2 ^ k)) (max ((2 ^ k) * t) (2 ^ k)))
  dsimp only at hConflict ⊢
  obtain ⟨M, f, hH, hactive, hdegree, hmassConflict, hfix, hOldMarks,
      hNewMarks, hbagmap, hphysical⟩ :=
    preRound_sixth_combined_mass_invariant S τ hτ k B T s
      hT hk J i D K hi bit hD hcompare hK ρ hρ t ht
  let N : State G := M.markComparable k'
  have hOldNorm : ∀ p q, live.marked.Adj p q → f p ≠ f q →
      N.marked.Adj (f p) (f q) := by
    intro p q hpq hne
    obtain ⟨hm, hratio, hratio'⟩ := hOldMarks p q hpq hne
    apply (M.markComparable_marked_iff k' (f p) (f q)).mpr
    refine ⟨M.marks hm, ?_, ?_⟩
    · calc
        M.mass (f p) ≤ 2 ^ k * M.mass (f q) := hratio
        _ ≤ 2 ^ k' * M.mass (f q) := Nat.mul_le_mul_right _ hOld
        _ = M.mass (f q) * 2 ^ k' := by ac_rfl
    · calc
        M.mass (f q) ≤ 2 ^ k * M.mass (f p) := hratio'
        _ ≤ 2 ^ k' * M.mass (f p) := Nat.mul_le_mul_right _ hOld
        _ = M.mass (f p) * 2 ^ k' := by ac_rfl
  refine ⟨N, f, hH, hactive, hdegree, ?_, ?_, hfix, hOldNorm, ?_,
    hbagmap, ?_, ?_, ?_⟩
  · intro x y hxy
    have hxyM : M.supportConflict.Adj x y := hxy
    calc
      N.mass x ≤ H * M.mass y := hmassConflict x y hxyM
      _ ≤ 2 ^ k' * M.mass y := Nat.mul_le_mul_right _ hConflict
      _ = N.mass y * 2 ^ k' := by ac_rfl
  · intro x y hxy
    exact ((M.markComparable_marked_iff k' x y).mp hxy).2.1
  · intro p hp q hq hpq hchoice
    obtain ⟨hm, hqMass, hpMass⟩ := hNewMarks p hp q hq hpq hchoice
    apply (M.markComparable_marked_iff k' (f p) q).mpr
    refine ⟨M.marks hm, ?_, ?_⟩
    · calc
        M.mass (f p) ≤ ((2 ^ k) ^ (5 ^ i) * K *
            ryo.TargetCapacity.ballCapacity (D + K) (5 ^ i)) *
            M.mass q := hpMass
        _ ≤ 2 ^ k' * M.mass q := Nat.mul_le_mul_right _ hGroup
        _ = M.mass q * 2 ^ k' := by ac_rfl
    · calc
        M.mass q ≤ t * M.mass (f p) := hqMass
        _ ≤ 2 ^ k' * M.mass (f p) := Nat.mul_le_mul_right _ hTarget
        _ = M.mass (f p) * 2 ^ k' := by ac_rfl
  · intro u v hres
    have hLive : live.UnmarkedCrossEdge u v :=
      live.unmarked_cross_edge_reflects N f
        (by change M.H ≤ live.H; rw [hH])
        (fun p hp => (hbagmap p hp).1)
        (fun p hp => (hbagmap p hp).2)
        hOldNorm hres
    have hZ : Z.UnmarkedCrossEdge u v :=
      Z.unmarked_cross_edge_reflects_discard small hLive
    have hP : P.UnmarkedCrossEdge u v :=
      P.unmarked_cross_edge_reflects_discard (unstableCenters Q P i) hZ
    have hQ : Q.UnmarkedCrossEdge u v :=
      Q.unmarked_cross_edge_reflects_discard
        ((Finset.range (scaleCount Q)).biUnion
          (centers Q (5 ^ J) (2 ^ k) B)) hP
    exact ⟨hZ, S.unmarked_cross_edge_reflects_preRound
      τ k B T s hmarkCompare hQ⟩
  · exact sixthPhysicalOutput_markComparable live M R choice src k' hphysical
  · intro x y
    exact M.markComparable_marked_iff k' x y

end ryo.Planar.TargetChoice
end Unit219
section Unit220
-- ryo.TargetGoodBit
open Finset SimpleGraph
open scoped Classical BigOperators
namespace ryo.Planar.TargetChoice
open ryo.Planar.BagState
open ryo.Planar.ExceptionalActualCenters

/-- A surviving source with bit zero and a visible one-bit target whose bin
is the only one-bit target bin is eligible, and the target is selected. -/
theorem good_bits_choose_target
    {n : ℕ} {G : SimpleGraph (Fin n)}
    (Q Z : State G) (r : ℕ) (bin : Fin n → ℕ) (bit : ℕ → Bool)
    (x y : Fin n)
    (hx : x ∈ Z.active)
    (hy : y ∈ ryo.StableTargets.targets Q.auxiliary (upward Q) r x)
    (hzero : bit (bin x) = false)
    (hone : bit (bin y) = true)
    (hunique : ∀ z ∈ ryo.StableTargets.targets Q.auxiliary
      (upward Q) r x, bit (bin z) = true → bin z = bin y) :
    x ∈ eligibleZeroSources Q Z r bin bit ∧
      y ∈ highestTargets Q r bin bit x := by
  have hchosen := highestTargets_contains_of_unique_on_bit_bin
    Q r bin bit x y hy hone hunique
  constructor
  · apply Finset.mem_filter.mpr
    refine ⟨hx, hzero, ?_⟩
    exact (highestTargets_spec Q r bin bit x).1 ⟨y, hchosen⟩
  · exact hchosen

end ryo.Planar.TargetChoice
end Unit220
section Unit221
-- ryo.TargetGoodBitDiscard
open Finset SimpleGraph
open scoped Classical BigOperators
namespace ryo.Planar.TargetChoice
open ryo.Planar.BagState
open ryo.Planar.ExceptionalActualCenters

/-- The sixth discard either deletes a good-bit source or retains it with
its chosen target. This is a deterministic dichotomy before edge marking. -/
theorem good_bits_deleted_or_retained
    {n : ℕ} {G : SimpleGraph (Fin n)}
    (Q Z : State G) (r : ℕ) (bin : Fin n → ℕ) (bit : ℕ → Bool)
    (ρ : ℝ) (F : ℕ) (x y : Fin n)
    (hx : x ∈ Z.active)
    (hy : y ∈ ryo.StableTargets.targets Q.auxiliary (upward Q) r x)
    (hzero : bit (bin x) = false)
    (hone : bit (bin y) = true)
    (hunique : ∀ z ∈ ryo.StableTargets.targets Q.auxiliary
      (upward Q) r x, bit (bin z) = true → bin z = bin y) :
    let R₀ := eligibleZeroSources Q Z r bin bit
    let choice := highestTargets Q r bin bit
    let small := smallSources Q R₀ choice ρ F
    let R := R₀ \ small
    let live := Z.discard small
    x ∉ live.active ∨ (x ∈ R ∧ y ∈ choice x) := by
  classical
  let R₀ := eligibleZeroSources Q Z r bin bit
  let choice := highestTargets Q r bin bit
  let small := smallSources Q R₀ choice ρ F
  let R := R₀ \ small
  let live := Z.discard small
  dsimp only
  have hgood := good_bits_choose_target Q Z r bin bit x y hx hy
    hzero hone hunique
  by_cases hs : x ∈ small
  · left
    intro hxlive
    exact (Finset.mem_sdiff.mp hxlive).2 hs
  · right
    exact ⟨Finset.mem_sdiff.mpr ⟨hgood.1, hs⟩, hgood.2⟩

end ryo.Planar.TargetChoice
end Unit221
section Unit223
-- ryo.TargetDiscardLink
open Finset SimpleGraph
open scoped Classical
namespace ryo.Planar.BagState

theorem discard_quotient_adj_of_survivors
    {n : ℕ} {G : SimpleGraph (Fin n)} (S : State G)
    (R : Finset (Fin n)) {x y : Fin n}
    (hxy : (quotient S.H S.active S.bag).Adj x y)
    (hx : x ∈ (S.discard R).active)
    (hy : y ∈ (S.discard R).active) :
    (quotient (S.discard R).H (S.discard R).active
      (S.discard R).bag).Adj x y := by
  obtain ⟨hne, _, _, u, hu, v, hv, huv⟩ := hxy
  exact ⟨hne, hx, hy, u, hu, v, hv,
    ⟨huv, Finset.mem_biUnion.mpr ⟨x, hx, hu⟩,
      Finset.mem_biUnion.mpr ⟨y, hy, hv⟩⟩⟩

end ryo.Planar.BagState

namespace ryo.Planar.TargetChoice
open ryo.Planar.BagState
open ryo.Planar.ExceptionalActualCenters

theorem good_bits_direct_link_progress
    {n : ℕ} {G : SimpleGraph (Fin n)}
    (Q Z : State G) (r : ℕ) (bin : Fin n → ℕ) (bit : ℕ → Bool)
    (ρ : ℝ) (F : ℕ) (x y : Fin n)
    (hxy : (quotient Z.H Z.active Z.bag).Adj x y)
    (hy : y ∈ ryo.StableTargets.targets Q.auxiliary (upward Q) r x)
    (hzero : bit (bin x) = false)
    (hone : bit (bin y) = true)
    (hunique : ∀ z ∈ ryo.StableTargets.targets Q.auxiliary
      (upward Q) r x, bit (bin z) = true → bin z = bin y) :
    let R₀ := eligibleZeroSources Q Z r bin bit
    let choice := highestTargets Q r bin bit
    let small := smallSources Q R₀ choice ρ F
    let R := R₀ \ small
    let live := Z.discard small
    x ∉ live.active ∨ y ∉ live.active ∨
      (x ∈ R ∧ y ∉ R ∧ y ∈ choice x ∧
        (quotient live.H live.active live.bag).Adj x y) := by
  classical
  let R₀ := eligibleZeroSources Q Z r bin bit
  let choice := highestTargets Q r bin bit
  let small := smallSources Q R₀ choice ρ F
  let R := R₀ \ small
  let live := Z.discard small
  dsimp only
  by_cases hxLive : x ∈ live.active
  · by_cases hyLive : y ∈ live.active
    · right; right
      have hgood := good_bits_deleted_or_retained Q Z r bin bit ρ F x y
        hxy.2.1 hy hzero hone hunique
      have hpair : x ∈ R ∧ y ∈ choice x :=
        (hgood.resolve_left (by simpa only [live] using (not_not_intro hxLive)))
      have hyR : y ∉ R := by
        intro hyR
        have hyR₀ : y ∈ R₀ := (Finset.mem_sdiff.mp hyR).1
        have hyZero : bit (bin y) = false :=
          (Finset.mem_filter.mp hyR₀).2.1
        simp [hone] at hyZero
      exact ⟨hpair.1, hyR, hpair.2,
        discard_quotient_adj_of_survivors Z small hxy hxLive hyLive⟩
    · exact Or.inr (Or.inl hyLive)
  · exact Or.inl hxLive

theorem good_bits_direct_link_mark_or_delete
    {n : ℕ} {G : SimpleGraph (Fin n)}
    (Q Z M : State G) (r : ℕ) (bin : Fin n → ℕ) (bit : ℕ → Bool)
    (ρ : ℝ) (F : ℕ) (f : Fin n → Fin n) (x y : Fin n)
    (hmark :
      let R₀ := eligibleZeroSources Q Z r bin bit
      let choice := highestTargets Q r bin bit
      let small := smallSources Q R₀ choice ρ F
      let R := R₀ \ small
      let live := Z.discard small
      ∀ p ∈ R, ∀ q, q ∉ R →
        (quotient live.H live.active live.bag).Adj p q →
        q ∈ choice p → M.marked.Adj (f p) q)
    (hxy : (quotient Z.H Z.active Z.bag).Adj x y)
    (hy : y ∈ ryo.StableTargets.targets Q.auxiliary (upward Q) r x)
    (hzero : bit (bin x) = false)
    (hone : bit (bin y) = true)
    (hunique : ∀ z ∈ ryo.StableTargets.targets Q.auxiliary
      (upward Q) r x, bit (bin z) = true → bin z = bin y) :
    let R₀ := eligibleZeroSources Q Z r bin bit
    let choice := highestTargets Q r bin bit
    let small := smallSources Q R₀ choice ρ F
    let live := Z.discard small
    x ∉ live.active ∨ y ∉ live.active ∨ M.marked.Adj (f x) y := by
  classical
  dsimp only at hmark ⊢
  have h := good_bits_direct_link_progress Q Z r bin bit ρ F x y
    hxy hy hzero hone hunique
  rcases h with hx | hy | ⟨hxR, hyR, hyChoice, hxyLive⟩
  · exact Or.inl hx
  · exact Or.inr (Or.inl hy)
  · exact Or.inr (Or.inr (hmark x hxR y hyR hxyLive hyChoice))

end ryo.Planar.TargetChoice
end Unit223
section Unit224
-- ryo.TargetUpwardSurvival
open Finset SimpleGraph
open scoped Classical
namespace ryo.Planar.TargetChoice
open ryo.Planar.BagState
open ryo.Planar.ExceptionalActualCenters

theorem upward_lift_discard {n : ℕ} {G : SimpleGraph (Fin n)}
    (S : State G) (R : Finset (Fin n)) (x y : Fin n)
    (hxy : upward (S.discard R) x y) : upward S x y := by
  obtain ⟨⟨hne, hx, hy, u, hu, v, hv, huv⟩, hnot, hlt⟩ := hxy
  have hS : (quotient S.H S.active S.bag).Adj x y :=
    ⟨hne, (Finset.mem_sdiff.mp hx).1, (Finset.mem_sdiff.mp hy).1,
      u, hu, v, hv, huv.1⟩
  have hnS : ¬ S.marked.Adj x y := by
    intro hm
    exact hnot ((S.discard_marked_iff R x y).mpr ⟨hm, hx, hy⟩)
  exact ⟨hS, hnS, hlt⟩

theorem surviving_upward_direct_visible
    {n : ℕ} {G : SimpleGraph (Fin n)}
    (Q : State G) (E U : Finset (Fin n)) (r : ℕ) (x y : Fin n)
    (hxy : upward ((Q.discard E).discard U) x y) :
    y ∈ ryo.StableTargets.targets Q.auxiliary (upward Q) r x := by
  have hQ : upward Q x y :=
    upward_lift_discard Q E x y
      (upward_lift_discard (Q.discard E) U x y hxy)
  exact ⟨x,
    ryo.StableTargets.within_mono
      (ryo.StableTargets.within_refl Q.auxiliary x) (Nat.zero_le r),
    hQ⟩

end ryo.Planar.TargetChoice
end Unit224
section Unit226
-- ryo.TargetLocalProbability
open Finset SimpleGraph
open scoped Classical BigOperators
namespace ryo.Planar.TargetChoice
open ryo.Planar.BagState
open ryo.Planar.ExceptionalActualCenters

end ryo.Planar.TargetChoice

namespace ryo.Planar.TargetChoice
open ryo.Planar.BagState
open ryo.Planar.ExceptionalActualCenters

theorem finite_visible_good_bit_fraction
    {n : ℕ} {G : SimpleGraph (Fin n)}
    (Q : State G) (r : ℕ) (bin : Fin n → ℕ)
    (U : Finset ℕ) (hU : (Finset.univ.image bin) ⊆ U)
    (x y : Fin n)
    (hy : y ∈ ryo.StableTargets.targets Q.auxiliary (upward Q) r x)
    (hneq : bin x ≠ bin y) (k : ℕ)
    (hcard : ((ryo.StableScaleCount.targetsAt Q.auxiliary
      (upward Q) r x).image bin).card ≤ k) :
    let W := {b : ℕ // b ∈ U}
    2 ^ U.card ≤ 2 ^ (k + 1) *
      ((Finset.univ.powerset).filter (fun bits : Finset W =>
        let bit := finiteBinBits U bits
        bit (bin x) = false ∧ bit (bin y) = true ∧
          ∀ z ∈ ryo.StableTargets.targets Q.auxiliary
            (upward Q) r x, bit (bin z) = true → bin z = bin y)).card := by
  classical
  let A := ryo.StableScaleCount.targetsAt Q.auxiliary (upward Q) r x
  let I := A.image bin
  let W := {b : ℕ // b ∈ U}
  have hI : I ⊆ U := by
    intro b hb
    obtain ⟨z, _, rfl⟩ := Finset.mem_image.mp hb
    exact hU (Finset.mem_image.mpr ⟨z, Finset.mem_univ _, rfl⟩)
  have hsrc : bin x ∈ U := hU (Finset.mem_image.mpr ⟨x, Finset.mem_univ _, rfl⟩)
  have hyA : y ∈ A := by
    simpa only [A, ryo.StableScaleCount.targetsAt, Finset.mem_filter,
      Finset.mem_univ, true_and] using hy
  have htgt : bin y ∈ I := Finset.mem_image.mpr ⟨y, hyA, rfl⟩
  have hcount := finite_bin_event_fraction U I (bin x) (bin y)
    hI hsrc htgt hneq k hcard
  let IW : Finset W := I.attach.image
    (fun b : {z : ℕ // z ∈ I} => (⟨b.val, hI b.property⟩ : W))
  let srcW : W := ⟨bin x, hsrc⟩
  let tgtW : W := ⟨bin y, hI htgt⟩
  let event := (Finset.univ.powerset).filter (fun bits : Finset W =>
    srcW ∉ bits ∧ tgtW ∈ bits ∧
      ∀ b ∈ IW, b ≠ tgtW → b ∉ bits)
  let good := (Finset.univ.powerset).filter (fun bits : Finset W =>
    let bit := finiteBinBits U bits
    bit (bin x) = false ∧ bit (bin y) = true ∧
      ∀ z ∈ ryo.StableTargets.targets Q.auxiliary
        (upward Q) r x, bit (bin z) = true → bin z = bin y)
  have hsub : event ⊆ good := by
    intro bits hbits
    obtain ⟨hpow, hevent⟩ := Finset.mem_filter.mp hbits
    have hgood := finite_bin_event_good_bits U I (bin x) (bin y)
      hI hsrc htgt bits hevent
    apply Finset.mem_filter.mpr
    refine ⟨hpow, hgood.1, hgood.2.1, ?_⟩
    intro z hz hzon
    have hzA : z ∈ A := by
      simpa only [A, ryo.StableScaleCount.targetsAt, Finset.mem_filter,
        Finset.mem_univ, true_and] using hz
    exact hgood.2.2 (bin z) (Finset.mem_image.mpr ⟨z, hzA, rfl⟩) hzon
  exact hcount.trans (Nat.mul_le_mul_left _ (Finset.card_le_card hsub))

end ryo.Planar.TargetChoice
end Unit226
section Unit229
-- ryo.TargetBinIndependent
open Finset SimpleGraph
open scoped Classical
namespace ryo.Planar.TargetChoice
open ryo.Planar.BagState
open ryo.Planar.ExceptionalActualCenters

theorem image_card_le_of_adj_same_bin {n : ℕ}
    (C : SimpleGraph (Fin n)) (P : Finset (Fin n)) (bin : Fin n → ℕ)
    (k : ℕ)
    (hbin : ∀ x y, C.Adj x y → bin x = bin y)
    (hsmall : ∀ I : Finset (Fin n), I ⊆ P →
      C.IsIndepSet (I : Set (Fin n)) → I.card ≤ k) :
    (P.image bin).card ≤ k := by
  classical
  let W := {b : ℕ // b ∈ P.image bin}
  have hrep : ∀ b : W, ∃ y ∈ P, bin y = b.val := by
    intro b
    exact Finset.mem_image.mp b.property
  let rep : W → Fin n := fun b => Classical.choose (hrep b)
  have hrepP : ∀ b : W, rep b ∈ P := fun b => (Classical.choose_spec (hrep b)).1
  have hrepBin : ∀ b : W, bin (rep b) = b.val :=
    fun b => (Classical.choose_spec (hrep b)).2
  have hinj : Function.Injective rep := by
    intro a b hab
    apply Subtype.ext
    calc
      a.val = bin (rep a) := (hrepBin a).symm
      _ = bin (rep b) := by rw [hab]
      _ = b.val := hrepBin b
  let I : Finset (Fin n) := Finset.univ.image rep
  have hIP : I ⊆ P := by
    intro y hy
    obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hy
    exact hrepP b
  have hind : C.IsIndepSet (I : Set (Fin n)) := by
    intro a ha b hb hab
    intro hadj
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hb
    have heq := hbin (rep x) (rep y) hadj
    have hxy : x = y := Subtype.ext ((hrepBin x).symm.trans (heq.trans (hrepBin y)))
    subst y
    exact hab rfl
  have hIcard : I.card = (P.image bin).card := by
    rw [Finset.card_image_of_injective _ hinj]
    simp [W]
  rw [← hIcard]
  exact hsmall I hIP hind

theorem visible_target_bins_card_le_three {n : ℕ} {G : SimpleGraph (Fin n)}
    (Q : State G) (J A B r : ℕ) (hr : r ≤ 5 ^ J)
    (hA : 1 ≤ A)
    (hlocal : ∀ z t, Q.auxiliary.Adj z t → Q.mass z ≤ A * Q.mass t)
    (hheavy : ∀ z y, upward Q z y → B * Q.mass z ≤ Q.mass y)
    (bin : Fin n → ℕ)
    (hbin : ∀ z y, Q.supportConflict.Adj z y → bin z = bin y)
    (x : Fin n)
    (hx : x ∈ (Q.discard ((Finset.range (scaleCount Q)).biUnion
      (centers Q (5 ^ J) A B))).active) :
    ((ryo.StableScaleCount.targetsAt Q.auxiliary (upward Q) r x).image bin).card ≤ 3 := by
  let P := ryo.StableScaleCount.targetsAt Q.auxiliary (upward Q) r x
  apply image_card_le_of_adj_same_bin Q.supportConflict P bin 3 hbin
  intro I hsub hind
  apply survivor_independent_target_card_le_three Q J A B hA hlocal hheavy x hx I
  · exact hsub.trans (ryo.StableScaleCount.targetsAt_mono Q.auxiliary
      (upward Q) r (5 ^ J) x hr)
  · exact hind

theorem preRound_visible_target_bins_card_le_three
    {n : ℕ} {G : SimpleGraph (Fin n)}
    (S : State G) (τ : ℝ) (k B T : ℕ) (s : Fin T)
    (J i : ℕ) (hi : i < J) (hT : 0 < T) (hk : k < T)
    (hcompare : ∀ z y, S.supportConflict.Adj z y →
      S.mass z ≤ S.mass y * 2 ^ k)
    (x : Fin n)
    (hx : x ∈ ((S.preRound τ k B T s).discard
      ((Finset.range (scaleCount (S.preRound τ k B T s))).biUnion
        (centers (S.preRound τ k B T s) (5 ^ J) (2 ^ k) B))).active) :
    let Q := S.preRound τ k B T s
    let bin : Fin n → ℕ := fun z => (Nat.log2 (S.mass z) + s.val) / T
    ((ryo.StableScaleCount.targetsAt Q.auxiliary (upward Q) (5 ^ i) x).image bin).card ≤ 3 := by
  let Q := S.preRound τ k B T s
  let bin : Fin n → ℕ := fun z => (Nat.log2 (S.mass z) + s.val) / T
  dsimp only
  have hr : 5 ^ i ≤ 5 ^ J := pow_le_pow_right₀ (by omega) (Nat.le_of_lt hi)
  have hlocal : ∀ z y, Q.auxiliary.Adj z y → Q.mass z ≤ 2 ^ k * Q.mass y :=
    S.preRound_auxiliary_mass_comparison τ k B T s hcompare
  have hheavy : ∀ z y, upward Q z y → B * Q.mass z ≤ Q.mass y := by
    intro z y hzy
    have h := S.preRound_unmarked_heavy τ k B T s hzy.1 hzy.2.1
    have hle : Q.mass z ≤ Q.mass y := Nat.le_of_lt hzy.2.2
    have hz : Q.mass z = S.mass z := rfl
    have hy : Q.mass y = S.mass y := rfl
    rw [← hz, ← hy] at h
    rw [min_eq_left hle, max_eq_right hle] at h
    exact h
  have hbin : ∀ z y, Q.supportConflict.Adj z y → bin z = bin y := by
    intro z y hzy
    exact S.preRound_auxiliary_same_bin τ k B T s hT hk hcompare (Or.inl hzy)
  exact visible_target_bins_card_le_three Q J (2 ^ k) B (5 ^ i) hr
    Nat.one_le_two_pow hlocal hheavy bin hbin x hx

end ryo.Planar.TargetChoice
end Unit229
section Unit230
-- ryo.TargetFixedRoundGuarded
open Finset SimpleGraph
open scoped Classical
namespace ryo.Planar.TargetChoice
open ryo.Planar.BagState
open ryo.Planar.ExceptionalActualCenters

/-- One common outcome state per bit subset, independent of the link. -/
theorem fixed_round_direct_link_fraction_guarded
    {n : ℕ} {G : SimpleGraph (Fin n)}
    (Q Z : State G) (r : ℕ) (bin : Fin n → ℕ)
    (U : Finset ℕ) (hU : (Finset.univ.image bin) ⊆ U)
    (ρ : ℝ) (F : ℕ)
    (M : Finset {b : ℕ // b ∈ U} → State G)
    (f : Finset {b : ℕ // b ∈ U} → Fin n → Fin n)
    (hmark : ∀ bits,
      let bit := finiteBinBits U bits
      let R₀ := eligibleZeroSources Q Z r bin bit
      let choice := highestTargets Q r bin bit
      let small := smallSources Q R₀ choice ρ F
      let R := R₀ \ small
      let live := Z.discard small
      ∀ p ∈ R, ∀ q, q ∉ R →
        (quotient live.H live.active live.bag).Adj p q →
        q ∈ choice p → (M bits).marked.Adj (f bits p) q)
    (x y : Fin n)
    (hxy : (quotient Z.H Z.active Z.bag).Adj x y)
    (hy : y ∈ ryo.StableTargets.targets Q.auxiliary (upward Q) r x)
    (hneq : bin x ≠ bin y) (k : ℕ)
    (hcard : ((ryo.StableScaleCount.targetsAt Q.auxiliary
      (upward Q) r x).image bin).card ≤ k) :
    let W := {b : ℕ // b ∈ U}
    2 ^ U.card ≤ 2 ^ (k + 1) *
      ((Finset.univ.powerset).filter (fun bits : Finset W =>
        let bit := finiteBinBits U bits
        let R₀ := eligibleZeroSources Q Z r bin bit
        let choice := highestTargets Q r bin bit
        let small := smallSources Q R₀ choice ρ F
        let live := Z.discard small
        x ∉ live.active ∨ y ∉ live.active ∨
          (y ∉ R₀ \ small ∧ (M bits).marked.Adj (f bits x) y))).card := by
  classical
  let W := {b : ℕ // b ∈ U}
  dsimp only
  have hgood := finite_visible_good_bit_fraction Q r bin U hU x y
    hy hneq k hcard
  let good := (Finset.univ.powerset).filter (fun bits : Finset W =>
    let bit := finiteBinBits U bits
    bit (bin x) = false ∧ bit (bin y) = true ∧
      ∀ z ∈ ryo.StableTargets.targets Q.auxiliary
        (upward Q) r x, bit (bin z) = true → bin z = bin y)
  let success := (Finset.univ.powerset).filter (fun bits : Finset W =>
    let bit := finiteBinBits U bits
    let R₀ := eligibleZeroSources Q Z r bin bit
    let choice := highestTargets Q r bin bit
    let small := smallSources Q R₀ choice ρ F
    let live := Z.discard small
    x ∉ live.active ∨ y ∉ live.active ∨
      (y ∉ R₀ \ small ∧ (M bits).marked.Adj (f bits x) y))
  have hsub : good ⊆ success := by
    intro bits hbits
    obtain ⟨hpow, hzero, hone, hunique⟩ := Finset.mem_filter.mp hbits
    apply Finset.mem_filter.mpr
    refine ⟨hpow, ?_⟩
    have hp := good_bits_direct_link_mark_or_delete Q Z (M bits) r bin
      (finiteBinBits U bits) ρ F (f bits) x y (hmark bits)
      hxy hy hzero hone hunique
    rcases hp with hx | hy | hmarked
    · exact Or.inl hx
    · exact Or.inr (Or.inl hy)
    · refine Or.inr (Or.inr ⟨?_, hmarked⟩)
      intro hyR
      have hyR₀ := (Finset.mem_sdiff.mp hyR).1
      have hyZero := (Finset.mem_filter.mp hyR₀).2.1
      rw [hone] at hyZero
      cases hyZero
  exact hgood.trans (Nat.mul_le_mul_left _ (Finset.card_le_card hsub))

end ryo.Planar.TargetChoice
end Unit230
section Unit231
-- ryo.TargetActualFixedFraction
open Finset SimpleGraph
open scoped Classical BigOperators
namespace ryo.Planar.TargetChoice
open ryo.Planar.BagState
open ryo.Planar.ExceptionalActualCenters

theorem actual_fixed_round_link_fraction
    {n : ℕ} {G : SimpleGraph (Fin n)}
    (S : State G) (τ : ℝ) (k B T : ℕ) (s : Fin T) (hT : 0 < T)
    (hk : k < T)
    (J i : ℕ) (hi : i < J)
    (hcompare : ∀ x y, S.supportConflict.Adj x y →
      S.mass x ≤ S.mass y * 2 ^ k)
    (hstrong : 2 ^ T * (2 ^ k) ^ (5 ^ i) < B)
    (ρ : ℝ) (F : ℕ)
    (M : Finset {b : ℕ // b ∈ (Finset.univ.image
      (fun z : Fin n => (Nat.log2 (S.mass z) + s.val) / T))} → State G)
    (f : Finset {b : ℕ // b ∈ (Finset.univ.image
      (fun z : Fin n => (Nat.log2 (S.mass z) + s.val) / T))} → Fin n → Fin n)
    (hmark :
      let Q := S.preRound τ k B T s
      let P := Q.discard ((Finset.range (scaleCount Q)).biUnion
        (centers Q (5 ^ J) (2 ^ k) B))
      let Z := P.discard (unstableCenters Q P i)
      let bin : Fin n → ℕ := fun z => (Nat.log2 (S.mass z) + s.val) / T
      let U := Finset.univ.image bin
      ∀ bits : Finset {b : ℕ // b ∈ U},
        let bit := finiteBinBits U bits
        let R₀ := eligibleZeroSources Q Z (5 ^ i) bin bit
        let choice := highestTargets Q (5 ^ i) bin bit
        let small := smallSources Q R₀ choice ρ F
        let R := R₀ \ small
        let live := Z.discard small
        ∀ p ∈ R, ∀ q, q ∉ R →
          (quotient live.H live.active live.bag).Adj p q →
          q ∈ choice p → (M bits).marked.Adj (f bits p) q)
    (x y : Fin n)
    (hxy :
      let Q := S.preRound τ k B T s
      let P := Q.discard ((Finset.range (scaleCount Q)).biUnion
        (centers Q (5 ^ J) (2 ^ k) B))
      let Z := P.discard (unstableCenters Q P i)
      (quotient Z.H Z.active Z.bag).Adj x y)
    (hnot :
      let Q := S.preRound τ k B T s
      let P := Q.discard ((Finset.range (scaleCount Q)).biUnion
        (centers Q (5 ^ J) (2 ^ k) B))
      let Z := P.discard (unstableCenters Q P i)
      ¬ Z.marked.Adj x y)
    (hlt : S.mass x < S.mass y) :
    let Q := S.preRound τ k B T s
    let P := Q.discard ((Finset.range (scaleCount Q)).biUnion
      (centers Q (5 ^ J) (2 ^ k) B))
    let Z := P.discard (unstableCenters Q P i)
    let bin : Fin n → ℕ := fun z => (Nat.log2 (S.mass z) + s.val) / T
    let U := Finset.univ.image bin
    let W := {b : ℕ // b ∈ U}
    2 ^ U.card ≤ 2 ^ 4 *
      ((Finset.univ.powerset).filter (fun bits : Finset W =>
        let bit := finiteBinBits U bits
        let R₀ := eligibleZeroSources Q Z (5 ^ i) bin bit
        let choice := highestTargets Q (5 ^ i) bin bit
        let small := smallSources Q R₀ choice ρ F
        let live := Z.discard small
        x ∉ live.active ∨ y ∉ live.active ∨
          (y ∉ R₀ \ small ∧ (M bits).marked.Adj (f bits x) y))).card := by
  classical
  let Q := S.preRound τ k B T s
  let E := (Finset.range (scaleCount Q)).biUnion
    (centers Q (5 ^ J) (2 ^ k) B)
  let P := Q.discard E
  let Z := P.discard (unstableCenters Q P i)
  let bin : Fin n → ℕ := fun z => (Nat.log2 (S.mass z) + s.val) / T
  let U := Finset.univ.image bin
  dsimp only at hxy hnot hmark ⊢
  have hy : y ∈ ryo.StableTargets.targets Q.auxiliary
      (upward Q) (5 ^ i) x :=
    surviving_upward_direct_visible Q E (unstableCenters Q P i)
      (5 ^ i) x y ⟨hxy, hnot, hlt⟩
  have hxP : x ∈ P.active := (Finset.mem_sdiff.mp hxy.2.1).1
  have hxQ : x ∈ Q.active := (Finset.mem_sdiff.mp hxP).1
  have hneq : bin x ≠ bin y :=
    preRound_visible_target_bin_ne S τ k B T s (5 ^ i) hT
      hcompare hstrong x y hxQ hy
  have hcard : ((ryo.StableScaleCount.targetsAt Q.auxiliary
      (upward Q) (5 ^ i) x).image bin).card ≤ 3 :=
    preRound_visible_target_bins_card_le_three S τ k B T s J i hi
      hT hk hcompare x hxP
  exact fixed_round_direct_link_fraction_guarded Q Z (5 ^ i) bin U
    (Finset.Subset.rfl) ρ F M f hmark x y hxy hy hneq
    3 hcard

end ryo.Planar.TargetChoice
end Unit231
section Unit232
-- ryo.TargetNormalizedProgress
open Finset SimpleGraph
open scoped Classical BigOperators
namespace ryo.Planar.TargetChoice
open ryo.Planar.BagState
open ryo.Planar.ChoiceFamily
open ryo.Planar.ExceptionalActualCenters

private theorem coversActiveBags_of_map {n : ℕ} {G : SimpleGraph (Fin n)}
    (A B : State G) (f : Fin n → Fin n)
    (hf : ∀ p ∈ A.active, f p ∈ B.active ∧ A.bag p ⊆ B.bag (f p)) :
    CoversActiveBags A B := by
  intro v hv
  obtain ⟨p, hp, hvp⟩ := Finset.mem_biUnion.mp hv
  exact Finset.mem_biUnion.mpr ⟨f p, (hf p hp).1, (hf p hp).2 hvp⟩

/-- One finite bit sample supplies both the next-round mass invariant and
progress for every oriented original edge still crossing after five stages. -/
theorem exists_common_normalized_edge_progress
    {n : ℕ} {G : SimpleGraph (Fin n)}
    (S : State G) (τ : ℝ) (hτ : 0 < τ)
    (k B T : ℕ) (s : Fin T) (hT : 0 < T) (hk : k < T)
    (J i D K : ℕ) (hi : i < J)
    (hD : ∀ x, S.supportConflict.degree x ≤ D)
    (hcompare : ∀ x y, S.supportConflict.Adj x y →
      S.mass x ≤ S.mass y * 2 ^ k)
    (hmarkCompare : ∀ x y, S.marked.Adj x y →
      S.mass x ≤ S.mass y * 2 ^ k)
    (hK : (2 ^ k : ℝ) ≤ (K : ℝ) * τ)
    (hstrong : 2 ^ T * (2 ^ k) ^ (5 ^ i) < B)
    (ρ : ℝ) (hρ : 0 < ρ) (t : ℕ)
    (ht :
      let a := 3 * 2 ^ (2 * (D + 1)) * (3 * (D + 1))
      let F := 2 ^ (2 * a + (3 * (D + 1)) * (D + 1))
      ((2 ^ T * F : ℕ) : ℝ) ≤ ρ * (t : ℝ))
    (k' : ℕ) (hOld : 2 ^ k ≤ 2 ^ k')
    (hTarget : t ≤ 2 ^ k')
    (hGroup : (2 ^ k) ^ (5 ^ i) * K *
      ryo.TargetCapacity.ballCapacity (D + K) (5 ^ i) ≤ 2 ^ k')
    (hConflict :
      let C := (2 ^ k) ^ (5 ^ i) * K *
        ryo.TargetCapacity.ballCapacity (D + K) (5 ^ i)
      let H := max (C * (2 ^ k) * t)
        (max (C * (2 ^ k)) (max ((2 ^ k) * t) (2 ^ k)))
      H ≤ 2 ^ k') :
    let Q := S.preRound τ k B T s
    let P := Q.discard ((Finset.range (scaleCount Q)).biUnion
      (centers Q (5 ^ J) (2 ^ k) B))
    let Z := P.discard (unstableCenters Q P i)
    let bin : Fin n → ℕ := fun z => (Nat.log2 (S.mass z) + s.val) / T
    let U := Finset.univ.image bin
    let W := {b : ℕ // b ∈ U}
    let D' := max ((3 * (D + 1)) * (D + K + 1) *
      (t * ((2 ^ k) ^ (5 ^ i) * K *
        ryo.TargetCapacity.ballCapacity (D + K) (5 ^ i)) + 1))
      ((D + K + 1) * (t * ((2 ^ k) ^ (5 ^ i) * K *
        ryo.TargetCapacity.ballCapacity (D + K) (5 ^ i))) + (D + K))
    ∃ (N : Finset W → State G),
      (∀ bits : Finset W,
        (N bits).H = (Z.discard (smallSources Q
          (eligibleZeroSources Q Z (5 ^ i) bin (finiteBinBits U bits))
          (highestTargets Q (5 ^ i) bin (finiteBinBits U bits)) ρ
          (2 ^ (2 * (3 * 2 ^ (2 * (D + 1)) * (3 * (D + 1))) +
            (3 * (D + 1)) * (D + 1))))).H ∧
        (∀ x, (N bits).supportConflict.degree x ≤ D') ∧
        (∀ x y, (N bits).supportConflict.Adj x y →
          (N bits).mass x ≤ (N bits).mass y * 2 ^ k') ∧
        (∀ x y, (N bits).marked.Adj x y →
          (N bits).mass x ≤ (N bits).mass y * 2 ^ k') ∧
        (∀ u v, (N bits).UnmarkedCrossEdge u v →
          Z.UnmarkedCrossEdge u v ∧ S.UnmarkedCrossEdge u v)) ∧
      (∀ bits : Finset W,
        CoversActiveBags (Z.discard (smallSources Q
          (eligibleZeroSources Q Z (5 ^ i) bin (finiteBinBits U bits))
          (highestTargets Q (5 ^ i) bin (finiteBinBits U bits)) ρ
          (2 ^ (2 * (3 * 2 ^ (2 * (D + 1)) * (3 * (D + 1))) +
            (3 * (D + 1)) * (D + 1))))) (N bits)) ∧
      (∀ bits : Finset W,
        let bit := finiteBinBits U bits
        let R₀ := eligibleZeroSources Q Z (5 ^ i) bin bit
        let choice := highestTargets Q (5 ^ i) bin bit
        let F := 2 ^ (2 * (3 * 2 ^ (2 * (D + 1)) * (3 * (D + 1))) +
          (3 * (D + 1)) * (D + 1))
        let small := smallSources Q R₀ choice ρ F
        let R := R₀ \ small
        let live := Z.discard small
        let src := fun x => (insert x (others R choice x)).biUnion
          (ryo.StableCorridors.corridor Q.auxiliary Q.support (5 ^ i))
        SixthPhysicalOutput live (N bits) R choice src) ∧
      (∀ bits : Finset W, ∀ x y,
        (N bits).marked.Adj x y ↔
          (quotient (N bits).H (N bits).active (N bits).bag).Adj x y ∧
            (N bits).mass x ≤ (N bits).mass y * 2 ^ k' ∧
            (N bits).mass y ≤ (N bits).mass x * 2 ^ k') ∧
      ∀ u v x y : Fin n,
        Z.H.Adj u v → x ∈ Z.active → y ∈ Z.active → x ≠ y →
        u ∈ Z.bag x → v ∈ Z.bag y →
        ¬ Z.marked.Adj x y → S.mass x < S.mass y →
        2 ^ U.card ≤ 2 ^ 4 *
          ((Finset.univ.powerset).filter (fun bits : Finset W =>
            ¬ (N bits).UnmarkedCrossEdge u v)).card := by
  classical
  let Q := S.preRound τ k B T s
  let P := Q.discard ((Finset.range (scaleCount Q)).biUnion
    (centers Q (5 ^ J) (2 ^ k) B))
  let Z := P.discard (unstableCenters Q P i)
  let bin : Fin n → ℕ := fun z => (Nat.log2 (S.mass z) + s.val) / T
  let U := Finset.univ.image bin
  let W := {b : ℕ // b ∈ U}
  let D' := max ((3 * (D + 1)) * (D + K + 1) *
    (t * ((2 ^ k) ^ (5 ^ i) * K *
      ryo.TargetCapacity.ballCapacity (D + K) (5 ^ i)) + 1))
    ((D + K + 1) * (t * ((2 ^ k) ^ (5 ^ i) * K *
      ryo.TargetCapacity.ballCapacity (D + K) (5 ^ i))) + (D + K))
  have hforall (bits : Finset W) :=
    preRound_sixth_normalized_marking S τ hτ k B T s hT hk J i D K hi
      (finiteBinBits U bits) hD hcompare hmarkCompare hK ρ hρ t ht
      k' hOld hTarget hGroup hConflict
  choose N f hround using hforall
  dsimp only at hround ⊢
  refine ⟨N, ?_, ?_, ?_, ?_, ?_⟩
  · intro bits
    obtain ⟨hH, _, hdeg, hconf, hmark, _, _, _, _, hres, _⟩ := hround bits
    exact ⟨hH, hdeg, hconf, hmark, hres⟩
  · intro bits
    obtain ⟨_, _, _, _, _, _, _, _, hbag, _, _⟩ := hround bits
    exact coversActiveBags_of_map _ _ _ hbag
  · intro bits
    exact (hround bits).2.2.2.2.2.2.2.2.2.2.1
  · intro bits x y
    exact (hround bits).2.2.2.2.2.2.2.2.2.2.2 x y
  intro u v x y huv hx hy hxy hu hv hnot hlt
  have hlink : (quotient Z.H Z.active Z.bag).Adj x y :=
    ⟨hxy, hx, hy, u, hu, v, hv, huv⟩
  let F := 2 ^ (2 * (3 * 2 ^ (2 * (D + 1)) * (3 * (D + 1))) +
    (3 * (D + 1)) * (D + 1))
  calc
    2 ^ U.card ≤ 2 ^ 4 *
        ((Finset.univ.powerset).filter (fun bits : Finset W =>
          let bit := finiteBinBits U bits
          let R₀ := eligibleZeroSources Q Z (5 ^ i) bin bit
          let choice := highestTargets Q (5 ^ i) bin bit
          let small := smallSources Q R₀ choice ρ F
          let live := Z.discard small
          x ∉ live.active ∨ y ∉ live.active ∨
            (y ∉ R₀ \ small ∧ (N bits).marked.Adj (f bits x) y))).card := by
          apply actual_fixed_round_link_fraction S τ k B T s hT
            hk J i hi hcompare hstrong ρ F N f
          · dsimp only
            intro bits
            obtain ⟨_, _, _, _, _, _, _, hNew, _, _, _⟩ := hround bits
            intro p hp q hq hpq hc
            exact hNew p hp q hq hpq hc
          · exact hlink
          · exact hnot
          · exact hlt
    _ ≤ 2 ^ 4 *
        ((Finset.univ.powerset).filter (fun bits : Finset W =>
          let bit := finiteBinBits U bits
          let R₀ := eligibleZeroSources Q Z (5 ^ i) bin bit
          let choice := highestTargets Q (5 ^ i) bin bit
          let small := smallSources Q R₀ choice ρ F
          let live := Z.discard small
          x ∉ live.active ∨ y ∉ live.active ∨
            (N bits).marked.Adj (f bits x) (f bits y))).card := by
          apply Nat.mul_le_mul_left
          apply Finset.card_le_card
          intro bits hb
          obtain ⟨hbuniv, hsuccess⟩ := Finset.mem_filter.mp hb
          apply Finset.mem_filter.mpr
          refine ⟨hbuniv, ?_⟩
          rcases hsuccess with hx' | hy' | ⟨hyR, hm⟩
          · exact Or.inl hx'
          · exact Or.inr (Or.inl hy')
          · right
            right
            obtain ⟨_, _, _, _, _, hfix, _, _, _, _⟩ := hround bits
            rwa [hfix y hyR]
    _ ≤ 2 ^ 4 *
        ((Finset.univ.powerset).filter (fun bits : Finset W =>
          ¬ (N bits).UnmarkedCrossEdge u v)).card := by
          apply Nat.mul_le_mul_left
          apply Finset.card_le_card
          intro bits hb
          obtain ⟨hbuniv, hgood⟩ := Finset.mem_filter.mp hb
          apply Finset.mem_filter.mpr
          refine ⟨hbuniv, ?_⟩
          let bit := finiteBinBits U bits
          let R₀ := eligibleZeroSources Q Z (5 ^ i) bin bit
          let choice := highestTargets Q (5 ^ i) bin bit
          let small := smallSources Q R₀ choice ρ F
          let live := Z.discard small
          obtain ⟨hH, _, _, _, _, _, _, _, hbag, _⟩ := hround bits
          exact Z.unmarked_cross_edge_killed_after_discard_merge (N bits)
            small (f bits) hH
            (fun p hp => (hbag p hp).1)
            (fun p hp => (hbag p hp).2)
            hx hy hu hv hgood

end ryo.Planar.TargetChoice
end Unit232
section Unit235
-- ryo.TargetStrictOrientation
open SimpleGraph
open scoped Classical
namespace ryo.Planar.TargetChoice
open ryo.Planar.BagState
open ryo.Planar.ExceptionalActualCenters

/-- Every surviving unmarked link of a pre-round with gap factor greater
than one has a strict mass orientation. -/
theorem preRound_unmarked_strict_orientation
    {n : ℕ} {G : SimpleGraph (Fin n)}
    (S : State G) (τ : ℝ) (k B T : ℕ) (s : Fin T)
    (hB : 1 < B) (x y : Fin n)
    (hxy : (quotient (S.preRound τ k B T s).H
      (S.preRound τ k B T s).active
      (S.preRound τ k B T s).bag).Adj x y)
    (hnot : ¬(S.preRound τ k B T s).marked.Adj x y) :
    S.mass x < S.mass y ∨ S.mass y < S.mass x := by
  let Q := S.preRound τ k B T s
  have hpos : 0 < S.mass x := active_mass_pos Q hxy.2.1
  have hheavy := S.preRound_unmarked_heavy τ k B T s hxy hnot
  by_cases hlt : S.mass x < S.mass y
  · exact Or.inl hlt
  by_cases hlt2 : S.mass y < S.mass x
  · exact Or.inr hlt2
  have heq : S.mass x = S.mass y := by omega
  rw [heq] at hheavy
  simp only [min_self, max_self] at hheavy
  have hstrict : S.mass y < B * S.mass y := by
    simpa using Nat.mul_lt_mul_of_pos_right hB (by simpa [heq] using hpos)
  omega

end ryo.Planar.TargetChoice
end Unit235
section Unit236
-- ryo.TargetSurvivingOrientation
open Finset SimpleGraph
open scoped Classical
namespace ryo.Planar.TargetChoice
open ryo.Planar.BagState
open ryo.Planar.ExceptionalActualCenters

theorem quotient_adj_lift_discard
    {n : ℕ} {G : SimpleGraph (Fin n)} (S : State G)
    (R : Finset (Fin n)) {x y : Fin n}
    (hxy : (quotient (S.discard R).H (S.discard R).active
      (S.discard R).bag).Adj x y) :
    (quotient S.H S.active S.bag).Adj x y := by
  obtain ⟨hne, hx, hy, u, hu, v, hv, huv⟩ := hxy
  exact ⟨hne, (Finset.mem_sdiff.mp hx).1,
    (Finset.mem_sdiff.mp hy).1, u, hu, v, hv, huv.1⟩

theorem not_marked_lift_discard
    {n : ℕ} {G : SimpleGraph (Fin n)} (S : State G)
    (R : Finset (Fin n)) {x y : Fin n}
    (hxy : (quotient (S.discard R).H (S.discard R).active
      (S.discard R).bag).Adj x y)
    (hnot : ¬(S.discard R).marked.Adj x y) :
    ¬S.marked.Adj x y := by
  intro hm
  exact hnot ((S.discard_marked_iff R x y).mpr
    ⟨hm, hxy.2.1, hxy.2.2.1⟩)

theorem two_discards_unmarked_orientation
    {n : ℕ} {G : SimpleGraph (Fin n)}
    (S : State G) (τ : ℝ) (k B T : ℕ) (s : Fin T)
    (E U : Finset (Fin n)) (hB : 1 < B)
    (x y : Fin n)
    (hxy :
      let Q := S.preRound τ k B T s
      let Z := (Q.discard E).discard U
      (quotient Z.H Z.active Z.bag).Adj x y)
    (hnot :
      let Q := S.preRound τ k B T s
      let Z := (Q.discard E).discard U
      ¬Z.marked.Adj x y) :
    S.mass x < S.mass y ∨ S.mass y < S.mass x := by
  let Q := S.preRound τ k B T s
  let P := Q.discard E
  let Z := P.discard U
  dsimp only at hxy hnot
  have hPxy := quotient_adj_lift_discard P U hxy
  have hQxy := quotient_adj_lift_discard Q E hPxy
  have hPnot := not_marked_lift_discard P U hxy hnot
  have hQnot := not_marked_lift_discard Q E hPxy hPnot
  exact preRound_unmarked_strict_orientation S τ k B T s hB x y
    hQxy hQnot

end ryo.Planar.TargetChoice
end Unit236
section Unit237
-- ryo.TargetOriginalEdgeOrientation
open Finset SimpleGraph
open scoped Classical BigOperators
namespace ryo.Planar.TargetChoice
open ryo.Planar.BagState
open ryo.Planar.ExceptionalActualCenters

theorem unmarked_cross_edge_symm
    {n : ℕ} {G : SimpleGraph (Fin n)} (S : State G) (u v : Fin n) :
    S.UnmarkedCrossEdge u v ↔ S.UnmarkedCrossEdge v u := by
  constructor
  · rintro ⟨huv, p, q, hp, hq, hpq, hup, hvq, hnot⟩
    exact ⟨huv.symm, q, p, hq, hp, hpq.symm, hvq, hup,
      fun h => hnot h.symm⟩
  · rintro ⟨huv, p, q, hp, hq, hpq, hvp, huq, hnot⟩
    exact ⟨huv.symm, q, p, hq, hp, hpq.symm, huq, hvp,
      fun h => hnot h.symm⟩

end ryo.Planar.TargetChoice
end Unit237
section Unit238
-- ryo.TargetNormalizedOrientation
open Finset SimpleGraph
open scoped Classical BigOperators
namespace ryo.Planar.TargetChoice
open ryo.Planar.BagState
open ryo.Planar.ChoiceFamily
open ryo.Planar.ExceptionalActualCenters

/-- The same normalized bit-indexed outputs give progress for every original
edge still crossing after five stages, with no endpoint orientation chosen. -/
theorem exists_common_normalized_edge_progress_unoriented
    {n : ℕ} {G : SimpleGraph (Fin n)}
    (S : State G) (τ : ℝ) (hτ : 0 < τ)
    (k B T : ℕ) (s : Fin T) (hT : 0 < T) (hk : k < T)
    (J i D K : ℕ) (hi : i < J)
    (hD : ∀ x, S.supportConflict.degree x ≤ D)
    (hcompare : ∀ x y, S.supportConflict.Adj x y →
      S.mass x ≤ S.mass y * 2 ^ k)
    (hmarkCompare : ∀ x y, S.marked.Adj x y →
      S.mass x ≤ S.mass y * 2 ^ k)
    (hK : (2 ^ k : ℝ) ≤ (K : ℝ) * τ)
    (hstrong : 2 ^ T * (2 ^ k) ^ (5 ^ i) < B)
    (ρ : ℝ) (hρ : 0 < ρ) (t : ℕ)
    (ht :
      let a := 3 * 2 ^ (2 * (D + 1)) * (3 * (D + 1))
      let F := 2 ^ (2 * a + (3 * (D + 1)) * (D + 1))
      ((2 ^ T * F : ℕ) : ℝ) ≤ ρ * (t : ℝ))
    (k' : ℕ) (hOld : 2 ^ k ≤ 2 ^ k')
    (hTarget : t ≤ 2 ^ k')
    (hGroup : (2 ^ k) ^ (5 ^ i) * K *
      ryo.TargetCapacity.ballCapacity (D + K) (5 ^ i) ≤ 2 ^ k')
    (hConflict :
      let C := (2 ^ k) ^ (5 ^ i) * K *
        ryo.TargetCapacity.ballCapacity (D + K) (5 ^ i)
      let H := max (C * (2 ^ k) * t)
        (max (C * (2 ^ k)) (max ((2 ^ k) * t) (2 ^ k)))
      H ≤ 2 ^ k') :
    let Q := S.preRound τ k B T s
    let P := Q.discard ((Finset.range (scaleCount Q)).biUnion
      (centers Q (5 ^ J) (2 ^ k) B))
    let Z := P.discard (unstableCenters Q P i)
    let bin : Fin n → ℕ := fun z => (Nat.log2 (S.mass z) + s.val) / T
    let U := Finset.univ.image bin
    let W := {b : ℕ // b ∈ U}
    let D' := max ((3 * (D + 1)) * (D + K + 1) *
      (t * ((2 ^ k) ^ (5 ^ i) * K *
        ryo.TargetCapacity.ballCapacity (D + K) (5 ^ i)) + 1))
      ((D + K + 1) * (t * ((2 ^ k) ^ (5 ^ i) * K *
        ryo.TargetCapacity.ballCapacity (D + K) (5 ^ i))) + (D + K))
    ∃ (N : Finset W → State G),
      (∀ bits : Finset W,
        (N bits).H = (Z.discard (smallSources Q
          (eligibleZeroSources Q Z (5 ^ i) bin (finiteBinBits U bits))
          (highestTargets Q (5 ^ i) bin (finiteBinBits U bits)) ρ
          (2 ^ (2 * (3 * 2 ^ (2 * (D + 1)) * (3 * (D + 1))) +
            (3 * (D + 1)) * (D + 1))))).H ∧
        (∀ x, (N bits).supportConflict.degree x ≤ D') ∧
        (∀ x y, (N bits).supportConflict.Adj x y →
          (N bits).mass x ≤ (N bits).mass y * 2 ^ k') ∧
        (∀ x y, (N bits).marked.Adj x y →
          (N bits).mass x ≤ (N bits).mass y * 2 ^ k') ∧
        (∀ u v, (N bits).UnmarkedCrossEdge u v →
          Z.UnmarkedCrossEdge u v ∧ S.UnmarkedCrossEdge u v)) ∧
      (∀ bits : Finset W,
        CoversActiveBags (Z.discard (smallSources Q
          (eligibleZeroSources Q Z (5 ^ i) bin (finiteBinBits U bits))
          (highestTargets Q (5 ^ i) bin (finiteBinBits U bits)) ρ
          (2 ^ (2 * (3 * 2 ^ (2 * (D + 1)) * (3 * (D + 1))) +
            (3 * (D + 1)) * (D + 1))))) (N bits)) ∧
      (∀ bits : Finset W,
        let bit := finiteBinBits U bits
        let R₀ := eligibleZeroSources Q Z (5 ^ i) bin bit
        let choice := highestTargets Q (5 ^ i) bin bit
        let F := 2 ^ (2 * (3 * 2 ^ (2 * (D + 1)) * (3 * (D + 1))) +
          (3 * (D + 1)) * (D + 1))
        let small := smallSources Q R₀ choice ρ F
        let R := R₀ \ small
        let live := Z.discard small
        let src := fun x => (insert x (others R choice x)).biUnion
          (ryo.StableCorridors.corridor Q.auxiliary Q.support (5 ^ i))
        SixthPhysicalOutput live (N bits) R choice src) ∧
      (∀ bits : Finset W, ∀ x y,
        (N bits).marked.Adj x y ↔
          (quotient (N bits).H (N bits).active (N bits).bag).Adj x y ∧
            (N bits).mass x ≤ (N bits).mass y * 2 ^ k' ∧
            (N bits).mass y ≤ (N bits).mass x * 2 ^ k') ∧
      ∀ u v : Fin n,
        Z.UnmarkedCrossEdge u v →
        2 ^ U.card ≤ 2 ^ 4 *
          ((Finset.univ.powerset).filter (fun bits : Finset W =>
            ¬ (N bits).UnmarkedCrossEdge u v)).card := by
  classical
  let Q := S.preRound τ k B T s
  let P := Q.discard ((Finset.range (scaleCount Q)).biUnion
    (centers Q (5 ^ J) (2 ^ k) B))
  let Z := P.discard (unstableCenters Q P i)
  let bin : Fin n → ℕ := fun z => (Nat.log2 (S.mass z) + s.val) / T
  let U := Finset.univ.image bin
  obtain ⟨N, hround, hcover, hphysical, hmarks, hprogress⟩ :=
    exists_common_normalized_edge_progress S τ hτ k B T s hT hk
      J i D K hi hD hcompare hmarkCompare hK hstrong ρ hρ t ht
      k' hOld hTarget hGroup hConflict
  refine ⟨N, hround, hcover, hphysical, hmarks, ?_⟩
  intro u v hres
  obtain ⟨huv, x, y, hx, hy, hxy, hu, hv, hnot⟩ := hres
  have hpositive : 0 < 2 ^ T * (2 ^ k) ^ (5 ^ i) := by positivity
  have hB : 1 < B := by omega
  have horient : S.mass x < S.mass y ∨ S.mass y < S.mass x :=
    two_discards_unmarked_orientation S τ k B T s
      ((Finset.range (scaleCount Q)).biUnion
        (centers Q (5 ^ J) (2 ^ k) B))
      (unstableCenters Q P i) hB x y
      (⟨hxy, hx, hy, u, hu, v, hv, huv⟩) hnot
  rcases horient with hlt | hlt
  · exact hprogress u v x y huv hx hy hxy hu hv hnot
      (by simpa [Z, P, Q, State.discard_mass, State.preRound_mass] using hlt)
  · have hrev := hprogress v u y x huv.symm hy hx hxy.symm hv hu
        (fun h => hnot h.symm)
        (by simpa [Z, P, Q, State.discard_mass, State.preRound_mass] using hlt)
    have hsets :
        ((Finset.univ.powerset).filter (fun bits : Finset {b : ℕ // b ∈ U} =>
          ¬ (N bits).UnmarkedCrossEdge v u)) =
        ((Finset.univ.powerset).filter (fun bits : Finset {b : ℕ // b ∈ U} =>
          ¬ (N bits).UnmarkedCrossEdge u v)) := by
      ext bits
      simp only [Finset.mem_filter]
      exact and_congr_right (fun _ => not_congr (unmarked_cross_edge_symm (N bits) v u))
    rw [hsets] at hrev
    exact hrev

end ryo.Planar.TargetChoice
end Unit238
section Unit240
-- ryo.TargetExpectedProgress
open Finset
open scoped Classical BigOperators
namespace ryo.Planar.TargetChoice

/-- The distributional form of cost plus progress. It preserves the entire
finite law, rather than selecting an outcome separately for each input. -/
theorem finite_weighted_cost_and_progress_average
    {Ω E : Type*} [Fintype Ω] [Fintype E]
    (q : Ω → ℝ) (cost : Ω → ℝ) (weight : E → ℝ)
    (success : E → Ω → Prop) (C p : ℝ)
    (_hq : ∀ ω, 0 ≤ q ω) (hqsum : ∑ ω : Ω, q ω = 1)
    (hw : ∀ e, 0 ≤ weight e)
    (hcost : ∑ ω : Ω, q ω * cost ω ≤ C)
    (hsuccess : ∀ e : E, p ≤
      ∑ ω : Ω, if success e ω then q ω else 0) :
    ∑ ω : Ω, q ω * (cost ω +
      ∑ e : E, if success e ω then (0 : ℝ) else weight e) ≤
      C + (1 - p) * ∑ e : E, weight e := by
  classical
  have hres (e : E) :
      ∑ ω : Ω, q ω * (if success e ω then (0 : ℝ) else weight e) ≤
        (1 - p) * weight e := by
    have hconst :
        (∑ ω : Ω, q ω * (if success e ω then weight e else 0)) +
        (∑ ω : Ω, q ω * (if success e ω then (0 : ℝ) else weight e)) =
        weight e := by
      rw [← Finset.sum_add_distrib]
      calc
        (∑ ω : Ω, (q ω * (if success e ω then weight e else 0) +
          q ω * (if success e ω then (0 : ℝ) else weight e))) =
            ∑ ω : Ω, q ω * weight e := by
              apply Finset.sum_congr rfl
              intro ω _
              split_ifs <;> ring
        _ = weight e := by rw [← Finset.sum_mul, hqsum, one_mul]
    have hgood : p * weight e ≤
        ∑ ω : Ω, q ω * (if success e ω then weight e else 0) := by
      calc
        _ ≤ (∑ ω : Ω, if success e ω then q ω else 0) * weight e :=
          mul_le_mul_of_nonneg_right (hsuccess e) (hw e)
        _ = _ := by rw [Finset.sum_mul]; simp
    linarith
  calc
    _ = (∑ ω : Ω, q ω * cost ω) +
        ∑ e : E, ∑ ω : Ω,
          q ω * (if success e ω then (0 : ℝ) else weight e) := by
          simp_rw [mul_add, mul_sum]
          rw [Finset.sum_add_distrib, Finset.sum_comm]
    _ ≤ C + ∑ e : E, (1 - p) * weight e :=
      add_le_add hcost (Finset.sum_le_sum fun e _ => hres e)
    _ = _ := by rw [← Finset.mul_sum]

/-- Uniform version, directly usable for fair bit masks or finite seed sets. -/
theorem finite_cost_and_progress_average
    {Ω E : Type*} [Fintype Ω] [Nonempty Ω] [Fintype E]
    (cost : Ω → ℝ) (weight : E → ℝ) (success : E → Ω → Prop)
    (C p : ℝ) (hw : ∀ e, 0 ≤ weight e)
    (hcost : ∑ ω : Ω, cost ω ≤ (Fintype.card Ω : ℝ) * C)
    (hsuccess : ∀ e : E, p * (Fintype.card Ω : ℝ) ≤
      ∑ ω : Ω, if success e ω then (1 : ℝ) else 0) :
    (Finset.univ.sum (fun (ω : Ω) => cost ω +
      Finset.univ.sum (fun (e : E) =>
        if success e ω then (0 : ℝ) else weight e))) /
      (Fintype.card Ω : ℝ) ≤
      C + (1 - p) * ∑ e : E, weight e := by
  classical
  have hcard : (0 : ℝ) < Fintype.card Ω := by exact_mod_cast Fintype.card_pos
  have hbase := finite_weighted_cost_and_progress_average
    (fun _ : Ω => (1 : ℝ) / Fintype.card Ω) cost weight success C p
    (by intro; positivity)
    (by simp [Finset.sum_const, nsmul_eq_mul, hcard.ne']) hw
    (by
      calc
        (∑ ω : Ω, ((1 : ℝ) / Fintype.card Ω) * cost ω) =
            (∑ ω : Ω, cost ω) / Fintype.card Ω := by
              rw [← Finset.mul_sum]
              ring
        _ ≤ C := (div_le_iff₀ hcard).2 (by simpa [mul_comm] using hcost))
    (by
      intro e
      have hs := hsuccess e
      have heq : (∑ ω : Ω, if success e ω then (1 : ℝ) / Fintype.card Ω else 0) =
          (∑ ω : Ω, if success e ω then (1 : ℝ) else 0) /
            Fintype.card Ω := by
        rw [Finset.sum_div]
        apply Finset.sum_congr rfl
        intro ω _
        split_ifs <;> ring
      rw [heq]
      exact (le_div_iff₀ hcard).2 (by nlinarith [hs]))
  simpa [← Finset.mul_sum, div_eq_mul_inv, mul_comm] using hbase

end ryo.Planar.TargetChoice
end Unit240
section Unit246
-- ryo.TargetPhysicalUniform
open Finset SimpleGraph
open scoped Classical BigOperators
namespace ryo.Planar.TargetChoice
open ryo.Planar.BagState
open ryo.Planar.ExceptionalActualCenters
open ryo.Planar.ChoiceFamily

/-- One fixed uniform finite bit law gives the actual normalized sixth-stage
outputs and their joint expected discard cost and residual contraction. -/
theorem exists_weight_uniform_normalized_sixth_distribution_physical
    {n : ℕ} (g : AtlasA.Graph n) (hg : AtlasA.simple g)
    (hp : AtlasA.plane g)
    (S : State (ryo.PlaneDrawingBridge.graph g))
    (τ : ℝ) (hτ : 0 < τ)
    (k B T : ℕ) (s : Fin T) (hT : 0 < T) (hk : k < T)
    (J i D K : ℕ) (hi : i < J)
    (hD : ∀ x, S.supportConflict.degree x ≤ D)
    (hcompare : ∀ x y, S.supportConflict.Adj x y →
      S.mass x ≤ S.mass y * 2 ^ k)
    (hmarkCompare : ∀ x y, S.marked.Adj x y →
      S.mass x ≤ S.mass y * 2 ^ k)
    (hK : (2 ^ k : ℝ) ≤ (K : ℝ) * τ)
    (hstrong : 2 ^ T * (2 ^ k) ^ (5 ^ i) < B)
    (ρ : ℝ) (hρ : 0 < ρ) (t : ℕ)
    (ht :
      let a := 3 * 2 ^ (2 * (D + 1)) * (3 * (D + 1))
      let F := 2 ^ (2 * a + (3 * (D + 1)) * (D + 1))
      ((2 ^ T * F : ℕ) : ℝ) ≤ ρ * (t : ℝ))
    (k' : ℕ) (hOld : 2 ^ k ≤ 2 ^ k')
    (hTarget : t ≤ 2 ^ k')
    (hGroup : (2 ^ k) ^ (5 ^ i) * K *
      ryo.TargetCapacity.ballCapacity (D + K) (5 ^ i) ≤ 2 ^ k')
    (hConflict :
      let C := (2 ^ k) ^ (5 ^ i) * K *
        ryo.TargetCapacity.ballCapacity (D + K) (5 ^ i)
      let H := max (C * (2 ^ k) * t)
        (max (C * (2 ^ k)) (max ((2 ^ k) * t) (2 ^ k)))
      H ≤ 2 ^ k') :
    let Q := S.preRound τ k B T s
    let P := Q.discard ((Finset.range (scaleCount Q)).biUnion
      (centers Q (5 ^ J) (2 ^ k) B))
    let Z := P.discard (unstableCenters Q P i)
    let bin : Fin n → ℕ := fun z => (Nat.log2 (S.mass z) + s.val) / T
    let U := Finset.univ.image bin
    let W := {b : ℕ // b ∈ U}
    let D' := max ((3 * (D + 1)) * (D + K + 1) *
      (t * ((2 ^ k) ^ (5 ^ i) * K *
        ryo.TargetCapacity.ballCapacity (D + K) (5 ^ i)) + 1))
      ((D + K + 1) * (t * ((2 ^ k) ^ (5 ^ i) * K *
        ryo.TargetCapacity.ballCapacity (D + K) (5 ^ i))) + (D + K))
    let cost : Finset W → ℝ := fun bits =>
      let bit := finiteBinBits U bits
      let R₀ := eligibleZeroSources Q Z (5 ^ i) bin bit
      let choice := highestTargets Q (5 ^ i) bin bit
      let a := 3 * 2 ^ (2 * (D + 1)) * (3 * (D + 1))
      let F := 2 ^ (2 * a + (3 * (D + 1)) * (D + 1))
      let small := smallSources Q R₀ choice ρ F
      (((Z.H.edgeFinset \ (Z.discard small).H.edgeFinset).card +
        ((Z.active ∩ small).biUnion Z.bag).card : ℕ) : ℝ)
    ∃ N : Finset W → State (ryo.PlaneDrawingBridge.graph g),
      (∀ bits : Finset W,
        (N bits).H = (Z.discard (smallSources Q
          (eligibleZeroSources Q Z (5 ^ i) bin (finiteBinBits U bits))
          (highestTargets Q (5 ^ i) bin (finiteBinBits U bits)) ρ
          (2 ^ (2 * (3 * 2 ^ (2 * (D + 1)) * (3 * (D + 1))) +
            (3 * (D + 1)) * (D + 1))))).H ∧
        (∀ x, (N bits).supportConflict.degree x ≤ D') ∧
        (∀ x y, (N bits).supportConflict.Adj x y →
          (N bits).mass x ≤ (N bits).mass y * 2 ^ k') ∧
        (∀ x y, (N bits).marked.Adj x y →
          (N bits).mass x ≤ (N bits).mass y * 2 ^ k') ∧
        (∀ u v, (N bits).UnmarkedCrossEdge u v →
          Z.UnmarkedCrossEdge u v ∧ S.UnmarkedCrossEdge u v)) ∧
      (∀ bits : Finset W,
        CoversActiveBags (Z.discard (smallSources Q
          (eligibleZeroSources Q Z (5 ^ i) bin (finiteBinBits U bits))
          (highestTargets Q (5 ^ i) bin (finiteBinBits U bits)) ρ
          (2 ^ (2 * (3 * 2 ^ (2 * (D + 1)) * (3 * (D + 1))) +
            (3 * (D + 1)) * (D + 1))))) (N bits)) ∧
      (∀ bits : Finset W,
        let bit := finiteBinBits U bits
        let R₀ := eligibleZeroSources Q Z (5 ^ i) bin bit
        let choice := highestTargets Q (5 ^ i) bin bit
        let F := 2 ^ (2 * (3 * 2 ^ (2 * (D + 1)) * (3 * (D + 1))) +
          (3 * (D + 1)) * (D + 1))
        let small := smallSources Q R₀ choice ρ F
        let R := R₀ \ small
        let live := Z.discard small
        let src := fun x => (insert x (others R choice x)).biUnion
          (ryo.StableCorridors.corridor Q.auxiliary Q.support (5 ^ i))
        SixthPhysicalOutput live (N bits) R choice src) ∧
      (∀ bits : Finset W, ∀ x y,
        (N bits).marked.Adj x y ↔
          (quotient (N bits).H (N bits).active (N bits).bag).Adj x y ∧
            (N bits).mass x ≤ (N bits).mass y * 2 ^ k' ∧
            (N bits).mass y ≤ (N bits).mass x * 2 ^ k') ∧
      ∀ (weight : Fin n × Fin n → ℝ), (∀ e, 0 ≤ weight e) →
      (Finset.univ.sum (fun (bits : Finset W) => cost bits +
        Finset.univ.sum (fun (e : Fin n × Fin n) =>
          if (N bits).UnmarkedCrossEdge e.1 e.2 then weight e else 0))) /
        (Fintype.card (Finset W) : ℝ) ≤
          ρ * ∑ x ∈ Q.active, (Q.mass x : ℝ) +
          (15 / 16 : ℝ) * ∑ e : Fin n × Fin n, weight e := by
  classical
  let Q := S.preRound τ k B T s
  let P := Q.discard ((Finset.range (scaleCount Q)).biUnion
    (centers Q (5 ^ J) (2 ^ k) B))
  let Z := P.discard (unstableCenters Q P i)
  let bin : Fin n → ℕ := fun z => (Nat.log2 (S.mass z) + s.val) / T
  let U := Finset.univ.image bin
  let W := {b : ℕ // b ∈ U}
  let D' := max ((3 * (D + 1)) * (D + K + 1) *
    (t * ((2 ^ k) ^ (5 ^ i) * K *
      ryo.TargetCapacity.ballCapacity (D + K) (5 ^ i)) + 1))
    ((D + K + 1) * (t * ((2 ^ k) ^ (5 ^ i) * K *
      ryo.TargetCapacity.ballCapacity (D + K) (5 ^ i))) + (D + K))
  let cost : Finset W → ℝ := fun bits =>
    let bit := finiteBinBits U bits
    let R₀ := eligibleZeroSources Q Z (5 ^ i) bin bit
    let choice := highestTargets Q (5 ^ i) bin bit
    let a := 3 * 2 ^ (2 * (D + 1)) * (3 * (D + 1))
    let F := 2 ^ (2 * a + (3 * (D + 1)) * (D + 1))
    let small := smallSources Q R₀ choice ρ F
    (((Z.H.edgeFinset \ (Z.discard small).H.edgeFinset).card +
      ((Z.active ∩ small).biUnion Z.bag).card : ℕ) : ℝ)
  obtain ⟨N, hround, hcover, hphysical, hmarks, hprogress⟩ :=
    exists_common_normalized_edge_progress_unoriented S τ hτ
      k B T s hT hk J i D K hi hD hcompare hmarkCompare hK hstrong
      ρ hρ t ht k' hOld hTarget hGroup hConflict
  have hcostpoint (bits : Finset W) :
      cost bits ≤ ρ * ∑ x ∈ Q.active, (Q.mass x : ℝ) := by
    exact preRound_sixth_discard_cost_le g hg hp S τ k B T s hT hk
      hcompare (finiteBinBits U bits) J D i hi hD ρ hρ.le
  have hcost :
      ∑ bits : Finset W, cost bits ≤
        (Fintype.card (Finset W) : ℝ) *
          (ρ * ∑ x ∈ Q.active, (Q.mass x : ℝ)) := by
    calc
      _ ≤ ∑ _bits : Finset W,
        ρ * ∑ x ∈ Q.active, (Q.mass x : ℝ) :=
          Finset.sum_le_sum (fun bits _ => hcostpoint bits)
      _ = _ := by simp [Finset.sum_const, nsmul_eq_mul]
  have hsuccess (e : Fin n × Fin n) :
      (1 / 16 : ℝ) * (Fintype.card (Finset W) : ℝ) ≤
        ∑ bits : Finset W,
          if ¬(N bits).UnmarkedCrossEdge e.1 e.2 then (1 : ℝ) else 0 := by
    have hcard : Fintype.card (Finset W) = 2 ^ U.card := by simp [W]
    have hfreq : 2 ^ U.card ≤ 16 *
        ((Finset.univ.powerset).filter (fun bits : Finset W =>
          ¬(N bits).UnmarkedCrossEdge e.1 e.2)).card := by
      by_cases hz : Z.UnmarkedCrossEdge e.1 e.2
      · simpa only [show 2 ^ 4 = 16 from by decide] using
          hprogress e.1 e.2 hz
      · have hall : ∀ bits : Finset W,
            ¬(N bits).UnmarkedCrossEdge e.1 e.2 := by
          intro bits hn
          exact hz ((hround bits).2.2.2.2 e.1 e.2 hn).1
        have hpow : 0 < 2 ^ U.card := by positivity
        simpa [hall, Finset.card_powerset, W] using
          (Nat.le_mul_of_pos_right (by omega : 1 ≤ 16) hpow)
    have hreal : ((2 ^ U.card : ℕ) : ℝ) ≤
        16 * (((Finset.univ.powerset).filter (fun bits : Finset W =>
          ¬(N bits).UnmarkedCrossEdge e.1 e.2)).card : ℝ) := by
      exact_mod_cast hfreq
    have huniv : (Finset.univ : Finset W).powerset = Finset.univ := by
      ext bits
      simp
    rw [huniv] at hreal
    simp only [Finset.sum_boole]
    rw [hcard]
    nlinarith
  refine ⟨N, hround, hcover, hphysical, hmarks, ?_⟩
  intro weight hw
  have havg := finite_cost_and_progress_average cost weight
    (fun e bits => ¬(N bits).UnmarkedCrossEdge e.1 e.2)
    (ρ * ∑ x ∈ Q.active, (Q.mass x : ℝ)) (1 / 16) hw hcost
    (by
      intro e
      convert hsuccess e using 1
      apply Finset.sum_congr rfl
      intro bits _
      by_cases hb : ¬(N bits).UnmarkedCrossEdge e.1 e.2 <;> simp [hb])
  have heq (bits : Finset W) :
      (∑ e : Fin n × Fin n,
        if ¬(N bits).UnmarkedCrossEdge e.1 e.2 then (0 : ℝ) else weight e) =
      ∑ e : Fin n × Fin n,
        if (N bits).UnmarkedCrossEdge e.1 e.2 then weight e else 0 := by
    apply Finset.sum_congr rfl
    intro e _
    by_cases he : (N bits).UnmarkedCrossEdge e.1 e.2 <;> simp [he]
  change (Finset.univ.sum (fun (bits : Finset W) =>
    cost bits + (∑ e : Fin n × Fin n,
      if (N bits).UnmarkedCrossEdge e.1 e.2 then weight e else 0))) /
        (Fintype.card (Finset W) : ℝ) ≤
      ρ * ∑ x ∈ Q.active, (Q.mass x : ℝ) +
        (15 / 16 : ℝ) * ∑ e : Fin n × Fin n, weight e
  have hsum :
      (Finset.univ.sum (fun (bits : Finset W) =>
        cost bits + (∑ e : Fin n × Fin n,
          if (N bits).UnmarkedCrossEdge e.1 e.2 then weight e else 0))) =
      Finset.univ.sum (fun (bits : Finset W) =>
        cost bits + (∑ e : Fin n × Fin n,
          if ¬(N bits).UnmarkedCrossEdge e.1 e.2 then (0 : ℝ) else weight e)) := by
    apply Finset.sum_congr rfl
    intro bits _
    rw [heq bits]
  rw [hsum]
  convert havg using 1 <;> ring

end ryo.Planar.TargetChoice
end Unit246
open scoped Classical BigOperators
open Finset SimpleGraph ryo.Planar ryo.Planar.BagState ryo.Planar.TargetChoice
open ryo.Planar.ExceptionalActualCenters ryo.Planar.ChoiceFamily
theorem solution
    {n : ℕ} (g : AtlasA.Graph n) (hg : AtlasA.simple g)
    (hp : AtlasA.plane g)
    (S : State (ryo.PlaneDrawingBridge.graph g))
    (τ : ℝ) (hτ : 0 < τ)
    (k B T : ℕ) (s : Fin T) (hT : 0 < T) (hk : k < T)
    (J i D K : ℕ) (hi : i < J)
    (hD : ∀ x, S.supportConflict.degree x ≤ D)
    (hcompare : ∀ x y, S.supportConflict.Adj x y →
      S.mass x ≤ S.mass y * 2 ^ k)
    (hmarkCompare : ∀ x y, S.marked.Adj x y →
      S.mass x ≤ S.mass y * 2 ^ k)
    (hK : (2 ^ k : ℝ) ≤ (K : ℝ) * τ)
    (hstrong : 2 ^ T * (2 ^ k) ^ (5 ^ i) < B)
    (ρ : ℝ) (hρ : 0 < ρ) (t : ℕ)
    (ht :
      let a := 3 * 2 ^ (2 * (D + 1)) * (3 * (D + 1))
      let F := 2 ^ (2 * a + (3 * (D + 1)) * (D + 1))
      ((2 ^ T * F : ℕ) : ℝ) ≤ ρ * (t : ℝ))
    (k' : ℕ) (hOld : 2 ^ k ≤ 2 ^ k')
    (hTarget : t ≤ 2 ^ k')
    (hGroup : (2 ^ k) ^ (5 ^ i) * K *
      ryo.TargetCapacity.ballCapacity (D + K) (5 ^ i) ≤ 2 ^ k')
    (hConflict :
      let C := (2 ^ k) ^ (5 ^ i) * K *
        ryo.TargetCapacity.ballCapacity (D + K) (5 ^ i)
      let H := max (C * (2 ^ k) * t)
        (max (C * (2 ^ k)) (max ((2 ^ k) * t) (2 ^ k)))
      H ≤ 2 ^ k') :
    let Q := S.preRound τ k B T s
    let P := Q.discard ((Finset.range (scaleCount Q)).biUnion
      (centers Q (5 ^ J) (2 ^ k) B))
    let Z := P.discard (unstableCenters Q P i)
    let bin : Fin n → ℕ := fun z => (Nat.log2 (S.mass z) + s.val) / T
    let U := Finset.univ.image bin
    let W := {b : ℕ // b ∈ U}
    let D' := max ((3 * (D + 1)) * (D + K + 1) *
      (t * ((2 ^ k) ^ (5 ^ i) * K *
        ryo.TargetCapacity.ballCapacity (D + K) (5 ^ i)) + 1))
      ((D + K + 1) * (t * ((2 ^ k) ^ (5 ^ i) * K *
        ryo.TargetCapacity.ballCapacity (D + K) (5 ^ i))) + (D + K))
    let cost : Finset W → ℝ := fun bits =>
      let bit := finiteBinBits U bits
      let R₀ := eligibleZeroSources Q Z (5 ^ i) bin bit
      let choice := highestTargets Q (5 ^ i) bin bit
      let a := 3 * 2 ^ (2 * (D + 1)) * (3 * (D + 1))
      let F := 2 ^ (2 * a + (3 * (D + 1)) * (D + 1))
      let small := smallSources Q R₀ choice ρ F
      (((Z.H.edgeFinset \ (Z.discard small).H.edgeFinset).card +
        ((Z.active ∩ small).biUnion Z.bag).card : ℕ) : ℝ)
    ∃ N : Finset W → State (ryo.PlaneDrawingBridge.graph g),
      (∀ bits : Finset W,
        (N bits).H = (Z.discard (smallSources Q
          (eligibleZeroSources Q Z (5 ^ i) bin (finiteBinBits U bits))
          (highestTargets Q (5 ^ i) bin (finiteBinBits U bits)) ρ
          (2 ^ (2 * (3 * 2 ^ (2 * (D + 1)) * (3 * (D + 1))) +
            (3 * (D + 1)) * (D + 1))))).H ∧
        (∀ x, (N bits).supportConflict.degree x ≤ D') ∧
        (∀ x y, (N bits).supportConflict.Adj x y →
          (N bits).mass x ≤ (N bits).mass y * 2 ^ k') ∧
        (∀ x y, (N bits).marked.Adj x y →
          (N bits).mass x ≤ (N bits).mass y * 2 ^ k') ∧
        (∀ u v, (N bits).UnmarkedCrossEdge u v →
          Z.UnmarkedCrossEdge u v ∧ S.UnmarkedCrossEdge u v)) ∧
      (∀ bits : Finset W,
        CoversActiveBags (Z.discard (smallSources Q
          (eligibleZeroSources Q Z (5 ^ i) bin (finiteBinBits U bits))
          (highestTargets Q (5 ^ i) bin (finiteBinBits U bits)) ρ
          (2 ^ (2 * (3 * 2 ^ (2 * (D + 1)) * (3 * (D + 1))) +
            (3 * (D + 1)) * (D + 1))))) (N bits)) ∧
      (∀ bits : Finset W,
        let bit := finiteBinBits U bits
        let R₀ := eligibleZeroSources Q Z (5 ^ i) bin bit
        let choice := highestTargets Q (5 ^ i) bin bit
        let F := 2 ^ (2 * (3 * 2 ^ (2 * (D + 1)) * (3 * (D + 1))) +
          (3 * (D + 1)) * (D + 1))
        let small := smallSources Q R₀ choice ρ F
        let R := R₀ \ small
        let live := Z.discard small
        let src := fun x => (insert x (others R choice x)).biUnion
          (ryo.StableCorridors.corridor Q.auxiliary Q.support (5 ^ i))
        SixthPhysicalOutput live (N bits) R choice src) ∧
      (∀ bits : Finset W, ∀ x y,
        (N bits).marked.Adj x y ↔
          (quotient (N bits).H (N bits).active (N bits).bag).Adj x y ∧
            (N bits).mass x ≤ (N bits).mass y * 2 ^ k' ∧
            (N bits).mass y ≤ (N bits).mass x * 2 ^ k') ∧
      ∀ (weight : Fin n × Fin n → ℝ), (∀ e, 0 ≤ weight e) →
      (Finset.univ.sum (fun (bits : Finset W) => cost bits +
        Finset.univ.sum (fun (e : Fin n × Fin n) =>
          if (N bits).UnmarkedCrossEdge e.1 e.2 then weight e else 0))) /
        (Fintype.card (Finset W) : ℝ) ≤
          ρ * ∑ x ∈ Q.active, (Q.mass x : ℝ) +
          (15 / 16 : ℝ) * ∑ e : Fin n × Fin n, weight e :=
  @ryo.Planar.TargetChoice.exists_weight_uniform_normalized_sixth_distribution_physical n g hg hp S τ hτ k B T s hT hk J i D K hi hD hcompare hmarkCompare hK hstrong ρ hρ t ht k' hOld hTarget hGroup hConflict
-- Includes adapted PaperLib and PlaneEuler433 sources from google-deepmind/formal-papers, revision 6fbdced1be1cb1154052f19f5ca64052e32dc819. Local changes include Lean 4.33.1 ports and consolidation into one file.
-- 
--                                  Apache License
--                            Version 2.0, January 2004
--                         http://www.apache.org/licenses/
-- 
--    TERMS AND CONDITIONS FOR USE, REPRODUCTION, AND DISTRIBUTION
-- 
--    1. Definitions.
-- 
--       "License" shall mean the terms and conditions for use, reproduction,
--       and distribution as defined by Sections 1 through 9 of this document.
-- 
--       "Licensor" shall mean the copyright owner or entity authorized by
--       the copyright owner that is granting the License.
-- 
--       "Legal Entity" shall mean the union of the acting entity and all
--       other entities that control, are controlled by, or are under common
--       control with that entity. For the purposes of this definition,
--       "control" means (i) the power, direct or indirect, to cause the
--       direction or management of such entity, whether by contract or
--       otherwise, or (ii) ownership of fifty percent (50%) or more of the
--       outstanding shares, or (iii) beneficial ownership of such entity.
-- 
--       "You" (or "Your") shall mean an individual or Legal Entity
--       exercising permissions granted by this License.
-- 
--       "Source" form shall mean the preferred form for making modifications,
--       including but not limited to software source code, documentation
--       source, and configuration files.
-- 
--       "Object" form shall mean any form resulting from mechanical
--       transformation or translation of a Source form, including but
--       not limited to compiled object code, generated documentation,
--       and conversions to other media types.
-- 
--       "Work" shall mean the work of authorship, whether in Source or
--       Object form, made available under the License, as indicated by a
--       copyright notice that is included in or attached to the work
--       (an example is provided in the Appendix below).
-- 
--       "Derivative Works" shall mean any work, whether in Source or Object
--       form, that is based on (or derived from) the Work and for which the
--       editorial revisions, annotations, elaborations, or other modifications
--       represent, as a whole, an original work of authorship. For the purposes
--       of this License, Derivative Works shall not include works that remain
--       separable from, or merely link (or bind by name) to the interfaces of,
--       the Work and Derivative Works thereof.
-- 
--       "Contribution" shall mean any work of authorship, including
--       the original version of the Work and any modifications or additions
--       to that Work or Derivative Works thereof, that is intentionally
--       submitted to Licensor for inclusion in the Work by the copyright owner
--       or by an individual or Legal Entity authorized to submit on behalf of
--       the copyright owner. For the purposes of this definition, "submitted"
--       means any form of electronic, verbal, or written communication sent
--       to the Licensor or its representatives, including but not limited to
--       communication on electronic mailing lists, source code control systems,
--       and issue tracking systems that are managed by, or on behalf of, the
--       Licensor for the purpose of discussing and improving the Work, but
--       excluding communication that is conspicuously marked or otherwise
--       designated in writing by the copyright owner as "Not a Contribution."
-- 
--       "Contributor" shall mean Licensor and any individual or Legal Entity
--       on behalf of whom a Contribution has been received by Licensor and
--       subsequently incorporated within the Work.
-- 
--    2. Grant of Copyright License. Subject to the terms and conditions of
--       this License, each Contributor hereby grants to You a perpetual,
--       worldwide, non-exclusive, no-charge, royalty-free, irrevocable
--       copyright license to reproduce, prepare Derivative Works of,
--       publicly display, publicly perform, sublicense, and distribute the
--       Work and such Derivative Works in Source or Object form.
-- 
--    3. Grant of Patent License. Subject to the terms and conditions of
--       this License, each Contributor hereby grants to You a perpetual,
--       worldwide, non-exclusive, no-charge, royalty-free, irrevocable
--       (except as stated in this section) patent license to make, have made,
--       use, offer to sell, sell, import, and otherwise transfer the Work,
--       where such license applies only to those patent claims licensable
--       by such Contributor that are necessarily infringed by their
--       Contribution(s) alone or by combination of their Contribution(s)
--       with the Work to which such Contribution(s) was submitted. If You
--       institute patent litigation against any entity (including a
--       cross-claim or counterclaim in a lawsuit) alleging that the Work
--       or a Contribution incorporated within the Work constitutes direct
--       or contributory patent infringement, then any patent licenses
--       granted to You under this License for that Work shall terminate
--       as of the date such litigation is filed.
-- 
--    4. Redistribution. You may reproduce and distribute copies of the
--       Work or Derivative Works thereof in any medium, with or without
--       modifications, and in Source or Object form, provided that You
--       meet the following conditions:
-- 
--       (a) You must give any other recipients of the Work or
--           Derivative Works a copy of this License; and
-- 
--       (b) You must cause any modified files to carry prominent notices
--           stating that You changed the files; and
-- 
--       (c) You must retain, in the Source form of any Derivative Works
--           that You distribute, all copyright, patent, trademark, and
--           attribution notices from the Source form of the Work,
--           excluding those notices that do not pertain to any part of
--           the Derivative Works; and
-- 
--       (d) If the Work includes a "NOTICE" text file as part of its
--           distribution, then any Derivative Works that You distribute must
--           include a readable copy of the attribution notices contained
--           within such NOTICE file, excluding those notices that do not
--           pertain to any part of the Derivative Works, in at least one
--           of the following places: within a NOTICE text file distributed
--           as part of the Derivative Works; within the Source form or
--           documentation, if provided along with the Derivative Works; or,
--           within a display generated by the Derivative Works, if and
--           wherever such third-party notices normally appear. The contents
--           of the NOTICE file are for informational purposes only and
--           do not modify the License. You may add Your own attribution
--           notices within Derivative Works that You distribute, alongside
--           or as an addendum to the NOTICE text from the Work, provided
--           that such additional attribution notices cannot be construed
--           as modifying the License.
-- 
--       You may add Your own copyright statement to Your modifications and
--       may provide additional or different license terms and conditions
--       for use, reproduction, or distribution of Your modifications, or
--       for any such Derivative Works as a whole, provided Your use,
--       reproduction, and distribution of the Work otherwise complies with
--       the conditions stated in this License.
-- 
--    5. Submission of Contributions. Unless You explicitly state otherwise,
--       any Contribution intentionally submitted for inclusion in the Work
--       by You to the Licensor shall be under the terms and conditions of
--       this License, without any additional terms or conditions.
--       Notwithstanding the above, nothing herein shall supersede or modify
--       the terms of any separate license agreement you may have executed
--       with Licensor regarding such Contributions.
-- 
--    6. Trademarks. This License does not grant permission to use the trade
--       names, trademarks, service marks, or product names of the Licensor,
--       except as required for reasonable and customary use in describing the
--       origin of the Work and reproducing the content of the NOTICE file.
-- 
--    7. Disclaimer of Warranty. Unless required by applicable law or
--       agreed to in writing, Licensor provides the Work (and each
--       Contributor provides its Contributions) on an "AS IS" BASIS,
--       WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or
--       implied, including, without limitation, any warranties or conditions
--       of TITLE, NON-INFRINGEMENT, MERCHANTABILITY, or FITNESS FOR A
--       PARTICULAR PURPOSE. You are solely responsible for determining the
--       appropriateness of using or redistributing the Work and assume any
--       risks associated with Your exercise of permissions under this License.
-- 
--    8. Limitation of Liability. In no event and under no legal theory,
--       whether in tort (including negligence), contract, or otherwise,
--       unless required by applicable law (such as deliberate and grossly
--       negligent acts) or agreed to in writing, shall any Contributor be
--       liable to You for damages, including any direct, indirect, special,
--       incidental, or consequential damages of any character arising as a
--       result of this License or out of the use or inability to use the
--       Work (including but not limited to damages for loss of goodwill,
--       work stoppage, computer failure or malfunction, or any and all
--       other commercial damages or losses), even if such Contributor
--       has been advised of the possibility of such damages.
-- 
--    9. Accepting Warranty or Additional Liability. While redistributing
--       the Work or Derivative Works thereof, You may choose to offer,
--       and charge a fee for, acceptance of support, warranty, indemnity,
--       or other liability obligations and/or rights consistent with this
--       License. However, in accepting such obligations, You may act only
--       on Your own behalf and on Your sole responsibility, not on behalf
--       of any other Contributor, and only if You agree to indemnify,
--       defend, and hold each Contributor harmless for any liability
--       incurred by, or claims asserted against, such Contributor by reason
--       of your accepting any such warranty or additional liability.
-- 
--    END OF TERMS AND CONDITIONS
-- 
--    APPENDIX: How to apply the Apache License to your work.
-- 
--       To apply the Apache License to your work, attach the following
--       boilerplate notice, with the fields enclosed by brackets "[]"
--       replaced with your own identifying information. (Don't include
--       the brackets!)  The text should be enclosed in the appropriate
--       comment syntax for the file format. We also recommend that a
--       file or class name and description of purpose be included on the
--       same "printed page" as the copyright notice for easier
--       identification within third-party archives.
-- 
--    Copyright [yyyy] [name of copyright owner]
-- 
--    Licensed under the Apache License, Version 2.0 (the "License");
--    you may not use this file except in compliance with the License.
--    You may obtain a copy of the License at
-- 
--        http://www.apache.org/licenses/LICENSE-2.0
-- 
--    Unless required by applicable law or agreed to in writing, software
--    distributed under the License is distributed on an "AS IS" BASIS,
--    WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
--    See the License for the specific language governing permissions and
--    limitations under the License.