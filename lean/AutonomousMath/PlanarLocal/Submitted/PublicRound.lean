import Theorems.Thm_ryo4376_Sixth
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

end ryo.Planar.BagState
namespace ryo.Planar.BagState
open scoped Classical

end ryo.Planar.BagState
namespace ryo.Planar.BagState
open scoped Classical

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

end ryo.Planar.BagState
end Unit23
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

end ryo.Planar.ChoiceFamily
end Unit38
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
section Unit44
-- ryo.SamplingIndependent
open Finset SimpleGraph
open scoped Classical
namespace ryo.SamplingIndependent

/-- A prescribed conflict-independent set of at most `k` targets all
survives the same half-sample with probability at least
`2^(-k(D+1))`. The statement is denominator-free. -/
theorem independent_retained_fraction {W : Type*}
    [Fintype W] [DecidableEq W]
    (C : SimpleGraph W) (D k : ℕ) (hdeg : ∀ z, C.degree z ≤ D)
    (I : Finset W) (hind : C.IsIndepSet (I : Set W))
    (hI : I.card ≤ k) :
    2 ^ Fintype.card W ≤ 2 ^ (k * (D + 1)) *
      ((Finset.univ.powerset).filter
        (fun S => ∀ x ∈ I, ryo.SamplingCount.sampledRetained C S x)).card := by
  classical
  let J := I.biUnion (fun x => C.neighborFinset x)
  have hIJ : Disjoint I J := by
    apply Finset.disjoint_left.mpr
    intro x hxI hxJ
    obtain ⟨y, hyI, hxy⟩ := Finset.mem_biUnion.mp hxJ
    have hyx : C.Adj y x := (C.mem_neighborFinset y x).mp hxy
    exact (C.isIndepSet_iff.mp hind hxI hyI (by
      intro h
      subst y
      exact C.irrefl hyx)) hyx.symm
  have hJ : J.card ≤ I.card * D := by
    dsimp [J]
    apply Finset.card_biUnion_le_card_mul
    intro x hx
    simpa only [C.card_neighborFinset_eq_degree] using hdeg x
  have hB : I.card + J.card ≤ k * (D + 1) := by
    nlinarith
  have hcount := ryo.SamplingCount.sample_count_fraction
    I J hIJ (k * (D + 1)) hB
  have hsub : (Finset.univ.powerset).filter
      (fun S => I ⊆ S ∧ Disjoint S J) ⊆
      (Finset.univ.powerset).filter
        (fun S => ∀ x ∈ I, ryo.SamplingCount.sampledRetained C S x) := by
    intro S hS
    obtain ⟨hSU, hIS, hSJ⟩ := Finset.mem_filter.mp hS
    apply Finset.mem_filter.mpr
    refine ⟨hSU, ?_⟩
    intro x hx
    refine ⟨hIS hx, ?_⟩
    exact Finset.disjoint_of_subset_right
      (Finset.subset_biUnion_of_mem (fun w => C.neighborFinset w) hx) hSJ
  exact hcount.trans
    (Nat.mul_le_mul_left _ (Finset.card_le_card hsub))

end ryo.SamplingIndependent
end Unit44
section Unit45
-- ryo.ExceptionalCounting
open Finset
open scoped Classical BigOperators
namespace ryo.Planar.ExceptionalCounting

/-- A denominator-free transfer from per-center survival and a per-sample
planar incidence bound to the number of exceptional centers. -/
theorem sampled_sources_le_targets {Ω S T : Type*}
    [Fintype Ω] [Fintype S] [Fintype T]
    (keep : S → Ω → Prop) (retain : T → Ω → Prop)
    (M a : ℕ) (hne : 0 < Fintype.card Ω)
    (hsurvive : ∀ s : S, Fintype.card Ω ≤
      M * ((Finset.univ : Finset Ω).filter (keep s)).card)
    (hplane : ∀ ω : Ω,
      ((Finset.univ : Finset S).filter (fun s => keep s ω)).card ≤
      a * ((Finset.univ : Finset T).filter (fun t => retain t ω)).card) :
    Fintype.card S ≤ M * a * Fintype.card T := by
  classical
  have hsurvsum : Fintype.card S * Fintype.card Ω ≤
      M * ∑ s : S, ((Finset.univ : Finset Ω).filter (keep s)).card := by
    calc
      Fintype.card S * Fintype.card Ω = ∑ _s : S, Fintype.card Ω := by
        simp [Finset.sum_const]
      _ ≤ ∑ s : S, M * ((Finset.univ : Finset Ω).filter (keep s)).card := by
        exact Finset.sum_le_sum (fun s hs => hsurvive s)
      _ = M * ∑ s : S, ((Finset.univ : Finset Ω).filter (keep s)).card := by
        rw [Finset.mul_sum]
  have hswap : (∑ s : S, ((Finset.univ : Finset Ω).filter (keep s)).card) =
      ∑ ω : Ω, ((Finset.univ : Finset S).filter (fun s => keep s ω)).card := by
    simp only [Finset.card_filter]
    rw [Finset.sum_comm]
  rw [hswap] at hsurvsum
  have hplanessum :
      (∑ ω : Ω, ((Finset.univ : Finset S).filter (fun s => keep s ω)).card) ≤
      a * ∑ ω : Ω, ((Finset.univ : Finset T).filter (fun t => retain t ω)).card := by
    calc
      _ ≤ ∑ ω : Ω, a * ((Finset.univ : Finset T).filter (fun t => retain t ω)).card := by
        exact Finset.sum_le_sum (fun ω hω => hplane ω)
      _ = _ := by rw [Finset.mul_sum]
  have htargetsum :
      (∑ ω : Ω, ((Finset.univ : Finset T).filter (fun t => retain t ω)).card) ≤
      Fintype.card Ω * Fintype.card T := by
    calc
      _ ≤ ∑ _ω : Ω, Fintype.card T := by
        exact Finset.sum_le_sum (fun ω hω => Finset.card_filter_le _ _)
      _ = _ := by simp [Finset.sum_const]
  have htotal : Fintype.card S * Fintype.card Ω ≤
      (M * a * Fintype.card T) * Fintype.card Ω := by
    calc
      _ ≤ M * ∑ ω : Ω, ((Finset.univ : Finset S).filter (fun s => keep s ω)).card := hsurvsum
      _ ≤ M * (a * ∑ ω : Ω, ((Finset.univ : Finset T).filter (fun t => retain t ω)).card) := Nat.mul_le_mul_left _ hplanessum
      _ ≤ M * (a * (Fintype.card Ω * Fintype.card T)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ htargetsum)
      _ = _ := by ac_rfl
  exact Nat.le_of_mul_le_mul_right htotal hne

/-- For a planar incidence graph, four target edges per surviving source
leave at most three surviving targets per source after cancellation. -/
theorem sampled_sources_le_targets_of_planarity {Ω S T : Type*}
    [Fintype Ω] [Fintype S] [Fintype T]
    (keep : S → Ω → Prop) (retain : T → Ω → Prop)
    (M : ℕ) (hne : 0 < Fintype.card Ω)
    (hsurvive : ∀ s : S, Fintype.card Ω ≤
      M * ((Finset.univ : Finset Ω).filter (keep s)).card)
    (hplane : ∀ ω : Ω,
      4 * ((Finset.univ : Finset S).filter (fun s => keep s ω)).card ≤
      3 * (((Finset.univ : Finset S).filter (fun s => keep s ω)).card +
        ((Finset.univ : Finset T).filter (fun t => retain t ω)).card)) :
    Fintype.card S ≤ M * 3 * Fintype.card T := by
  apply sampled_sources_le_targets keep retain M 3 hne hsurvive
  intro ω
  have h := hplane ω
  omega

/-- Independent target witnesses give an explicit center-count bound once
the retained centers and retained targets form planar incidence minors in
every half-sample. No probabilistic axiom or measure is used. -/
theorem independent_centers_le_targets {W S T : Type*}
    [Fintype W] [DecidableEq W] [Fintype S] [Fintype T]
    (C : SimpleGraph W) (D k : ℕ)
    (hdeg : ∀ w, C.degree w ≤ D)
    (I : S → Finset W)
    (hind : ∀ s, C.IsIndepSet (I s : Set W))
    (hI : ∀ s, (I s).card ≤ k)
    (retain : T → Finset W → Prop)
    (hplane : ∀ ω : Finset W,
      4 * ((Finset.univ : Finset S).filter (fun s =>
        ∀ x ∈ I s, ryo.SamplingCount.sampledRetained C ω x)).card ≤
      3 * (((Finset.univ : Finset S).filter (fun s =>
        ∀ x ∈ I s, ryo.SamplingCount.sampledRetained C ω x)).card +
        ((Finset.univ : Finset T).filter (fun t => retain t ω)).card)) :
    Fintype.card S ≤ 2 ^ (k * (D + 1)) * 3 * Fintype.card T := by
  classical
  apply sampled_sources_le_targets_of_planarity
    (fun s ω => ∀ x ∈ I s, ryo.SamplingCount.sampledRetained C ω x)
    retain (2 ^ (k * (D + 1))) (Fintype.card_pos)
  · intro s
    have h := ryo.SamplingIndependent.independent_retained_fraction
      C D k hdeg (I s) (hind s) (hI s)
    have hspace : ((Finset.univ : Finset W).powerset) =
        (Finset.univ : Finset (Finset W)) := by
      ext z
      simp
    rw [hspace] at h
    simp only [Fintype.card_finset]
    convert h using 1
    congr 1
    apply congrArg Finset.card
    ext ω
    simp
  · intro ω
    convert hplane ω using 1
    · simp only [Finset.card_filter]
      congr 1
      apply Finset.sum_congr rfl
      intro z hz
      by_cases hp : ∀ x ∈ I z, ryo.SamplingCount.sampledRetained C ω x <;>
        simp [hp]
    · simp only [Finset.card_filter]
      apply congrArg (fun z : ℕ => 3 * z)
      apply congrArg₂ (· + ·)
      · apply Finset.sum_congr rfl
        intro z hz
        by_cases hp : ∀ x ∈ I z, ryo.SamplingCount.sampledRetained C ω x <;>
          simp [hp]
      · rfl

end ryo.Planar.ExceptionalCounting
end Unit45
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

section Unit58
-- ryo.ExceptionalMinor
open SimpleGraph
open scoped Classical BigOperators
namespace ryo.Planar.ExceptionalMinor

/-- The bipartite incidence graph of disjoint source and target branches. -/
def incidenceGraph {S T : Type*} (R : S → T → Prop) : SimpleGraph (S ⊕ T) :=
  SimpleGraph.fromRel (fun a b => ∃ s t, a = Sum.inl s ∧ b = Sum.inr t ∧ R s t)

theorem incidence_adj_inl_inr {S T : Type*} (R : S → T → Prop) (s : S) (t : T) :
    (incidenceGraph R).Adj (Sum.inl s) (Sum.inr t) ↔ R s t := by
  simp [incidenceGraph, SimpleGraph.fromRel_adj]

theorem incidence_adj_inl_inl {S T : Type*} (R : S → T → Prop) (s s' : S) :
    ¬ (incidenceGraph R).Adj (Sum.inl s) (Sum.inl s') := by
  simp [incidenceGraph, SimpleGraph.fromRel_adj]

theorem incidence_adj_inr_inr {S T : Type*} (R : S → T → Prop) (t t' : T) :
    ¬ (incidenceGraph R).Adj (Sum.inr t) (Sum.inr t') := by
  simp [incidenceGraph, SimpleGraph.fromRel_adj]

theorem incidence_bipartite {S T : Type*} [Fintype S] [Fintype T]
    (R : S → T → Prop) :
    (incidenceGraph R).IsBipartiteWith
      (↑((Finset.univ : Finset S).image (Sum.inl : S → S ⊕ T)) : Set (S ⊕ T))
      (↑((Finset.univ : Finset T).image (Sum.inr : T → S ⊕ T)) : Set (S ⊕ T)) := by
  classical
  constructor
  · apply Set.disjoint_left.mpr
    intro w hw hw'
    rcases w with ⟨s⟩ | ⟨t⟩
    · simp at hw'
    · simp at hw
  · intro w w' h
    cases w with
    | inl s =>
        cases w' with
        | inl s' => exact (incidence_adj_inl_inl R s s' h).elim
        | inr t => simp
    | inr t =>
        cases w' with
        | inl s => simp
        | inr t' => exact (incidence_adj_inr_inr R t t' h).elim

theorem incidence_degree_inl {S T : Type*} [Fintype S] [Fintype T]
    (R : S → T → Prop) (s : S) :
    (incidenceGraph R).degree (Sum.inl s) =
      ((Finset.univ : Finset T).filter (R s)).card := by
  classical
  let N : Finset T := (Finset.univ : Finset T).filter (R s)
  have heq : (incidenceGraph R).neighborFinset (Sum.inl s) =
      N.image (Sum.inr : T → S ⊕ T) := by
    ext w
    cases w with
    | inl s' => simp [incidence_adj_inl_inl, N]
    | inr t => simp [incidence_adj_inl_inr, N]
  rw [← SimpleGraph.card_neighborFinset_eq_degree, heq]
  exact Finset.card_image_of_injective N Sum.inr_injective

theorem incidence_edges_eq_sum {S T : Type*} [Fintype S] [Fintype T]
    (R : S → T → Prop) :
    (incidenceGraph R).edgeSet.ncard =
      ∑ s : S, ((Finset.univ : Finset T).filter (R s)).card := by
  classical
  let H := incidenceGraph R
  have hbip := incidence_bipartite R
  have heq := SimpleGraph.isBipartiteWith_sum_degrees_eq_card_edges hbip
  calc
    H.edgeSet.ncard = H.edgeFinset.card := by
      rw [← H.coe_edgeFinset, Set.ncard_coe_finset]
    _ = ∑ w ∈ ((Finset.univ : Finset S).image (Sum.inl : S → S ⊕ T)),
        H.degree w := heq.symm
    _ = ∑ s : S, H.degree (Sum.inl s) := by
      rw [Finset.sum_image]
      intro x hx y hy h
      exact Sum.inl_injective h
    _ = ∑ s : S, ((Finset.univ : Finset T).filter (R s)).card := by
      apply Finset.sum_congr rfl
      intro s hs
      exact incidence_degree_inl R s

/-- Disjoint connected source and target supports turn every witnessed
incidence into an edge of a planar branch-set minor. -/
theorem incidence_minor_edge_bound {V S T : Type*}
    [Finite V] [Finite S] [Finite T]
    (G : SimpleGraph V) {RG : G.RotationScheme} (hplanar : RG.IsPlanarMap)
    (source : S → Set V) (target : T → Set V) (R : S → T → Prop)
    (hSne : ∀ s, (source s).Nonempty)
    (hTne : ∀ t, (target t).Nonempty)
    (hSconn : ∀ s, (G.induce (source s)).Connected)
    (hTconn : ∀ t, (G.induce (target t)).Connected)
    (hSS : ∀ s s', s ≠ s' → Disjoint (source s) (source s'))
    (hTT : ∀ t t', t ≠ t' → Disjoint (target t) (target t'))
    (hST : ∀ s t, Disjoint (source s) (target t))
    (hconnector : ∀ s t, R s t →
      ∃ u ∈ source s, ∃ v ∈ target t, G.Adj u v) :
    (incidenceGraph R).edgeSet.ncard ≤
      3 * (Nat.card S + Nat.card T) := by
  let B : S ⊕ T → Set V := fun w =>
    match w with
    | .inl s => source s
    | .inr t => target t
  have hBne : ∀ w, (B w).Nonempty := by
    intro w
    cases w with
    | inl s => exact hSne s
    | inr t => exact hTne t
  have hBconn : ∀ w, (G.induce (B w)).Connected := by
    intro w
    cases w with
    | inl s => exact hSconn s
    | inr t => exact hTconn t
  have hBdisj : ∀ {w w'}, w ≠ w' → Disjoint (B w) (B w') := by
    intro w w' hne
    cases w with
    | inl s =>
        cases w' with
        | inl s' =>
            exact hSS s s' (by intro h; exact hne (congrArg Sum.inl h))
        | inr t => exact hST s t
    | inr t =>
        cases w' with
        | inl s => exact (hST s t).symm
        | inr t' =>
            exact hTT t t' (by intro h; exact hne (congrArg Sum.inr h))
  have hBadj : ∀ {w w'}, (incidenceGraph R).Adj w w' →
      ∃ u ∈ B w, ∃ v ∈ B w', G.Adj u v := by
    intro w w' hadj
    cases w with
    | inl s =>
        cases w' with
        | inl s' => exact (incidence_adj_inl_inl R s s' hadj).elim
        | inr t => exact hconnector s t ((incidence_adj_inl_inr R s t).mp hadj)
    | inr t =>
        cases w' with
        | inl s =>
            obtain ⟨u, hu, v, hv, huv⟩ :=
              hconnector s t ((incidence_adj_inl_inr R s t).mp hadj.symm)
            exact ⟨v, hv, u, hu, huv.symm⟩
        | inr t' => exact (incidence_adj_inr_inr R t t' hadj).elim
  have h := hplanar.branchSet_edge_bound B hBne hBconn hBdisj hBadj
  simpa only [Nat.card_sum] using h

/-- A planar incidence graph cannot have too many witnesses per source,
provided every witness is realized by disjoint connected branch sets. -/
theorem incidence_source_count_bound {V S T : Type*}
    [Finite V] [Fintype S] [Fintype T]
    (G : SimpleGraph V) {RG : G.RotationScheme} (hplanar : RG.IsPlanarMap)
    (source : S → Set V) (target : T → Set V) (R : S → T → Prop)
    (hSne : ∀ s, (source s).Nonempty)
    (hTne : ∀ t, (target t).Nonempty)
    (hSconn : ∀ s, (G.induce (source s)).Connected)
    (hTconn : ∀ t, (G.induce (target t)).Connected)
    (hSS : ∀ s s', s ≠ s' → Disjoint (source s) (source s'))
    (hTT : ∀ t t', t ≠ t' → Disjoint (target t) (target t'))
    (hST : ∀ s t, Disjoint (source s) (target t))
    (hconnector : ∀ s t, R s t →
      ∃ u ∈ source s, ∃ v ∈ target t, G.Adj u v)
    (u : ℕ) (hdegree : ∀ s, u ≤ ((Finset.univ : Finset T).filter (R s)).card) :
    u * Nat.card S ≤ 3 * (Nat.card S + Nat.card T) := by
  classical
  have hsum : ∑ _s : S, u ≤
      ∑ s : S, ((Finset.univ : Finset T).filter (R s)).card := by
    exact Finset.sum_le_sum (fun s hs => hdegree s)
  have hminor := incidence_minor_edge_bound G hplanar source target R
    hSne hTne hSconn hTconn hSS hTT hST hconnector
  rw [incidence_edges_eq_sum] at hminor
  have hleft : (∑ _s : S, u) = u * Nat.card S := by
    simp [Nat.card_eq_fintype_card, mul_comm]
  rw [hleft] at hsum
  exact hsum.trans hminor

/-- The incidence inequality on an actual bag state. The connector edge
and connectedness now follow from the state invariants and old quotient
reachability. A sampled round must still provide the separation hypotheses. -/
theorem state_incidence_source_count_bound {n : ℕ} {I J : Type*}
    [Fintype I] [Fintype J]
    {G : SimpleGraph (Fin n)} (S : ryo.Planar.BagState.State G)
    {RG : G.RotationScheme} (hplanar : RG.IsPlanarMap)
    (r : ℕ) (center : I → Fin n) (target : J → Fin n)
    (hca : ∀ i, center i ∈ S.active)
    (hta : ∀ j, target j ∈ S.active)
    (hSS : ∀ i i', i ≠ i' →
      Disjoint
        (ryo.StableCorridors.corridor S.auxiliary S.support r (center i))
        (ryo.StableCorridors.corridor S.auxiliary S.support r (center i')))
    (hTT : ∀ j j', j ≠ j' →
      Disjoint (S.support (target j)) (S.support (target j')))
    (hST : ∀ i j,
      Disjoint
        (ryo.StableCorridors.corridor S.auxiliary S.support r (center i))
        (S.support (target j)))
    (u : ℕ)
    (hdegree : ∀ i,
      u ≤ ((Finset.univ : Finset J).filter (fun j =>
        target j ∈ ryo.StableTargets.targets S.auxiliary
          (fun z t => (ryo.Planar.BagState.quotient S.H S.active S.bag).Adj z t)
          r (center i))).card) :
    u * Nat.card I ≤ 3 * (Nat.card I + Nat.card J) := by
  classical
  let C (i : I) := ryo.StableCorridors.corridor S.auxiliary S.support r (center i)
  let T (j : J) := S.support (target j)
  let R (i : I) (j : J) : Prop :=
    target j ∈ ryo.StableTargets.targets S.auxiliary
      (fun z t => (ryo.Planar.BagState.quotient S.H S.active S.bag).Adj z t)
      r (center i)
  have hCne : ∀ i, (C i : Set (Fin n)).Nonempty := by
    intro i
    obtain ⟨v, hv⟩ := S.nonempty (center i) (hca i)
    refine ⟨v, ?_⟩
    apply (ryo.StableCorridors.mem_corridor_iff S.auxiliary S.support r (center i) v).mpr
    exact ⟨center i, ryo.StableTargets.within_mono
      (ryo.StableTargets.within_refl S.auxiliary (center i)) (Nat.zero_le _),
      S.contained (center i) (hca i) hv⟩
  have hTne : ∀ j, (T j : Set (Fin n)).Nonempty := by
    intro j
    obtain ⟨v, hv⟩ := S.nonempty (target j) (hta j)
    exact ⟨v, S.contained (target j) (hta j) hv⟩
  have hCconn : ∀ i, (G.induce (C i : Set (Fin n))).Connected := by
    intro i
    exact S.auxiliary_corridor_connected r (center i) (hca i)
  have hTconn : ∀ j, (G.induce (T j : Set (Fin n))).Connected := by
    intro j
    exact S.connected (target j) (hta j)
  exact incidence_source_count_bound G hplanar
    (fun i => (C i : Set (Fin n))) (fun j => (T j : Set (Fin n))) R
    hCne hTne hCconn hTconn
    (fun i i' h => Finset.disjoint_coe.mpr (hSS i i' h))
    (fun j j' h => Finset.disjoint_coe.mpr (hTT j j' h))
    (fun i j => Finset.disjoint_coe.mpr (hST i j))
    (fun i j h => S.corridor_quotient_bridge r (center i) (target j) h)
    u hdegree

/-- Independently retained active targets have disjoint original supports. -/
theorem retained_target_supports_disjoint {n : ℕ}
    {G : SimpleGraph (Fin n)} (S : ryo.Planar.BagState.State G)
    (sample : Finset (Fin n)) {x y : Fin n}
    (hne : x ≠ y)
    (hxa : x ∈ S.active) (hya : y ∈ S.active)
    (hx : ryo.SamplingCount.sampledRetained S.supportConflict sample x)
    (hy : ryo.SamplingCount.sampledRetained S.supportConflict sample y) :
    Disjoint (S.support x) (S.support y) := by
  by_contra hd
  have hxy : S.supportConflict.Adj x y := ⟨hne, hxa, hya, hd⟩
  exact (Finset.disjoint_left.mp hx.2) hy.1
    ((S.supportConflict.mem_neighborFinset x y).mpr hxy)

/-- In a fixed half-sample, retained targets supply the target-target
separation required by the planar branch-set incidence count. -/
theorem state_incidence_source_count_of_sample {n : ℕ} {I J : Type*}
    [Fintype I] [Fintype J]
    {G : SimpleGraph (Fin n)} (S : ryo.Planar.BagState.State G)
    {RG : G.RotationScheme} (hplanar : RG.IsPlanarMap)
    (r : ℕ) (center : I → Fin n) (target : J → Fin n)
    (hca : ∀ i, center i ∈ S.active)
    (hta : ∀ j, target j ∈ S.active)
    (sample : Finset (Fin n))
    (htsample : ∀ j,
      ryo.SamplingCount.sampledRetained S.supportConflict sample (target j))
    (htinjective : Function.Injective target)
    (hSS : ∀ i i', i ≠ i' →
      Disjoint
        (ryo.StableCorridors.corridor S.auxiliary S.support r (center i))
        (ryo.StableCorridors.corridor S.auxiliary S.support r (center i')))
    (hST : ∀ i j,
      Disjoint
        (ryo.StableCorridors.corridor S.auxiliary S.support r (center i))
        (S.support (target j)))
    (u : ℕ)
    (hdegree : ∀ i,
      u ≤ ((Finset.univ : Finset J).filter (fun j =>
        target j ∈ ryo.StableTargets.targets S.auxiliary
          (fun z t => (ryo.Planar.BagState.quotient S.H S.active S.bag).Adj z t)
          r (center i))).card) :
    u * Nat.card I ≤ 3 * (Nat.card I + Nat.card J) := by
  apply state_incidence_source_count_bound S hplanar r center target
    hca hta hSS
  · intro j j' hne
    exact retained_target_supports_disjoint S sample
      (fun h => hne (htinjective h)) (hta j) (hta j') (htsample j) (htsample j')
  · exact hST
  · exact hdegree

end ryo.Planar.ExceptionalMinor
end Unit58
section Unit59
-- ryo.ExceptionalBall
open SimpleGraph Finset
open scoped Classical
namespace ryo.Planar.ExceptionalBall

/-- A finite envelope for all endpoints of walks of length at most `r`. -/
noncomputable def walkEnvelope {W : Type*} [Fintype W] [DecidableEq W]
    (A : SimpleGraph W) : ℕ → W → Finset W
  | 0, x => {x}
  | r + 1, x => insert x ((A.neighborFinset x).biUnion (walkEnvelope A r))

theorem within_mem_envelope {W : Type*} [Fintype W] [DecidableEq W]
    (A : SimpleGraph W) (r : ℕ) {x y : W}
    (h : ryo.StableTargets.within A r x y) :
    y ∈ walkEnvelope A r x := by
  obtain ⟨p, hp⟩ := h
  induction r generalizing x with
  | zero =>
      have hxy := SimpleGraph.Walk.eq_of_length_eq_zero (Nat.eq_zero_of_le_zero hp)
      subst y
      simp [walkEnvelope]
  | succ r ih =>
      cases p with
      | nil => simp [walkEnvelope]
      | @cons x z y hxz q =>
          have hq : q.length ≤ r := by
            simp only [SimpleGraph.Walk.length_cons] at hp
            omega
          simp only [walkEnvelope, Finset.mem_insert]
          right
          exact Finset.mem_biUnion.mpr
            ⟨z, (A.mem_neighborFinset x z).mpr hxz, ih q hq⟩

theorem envelope_card_le {W : Type*} [Fintype W] [DecidableEq W]
    (A : SimpleGraph W) (d r : ℕ)
    (hdeg : ∀ x, A.degree x ≤ d) (x : W) :
    (walkEnvelope A r x).card ≤ (d + 1) ^ r := by
  induction r generalizing x with
  | zero => simp [walkEnvelope]
  | succ r ih =>
      let N := (A.neighborFinset x).biUnion (walkEnvelope A r)
      have hN : N.card ≤ A.degree x * (d + 1) ^ r := by
        calc
          _ ≤ (A.neighborFinset x).card * (d + 1) ^ r :=
            Finset.card_biUnion_le_card_mul (A.neighborFinset x)
              (walkEnvelope A r) ((d + 1) ^ r)
              (fun z hz => ih z)
          _ = A.degree x * (d + 1) ^ r := by
            rw [A.card_neighborFinset_eq_degree]
      have hpow : 1 ≤ (d + 1) ^ r := by
        exact Nat.one_le_pow _ _ (by omega)
      have hd := hdeg x
      have hin := Finset.card_insert_le x N
      change (insert x N).card ≤ (d + 1) ^ (r + 1)
      rw [pow_succ]
      nlinarith

/-- A maximum degree bound gives a uniform size bound for every finite
auxiliary ball used in the exceptional-center argument. -/
theorem within_ball_card_le {W : Type*} [Fintype W] [DecidableEq W]
    (A : SimpleGraph W) (d r : ℕ)
    (hdeg : ∀ x, A.degree x ≤ d) (x : W) :
    ((Finset.univ : Finset W).filter (fun y =>
      ryo.StableTargets.within A r x y)).card ≤ (d + 1) ^ r := by
  have hsub : ((Finset.univ : Finset W).filter (fun y =>
      ryo.StableTargets.within A r x y)) ⊆ walkEnvelope A r x := by
    intro y hy
    exact within_mem_envelope A r (Finset.mem_filter.mp hy).2
  exact (Finset.card_le_card hsub).trans (envelope_card_le A d r hdeg x)

end ryo.Planar.ExceptionalBall
end Unit59
section Unit60
-- ryo.ExceptionalOverlap
open Finset
open scoped Classical
namespace ryo.Planar.ExceptionalOverlap

/-- A corridor is the union of its constituent old supports. -/
def patch {C Z V : Type*} [DecidableEq V]
    (ball : C → Finset Z) (support : Z → Finset V) (c : C) : Finset V :=
  (ball c).biUnion support

/-- If a ball contains at most `Λ` old supports, each old support occurs
in at most `Λ` balls, and each old support intersects at most `D+1`
old supports, then a corridor intersects at most `Λ²(D+1)` corridors. -/
theorem corridor_overlap_count {C Z V : Type*}
    [Fintype C] [Fintype Z] [DecidableEq V]
    (ball : C → Finset Z) (support : Z → Finset V)
    (Λ D : ℕ)
    (hball : ∀ c, (ball c).card ≤ Λ)
    (hocc : ∀ z,
      ((Finset.univ : Finset C).filter (fun c => z ∈ ball c)).card ≤ Λ)
    (hconf : ∀ z,
      ((Finset.univ : Finset Z).filter (fun w =>
        ¬Disjoint (support z) (support w))).card ≤ D + 1)
    (c : C) :
    ((Finset.univ : Finset C).filter (fun c' =>
      ¬Disjoint (patch ball support c) (patch ball support c'))).card ≤
      Λ * Λ * (D + 1) := by
  classical
  let N (z : Z) : Finset Z :=
    (Finset.univ : Finset Z).filter (fun w =>
      ¬Disjoint (support z) (support w))
  let O (w : Z) : Finset C :=
    (Finset.univ : Finset C).filter (fun c' => w ∈ ball c')
  let M : Finset C := (ball c).biUnion (fun z => (N z).biUnion O)
  have hsub : ((Finset.univ : Finset C).filter (fun c' =>
      ¬Disjoint (patch ball support c) (patch ball support c'))) ⊆ M := by
    intro c' hc'
    have hover := (Finset.mem_filter.mp hc').2
    obtain ⟨v, hv⟩ := Finset.not_disjoint_iff_nonempty_inter.mp hover
    obtain ⟨hvleft, hvright⟩ := Finset.mem_inter.mp hv
    obtain ⟨z, hz, hvz⟩ := Finset.mem_biUnion.mp hvleft
    obtain ⟨w, hw, hvw⟩ := Finset.mem_biUnion.mp hvright
    apply Finset.mem_biUnion.mpr
    refine ⟨z, hz, ?_⟩
    apply Finset.mem_biUnion.mpr
    refine ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
    · exact Finset.not_disjoint_iff_nonempty_inter.mpr
        ⟨v, Finset.mem_inter.mpr ⟨hvz, hvw⟩⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw⟩
  have hinner (z : Z) : ((N z).biUnion O).card ≤ (D + 1) * Λ := by
    calc
      _ ≤ (N z).card * Λ := Finset.card_biUnion_le_card_mul
        (N z) O Λ (fun w hw => hocc w)
      _ ≤ (D + 1) * Λ := Nat.mul_le_mul_right Λ (hconf z)
  have hM : M.card ≤ Λ * ((D + 1) * Λ) := by
    calc
      _ ≤ (ball c).card * ((D + 1) * Λ) :=
        Finset.card_biUnion_le_card_mul (ball c)
          (fun z => (N z).biUnion O) ((D + 1) * Λ)
          (fun z hz => hinner z)
      _ ≤ Λ * ((D + 1) * Λ) :=
        Nat.mul_le_mul_right _ (hball c)
  have h := (Finset.card_le_card hsub).trans hM
  nlinarith [h]

/-- The number of centered undirected balls containing a fixed vertex is
bounded by the maximum size of one ball. -/
theorem ball_occupancy_le {W : Type*} [Fintype W]
    (A : SimpleGraph W) (r Λ : ℕ)
    (hball : ∀ x : W,
      ((Finset.univ : Finset W).filter (fun z =>
        ryo.StableTargets.within A r x z)).card ≤ Λ)
    (z : W) :
    ((Finset.univ : Finset W).filter (fun x =>
      ryo.StableTargets.within A r x z)).card ≤ Λ := by
  classical
  have hsub : ((Finset.univ : Finset W).filter (fun x =>
        ryo.StableTargets.within A r x z)) ⊆
      ((Finset.univ : Finset W).filter (fun x =>
        ryo.StableTargets.within A r z x)) := by
    intro x hx
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      ryo.StableTargets.within_symm (Finset.mem_filter.mp hx).2⟩
  exact (Finset.card_le_card hsub).trans (hball z)

/-- The corridor overlap estimate for symmetric auxiliary balls needs only
one uniform ball-size bound and one support-intersection bound. -/
theorem auxiliary_corridor_overlap_count {W V : Type*}
    [Fintype W] [DecidableEq V]
    (A : SimpleGraph W) (support : W → Finset V)
    (r Λ D : ℕ)
    (hball : ∀ x : W,
      ((Finset.univ : Finset W).filter (fun z =>
        ryo.StableTargets.within A r x z)).card ≤ Λ)
    (hconf : ∀ z : W,
      ((Finset.univ : Finset W).filter (fun w =>
        ¬Disjoint (support z) (support w))).card ≤ D + 1)
    (x : W) :
    ((Finset.univ : Finset W).filter (fun y =>
      ¬Disjoint
        (patch (fun c => (Finset.univ : Finset W).filter (fun z =>
          ryo.StableTargets.within A r c z)) support x)
        (patch (fun c => (Finset.univ : Finset W).filter (fun z =>
          ryo.StableTargets.within A r c z)) support y))).card ≤
      Λ * Λ * (D + 1) := by
  classical
  let ball (c : W) : Finset W :=
    (Finset.univ : Finset W).filter (fun z => ryo.StableTargets.within A r c z)
  apply corridor_overlap_count ball support Λ D hball
  · intro z
    convert ball_occupancy_le A r Λ hball z using 1
    congr 1
    ext c
    simp [ball]
  · exact hconf

/-- In an actual bag state, the active-support normalization makes every
support overlap either the same label or a conflict edge. Together with
the auxiliary degree bound this gives the manuscript's finite overlap
constant without separate occupancy assumptions. -/
theorem state_active_corridor_overlap_count {n : ℕ}
    {G : SimpleGraph (Fin n)} (S : ryo.Planar.BagState.State G)
    (r d D : ℕ)
    (hdegree : ∀ z, S.auxiliary.degree z ≤ d)
    (hconflict : ∀ z, S.supportConflict.degree z ≤ D)
    (x : Fin n) :
    ((Finset.univ : Finset (Fin n)).filter (fun y =>
      ¬Disjoint
        (patch (fun c => (Finset.univ : Finset (Fin n)).filter (fun z =>
          ryo.StableTargets.within S.auxiliary r c z)) S.activeSupport x)
        (patch (fun c => (Finset.univ : Finset (Fin n)).filter (fun z =>
          ryo.StableTargets.within S.auxiliary r c z)) S.activeSupport y))).card ≤
      ((d + 1) ^ r) * ((d + 1) ^ r) * (D + 1) := by
  classical
  apply auxiliary_corridor_overlap_count S.auxiliary S.activeSupport
    r ((d + 1) ^ r) D
  · intro z
    exact ryo.Planar.ExceptionalBall.within_ball_card_le
      S.auxiliary d r hdegree z
  · intro z
    have hsub : ((Finset.univ : Finset (Fin n)).filter (fun w =>
        ¬Disjoint (S.activeSupport z) (S.activeSupport w))) ⊆
        insert z (S.supportConflict.neighborFinset z) := by
      intro w hw
      by_cases hzw : z = w
      · simp [hzw]
      · apply Finset.mem_insert_of_mem
        exact (S.supportConflict.mem_neighborFinset z w).mpr
          (S.supportConflict_of_activeSupport_overlap z w hzw
            (Finset.mem_filter.mp hw).2)
    calc
      _ ≤ (insert z (S.supportConflict.neighborFinset z)).card :=
        Finset.card_le_card hsub
      _ ≤ (S.supportConflict.neighborFinset z).card + 1 :=
        Finset.card_insert_le _ _
      _ ≤ D + 1 := by
        rw [S.supportConflict.card_neighborFinset_eq_degree]
        exact Nat.add_le_add_right (hconflict z) 1

/-- The finite patch expression used in overlap counting is exactly the
active-support corridor around the same center. -/
theorem state_patch_eq_corridor {n : ℕ}
    {G : SimpleGraph (Fin n)} (S : ryo.Planar.BagState.State G)
    (r : ℕ) (x : Fin n) :
    patch (fun c => (Finset.univ : Finset (Fin n)).filter (fun z =>
      ryo.StableTargets.within S.auxiliary r c z)) S.activeSupport x =
      ryo.StableCorridors.corridor S.auxiliary S.activeSupport r x := by
  classical
  ext v
  simp [patch, ryo.StableCorridors.corridor,
    ryo.StableTargets.supportBall]

end ryo.Planar.ExceptionalOverlap
end Unit60
section Unit61
-- ryo.ExceptionalColor
open Finset
open scoped Classical
namespace ryo.Planar.ExceptionalColor

/-- Finite greedy coloring from a strict uniform neighbor bound. -/
theorem exists_coloring {V : Type*} [Fintype V] [DecidableEq V]
    (R : V → V → Prop) (K : ℕ) (hK : 0 < K)
    (hirrefl : ∀ x, ¬R x x)
    (hsymm : ∀ x y, R x y → R y x)
    (hneighbor : ∀ x,
      ((Finset.univ : Finset V).filter (R x)).card < K) :
    ∃ color : V → Fin K, ∀ x y, R x y → color x ≠ color y := by
  classical
  have grow (U : Finset V) :
      ∃ color : V → Fin K,
        ∀ x ∈ U, ∀ y ∈ U, R x y → color x ≠ color y := by
    induction U using Finset.induction_on with
    | empty =>
        exact ⟨fun _ => ⟨0, hK⟩, by simp⟩
    | @insert x U hx ih =>
        obtain ⟨f, hf⟩ := ih
        let N := U.filter (R x)
        let Used : Finset (Fin K) := N.image f
        have hUsed : Used.card < K := by
          have hN : N ⊆ (Finset.univ : Finset V).filter (R x) := by
            intro y hy
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              (Finset.mem_filter.mp hy).2⟩
          exact (Finset.card_image_le).trans_lt
            ((Finset.card_le_card hN).trans_lt (hneighbor x))
        have hnot : ¬(Finset.univ : Finset (Fin K)) ⊆ Used := by
          intro hsub
          have hcard := Finset.card_le_card hsub
          simp at hcard
          omega
        obtain ⟨c, hcuniv, hcnot⟩ := Finset.not_subset.mp hnot
        let f' : V → Fin K := fun y => if y = x then c else f y
        refine ⟨f', ?_⟩
        intro y hy z hz hyz
        rcases Finset.mem_insert.mp hy with hyx | hyU
        · subst y
          have hzx : z ≠ x := by
            intro h
            subst z
            exact hirrefl x hyz
          have hzU : z ∈ U := (Finset.mem_insert.mp hz).resolve_left hzx
          have hzN : z ∈ N := Finset.mem_filter.mpr ⟨hzU, hyz⟩
          have hfc : f z ≠ c := by
            intro heq
            exact hcnot (Finset.mem_image.mpr ⟨z, hzN, heq⟩)
          simp [f', hzx, hfc.symm]
        · rcases Finset.mem_insert.mp hz with hzx | hzU
          · subst z
            have hyx : y ≠ x := by
              intro h
              subst y
              exact hx hyU
            have hyN : y ∈ N :=
              Finset.mem_filter.mpr ⟨hyU, hsymm y x hyz⟩
            have hfc : f y ≠ c := by
              intro heq
              exact hcnot (Finset.mem_image.mpr ⟨y, hyN, heq⟩)
            simp [f', hyx, hfc]
          · have hyx : y ≠ x := by
              intro h
              subst y
              exact hx hyU
            have hzx : z ≠ x := by
              intro h
              subst z
              exact hx hzU
            simpa [f', hyx, hzx] using hf y hyU z hzU hyz
  obtain ⟨f, hf⟩ := grow Finset.univ
  exact ⟨f, fun x y hxy => hf x (Finset.mem_univ _) y (Finset.mem_univ _) hxy⟩

/-- Color the active-support corridors of a real bag state using the
verified overlap bound. Same-color distinct corridors are disjoint. -/
theorem state_corridor_coloring {n : ℕ}
    {G : SimpleGraph (Fin n)} (S : ryo.Planar.BagState.State G)
    (r d D : ℕ)
    (hdegree : ∀ z, S.auxiliary.degree z ≤ d)
    (hconflict : ∀ z, S.supportConflict.degree z ≤ D) :
    ∃ color : Fin n → Fin (((d + 1) ^ r) * ((d + 1) ^ r) * (D + 1) + 1),
      ∀ x y : Fin n, x ≠ y → color x = color y →
        Disjoint
          (ryo.Planar.ExceptionalOverlap.patch
            (fun c => (Finset.univ : Finset (Fin n)).filter (fun z =>
              ryo.StableTargets.within S.auxiliary r c z)) S.activeSupport x)
          (ryo.Planar.ExceptionalOverlap.patch
            (fun c => (Finset.univ : Finset (Fin n)).filter (fun z =>
              ryo.StableTargets.within S.auxiliary r c z)) S.activeSupport y) := by
  classical
  let K := ((d + 1) ^ r) * ((d + 1) ^ r) * (D + 1)
  let B (x : Fin n) := ryo.Planar.ExceptionalOverlap.patch
    (fun c => (Finset.univ : Finset (Fin n)).filter (fun z =>
      ryo.StableTargets.within S.auxiliary r c z)) S.activeSupport x
  let R (x y : Fin n) : Prop := x ≠ y ∧ ¬Disjoint (B x) (B y)
  have hneighbor (x : Fin n) :
      ((Finset.univ : Finset (Fin n)).filter (R x)).card < K + 1 := by
    have hsub : ((Finset.univ : Finset (Fin n)).filter (R x)) ⊆
        ((Finset.univ : Finset (Fin n)).filter (fun y =>
          ¬Disjoint (B x) (B y))) := by
      intro y hy
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (Finset.mem_filter.mp hy).2.2⟩
    have hc := ryo.Planar.ExceptionalOverlap.state_active_corridor_overlap_count
      S r d D hdegree hconflict x
    have hc' : ((Finset.univ : Finset (Fin n)).filter (fun y =>
          ¬Disjoint (B x) (B y))).card ≤ K := by
      simpa only [B, K] using hc
    exact (Finset.card_le_card hsub).trans_lt (Nat.lt_succ_of_le hc')
  obtain ⟨f, hf⟩ := exists_coloring R (K + 1) (Nat.zero_lt_succ _)
    (fun x h => h.1 rfl)
    (fun x y h => ⟨h.1.symm, fun hd => h.2 hd.symm⟩)
    (by
      intro x
      convert hneighbor x using 1
      congr 1
      ext y
      simp)
  refine ⟨f, ?_⟩
  intro x y hxy hcolor
  by_contra hd
  exact hf x y ⟨hxy, hd⟩ hcolor

/-- On active centers the color classes consist of disjoint old-support
corridors, the branches used in the planar minor. -/
theorem state_actual_corridor_coloring {n : ℕ}
    {G : SimpleGraph (Fin n)} (S : ryo.Planar.BagState.State G)
    (r d D : ℕ)
    (hdegree : ∀ z, S.auxiliary.degree z ≤ d)
    (hconflict : ∀ z, S.supportConflict.degree z ≤ D) :
    ∃ color : Fin n → Fin (((d + 1) ^ r) * ((d + 1) ^ r) * (D + 1) + 1),
      ∀ x y : Fin n, x ∈ S.active → y ∈ S.active → x ≠ y →
        color x = color y →
        Disjoint
          (ryo.StableCorridors.corridor S.auxiliary S.support r x)
          (ryo.StableCorridors.corridor S.auxiliary S.support r y) := by
  obtain ⟨color, hc⟩ := state_corridor_coloring S r d D hdegree hconflict
  refine ⟨color, ?_⟩
  intro x y hx hy hxy hsame
  have h := hc x y hxy hsame
  rw [ryo.Planar.ExceptionalOverlap.state_patch_eq_corridor,
    ryo.Planar.ExceptionalOverlap.state_patch_eq_corridor] at h
  rw [S.corridor_activeSupport_eq r x hx,
    S.corridor_activeSupport_eq r y hy] at h
  exact h

end ryo.Planar.ExceptionalColor
end Unit61
section Unit62
-- ryo.ExceptionalSampleMinor
open SimpleGraph Finset
open scoped Classical
namespace ryo.Planar.ExceptionalSampleMinor

/-- One sampled color class gives the exact planar incidence inequality
when every retained center has four distinct reachable retained witnesses.
The source-target mass separation remains a round-specific input. -/
theorem colored_sample_minor_bound {n K : ℕ}
    {G : SimpleGraph (Fin n)} (S : ryo.Planar.BagState.State G)
    {RG : G.RotationScheme} (hplanar : RG.IsPlanarMap)
    (r : ℕ) (color : Fin n → Fin K) (c : Fin K)
    (hcolored : ∀ x y : Fin n, x ∈ S.active → y ∈ S.active → x ≠ y →
      color x = color y →
      Disjoint
        (ryo.StableCorridors.corridor S.auxiliary S.support r x)
        (ryo.StableCorridors.corridor S.auxiliary S.support r y))
    (centers targets : Finset (Fin n)) (sample : Finset (Fin n))
    (hca : ∀ x ∈ centers, x ∈ S.active)
    (hta : ∀ y ∈ targets, y ∈ S.active)
    (htsample : ∀ y ∈ targets,
      ryo.SamplingCount.sampledRetained S.supportConflict sample y)
    (hcolor : ∀ x ∈ centers, color x = c)
    (hST : ∀ x ∈ centers, ∀ y ∈ targets,
      Disjoint
        (ryo.StableCorridors.corridor S.auxiliary S.support r x)
        (S.support y))
    (witness : (↑centers : Type) → Finset (↑targets : Type))
    (hwcard : ∀ x, 4 ≤ (witness x).card)
    (hwreach : ∀ x, ∀ y ∈ witness x,
      (y : Fin n) ∈ ryo.StableTargets.targets S.auxiliary
        (fun z t => (ryo.Planar.BagState.quotient S.H S.active S.bag).Adj z t)
        r (x : Fin n)) :
    4 * centers.card ≤ 3 * (centers.card + targets.card) := by
  classical
  have h := ryo.Planar.ExceptionalMinor.state_incidence_source_count_of_sample
    S hplanar r (fun x : (↑centers : Type) => (x : Fin n))
    (fun y : (↑targets : Type) => (y : Fin n))
    (fun x => hca x.1 x.2) (fun y => hta y.1 y.2)
    sample (fun y => htsample y.1 y.2)
    Subtype.val_injective
    (fun x x' hne => hcolored x.1 x'.1
      (hca x.1 x.2) (hca x'.1 x'.2)
      (fun heq => hne (Subtype.ext heq))
      ((hcolor x.1 x.2).trans (hcolor x'.1 x'.2).symm))
    (fun x y => hST x.1 x.2 y.1 y.2)
    4 (by
      intro x
      have hsub : witness x ⊆
          ((Finset.univ : Finset (↑targets : Type)).filter (fun y =>
            (y : Fin n) ∈ ryo.StableTargets.targets S.auxiliary
              (fun z t =>
                (ryo.Planar.BagState.quotient S.H S.active S.bag).Adj z t)
              r (x : Fin n))) := by
        intro y hy
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwreach x y hy⟩
      exact (hwcard x).trans (Finset.card_le_card hsub))
  simpa [Nat.card_eq_fintype_card] using h

end ryo.Planar.ExceptionalSampleMinor
end Unit62
section Unit63
-- ryo.ExceptionalMassSeparation
open SimpleGraph
namespace ryo.Planar.ExceptionalMassSeparation

/-- A mass gap separates an auxiliary source corridor from a heavy target
whenever support intersections force a uniform mass comparison. -/
theorem corridor_disjoint_heavy_target {n : ℕ}
    {G : SimpleGraph (Fin n)} (S : ryo.Planar.BagState.State G)
    (r C L : ℕ) (x y : Fin n)
    (hx : x ∈ S.active) (hy : y ∈ S.active)
    (hcompare : ∀ z t, z ∈ S.active → t ∈ S.active →
      ¬Disjoint (S.support z) (S.support t) →
      S.mass t ≤ C * S.mass z)
    (hsmall : ∀ z, ryo.StableTargets.within S.auxiliary r x z →
      S.mass z ≤ L)
    (hheavy : C * L < S.mass y) :
    Disjoint
      (ryo.StableCorridors.corridor S.auxiliary S.support r x)
      (S.support y) := by
  classical
  apply Finset.disjoint_left.mpr
  intro v hvx hvy
  obtain ⟨z, hxz, hvz⟩ :=
    (ryo.StableCorridors.mem_corridor_iff S.auxiliary S.support r x v).mp hvx
  have hza := S.active_of_auxiliary_within r hx hxz
  have hoverlap : ¬Disjoint (S.support z) (S.support y) := by
    exact Finset.not_disjoint_iff_nonempty_inter.mpr
      ⟨v, Finset.mem_inter.mpr ⟨hvz, hvy⟩⟩
  have hc := hcompare z y hza hy hoverlap
  have hs := hsmall z hxz
  have hmul := Nat.mul_le_mul_left C hs
  omega

end ryo.Planar.ExceptionalMassSeparation
end Unit63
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

end ryo.TargetCapacity

namespace ryo.TargetCapacity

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

end ryo.TargetCapacity

namespace ryo.Planar.BagState

end ryo.Planar.BagState
end Unit65
section Unit66
-- ryo.ExceptionalDyadic
open Finset
open scoped Classical BigOperators
namespace ryo.Planar.ExceptionalDyadic

/-- The exact prefix sum of positive dyadic scales. -/
theorem dyadic_prefix (N : ℕ) :
    (∑ j ∈ Finset.range N, 2 ^ j) + 1 = 2 ^ N := by
  induction N with
  | zero => simp
  | succ N ih =>
      rw [Finset.sum_range_succ]
      rw [pow_succ]
      omega

/-- An arbitrary subset of dyadic scales satisfying `B·2^j ≤ M`
has total scale at most `2M/B`, without division or monotonicity assumptions. -/
theorem eligible_dyadic_sum (P : ℕ → Prop) [DecidablePred P] (B M N : ℕ)
    (hP : ∀ j, P j → B * 2 ^ j ≤ M) :
    B * (∑ j ∈ (Finset.range N).filter P, 2 ^ j) ≤ 2 * M := by
  classical
  induction N with
  | zero => simp
  | succ N ih =>
      by_cases hN : P N
      · have hsub : (Finset.range (N + 1)).filter P ⊆
            Finset.range (N + 1) := Finset.filter_subset _ _
        have hsum : (∑ j ∈ (Finset.range (N + 1)).filter P, 2 ^ j) ≤
            ∑ j ∈ Finset.range (N + 1), 2 ^ j := by
          exact Finset.sum_le_sum_of_subset_of_nonneg hsub
            (fun j hj hj' => Nat.zero_le _)
        have htop := hP N hN
        have hgeom := dyadic_prefix (N + 1)
        rw [pow_succ] at hgeom
        nlinarith [Nat.mul_le_mul_left B hsum]
      · simpa [Finset.sum_filter, Finset.sum_range_succ, hN] using ih

/-- The dyadic exceptional-center charge: a bound on the number of bad
centers in each mass layer transfers to the total center mass. -/
theorem weighted_exceptional_charge {X Y : Type*}
    [Fintype X] [Fintype Y]
    (E : ℕ → Finset X) (T : Finset Y)
    (massX : X → ℕ) (massY : Y → ℕ)
    (A B K N : ℕ)
    (hsmall : ∀ j < N, ∀ x ∈ E j, massX x ≤ 2 * 2 ^ j)
    (hcount : ∀ j < N,
      (E j).card ≤ K * (T.filter (fun y => B * 2 ^ j ≤ A * massY y)).card) :
    B * (∑ j ∈ Finset.range N, ∑ x ∈ E j, massX x) ≤
      4 * K * A * (∑ y ∈ T, massY y) := by
  classical
  let Q (j : ℕ) := (T.filter (fun y => B * 2 ^ j ≤ A * massY y)).card
  have hlayer (j : ℕ) (hj : j < N) :
      (∑ x ∈ E j, massX x) ≤ 2 * K * (2 ^ j * Q j) := by
    have hmass : (∑ x ∈ E j, massX x) ≤ 2 * 2 ^ j * (E j).card := by
      calc
        _ ≤ ∑ _x ∈ E j, 2 * 2 ^ j := by
          apply Finset.sum_le_sum
          intro x hx
          exact hsmall j hj x hx
        _ = _ := by simp [Finset.sum_const, mul_comm]
    have hc := Nat.mul_le_mul_left (2 * 2 ^ j) (hcount j hj)
    dsimp [Q] at hc ⊢
    nlinarith
  have hsum :
      (∑ j ∈ Finset.range N, ∑ x ∈ E j, massX x) ≤
      2 * K * (∑ j ∈ Finset.range N, 2 ^ j * Q j) := by
    calc
      _ ≤ ∑ j ∈ Finset.range N, 2 * K * (2 ^ j * Q j) := by
        apply Finset.sum_le_sum
        intro j hj
        exact hlayer j (Finset.mem_range.mp hj)
      _ = _ := by rw [Finset.mul_sum]
  have hswap : (∑ j ∈ Finset.range N, 2 ^ j * Q j) =
      ∑ y ∈ T, ∑ j ∈ (Finset.range N).filter
        (fun j => B * 2 ^ j ≤ A * massY y), 2 ^ j := by
    simp only [Q, Finset.card_filter]
    simp_rw [mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro y hy
    simp [Finset.sum_filter, mul_ite]
  have hdyadic : B * (∑ j ∈ Finset.range N, 2 ^ j * Q j) ≤
      2 * A * (∑ y ∈ T, massY y) := by
    rw [hswap, Finset.mul_sum]
    calc
      _ ≤ ∑ y ∈ T, 2 * (A * massY y) := by
        apply Finset.sum_le_sum
        intro y hy
        exact eligible_dyadic_sum
          (fun j => B * 2 ^ j ≤ A * massY y) B (A * massY y) N
          (fun j hj => hj)
      _ = _ := by simp only [Finset.mul_sum]; congr 1; ac_rfl
  have h1 := Nat.mul_le_mul_left B hsum
  have h2 := Nat.mul_le_mul_left (2 * K) hdyadic
  nlinarith

end ryo.Planar.ExceptionalDyadic
end Unit66
section Unit67
-- ryo.ExceptionalLayer
open SimpleGraph Finset
open scoped Classical
namespace ryo.Planar.ExceptionalLayer

/-- In one dyadic layer and one corridor color, a four-witness family
of exceptional sources is charged to the heavy targets. The geometric
and sampling conditions are expressed in a single actual bag state. -/
theorem one_color_source_count {n K : ℕ}
    {G : SimpleGraph (Fin n)} (S : ryo.Planar.BagState.State G)
    {RG : G.RotationScheme} (hplanar : RG.IsPlanarMap)
    (r D C L : ℕ)
    (hconf : ∀ z, S.supportConflict.degree z ≤ D)
    (color : Fin n → Fin K) (c : Fin K)
    (hcolored : ∀ x y : Fin n, x ∈ S.active → y ∈ S.active → x ≠ y →
      color x = color y →
        Disjoint (ryo.StableCorridors.corridor S.auxiliary S.support r x)
          (ryo.StableCorridors.corridor S.auxiliary S.support r y))
    (E T : Finset (Fin n))
    (hEa : ∀ x ∈ E, x ∈ S.active)
    (hTa : ∀ y ∈ T, y ∈ S.active)
    (hEc : ∀ x ∈ E, color x = c)
    (hcompare : ∀ z t, z ∈ S.active → t ∈ S.active →
      ¬Disjoint (S.support z) (S.support t) → S.mass t ≤ C * S.mass z)
    (hsmall : ∀ x ∈ E, ∀ z,
      ryo.StableTargets.within S.auxiliary r x z → S.mass z ≤ L)
    (hheavy : ∀ y ∈ T, C * L < S.mass y)
    (I : Fin n → Finset (Fin n))
    (hIind : ∀ x ∈ E, S.supportConflict.IsIndepSet (I x : Set (Fin n)))
    (hIcard : ∀ x ∈ E, (I x).card = 4)
    (hIsub : ∀ x ∈ E, I x ⊆ T)
    (hIreach : ∀ x ∈ E, ∀ y ∈ I x,
      y ∈ ryo.StableTargets.targets S.auxiliary
        (fun z t => (ryo.Planar.BagState.quotient S.H S.active S.bag).Adj z t)
        r x) :
    E.card ≤ 2 ^ (4 * (D + 1)) * 3 * T.card := by
  classical
  let witnesses : (↑E : Type) → Finset (Fin n) := fun x => I x.1
  have hcount := ryo.Planar.ExceptionalCounting.independent_centers_le_targets
    S.supportConflict D 4 hconf witnesses
    (fun x => hIind x.1 x.2) (fun x => by rw [hIcard x.1 x.2])
    (fun y : ↑T => fun sample =>
      ryo.SamplingCount.sampledRetained S.supportConflict sample y.1)
    ?_
  · simpa [Nat.card_eq_fintype_card] using hcount
  intro sample
  let centers : Finset (Fin n) := E.filter (fun x =>
    ∀ y ∈ I x, ryo.SamplingCount.sampledRetained S.supportConflict sample y)
  let targets : Finset (Fin n) := T.filter (fun y =>
    ryo.SamplingCount.sampledRetained S.supportConflict sample y)
  have hcenterCard : centers.card =
      ((Finset.univ : Finset (↑E : Type)).filter (fun x =>
        ∀ y ∈ witnesses x,
          ryo.SamplingCount.sampledRetained S.supportConflict sample y)).card := by
    calc
      centers.card = (centers.subtype (fun x => x ∈ E)).card := by
        have hs : centers ⊆ E := by
          intro x hx
          exact (Finset.mem_filter.mp hx).1
        exact ((Finset.card_subtype (fun x => x ∈ E) centers).trans
          (congrArg Finset.card (Finset.filter_eq_self.mpr hs))).symm
      _ = _ := by
        congr 1
        ext x
        simp [centers, witnesses]
  have htargetCard : targets.card =
      ((Finset.univ : Finset (↑T : Type)).filter (fun y =>
        ryo.SamplingCount.sampledRetained S.supportConflict sample y.1)).card := by
    calc
      targets.card = (targets.subtype (fun y => y ∈ T)).card := by
        have hs : targets ⊆ T := by
          intro y hy
          exact (Finset.mem_filter.mp hy).1
        exact ((Finset.card_subtype (fun y => y ∈ T) targets).trans
          (congrArg Finset.card (Finset.filter_eq_self.mpr hs))).symm
      _ = _ := by
        congr 1
        ext y
        simp [targets]
  have hminor : 4 * centers.card ≤ 3 * (centers.card + targets.card) := by
    apply ryo.Planar.ExceptionalSampleMinor.colored_sample_minor_bound
      (witness := fun x => (I x.1).subtype (fun y => y ∈ targets))
      S hplanar r color c hcolored centers targets sample
    · intro x hx
      exact hEa x (Finset.mem_filter.mp hx).1
    · intro y hy
      exact hTa y (Finset.mem_filter.mp hy).1
    · intro y hy
      exact (Finset.mem_filter.mp hy).2
    · intro x hx
      exact hEc x (Finset.mem_filter.mp hx).1
    · intro x hx y hy
      exact ryo.Planar.ExceptionalMassSeparation.corridor_disjoint_heavy_target
        S r C L x y (hEa x (Finset.mem_filter.mp hx).1)
        (hTa y (Finset.mem_filter.mp hy).1) hcompare
        (hsmall x (Finset.mem_filter.mp hx).1) (hheavy y (Finset.mem_filter.mp hy).1)
    · intro x
      have hsub : I x.1 ⊆ targets := by
        intro y hy
        have hxE := (Finset.mem_filter.mp x.2).1
        exact Finset.mem_filter.mpr ⟨hIsub x.1 hxE hy,
          (Finset.mem_filter.mp x.2).2 y hy⟩
      rw [Finset.card_subtype, Finset.filter_eq_self.mpr hsub,
        hIcard x.1 (Finset.mem_filter.mp x.2).1]
    · intro x y hy
      exact hIreach x.1 (Finset.mem_filter.mp x.2).1 y.1
        (Finset.mem_subtype.mp hy)
  convert hminor using 1
  · simpa only [witnesses] using
      congrArg (fun z : ℕ => 4 * z) hcenterCard.symm
  · simpa only [witnesses] using
      congrArg (fun z : ℕ => 3 * z)
        (congrArg₂ (· + ·) hcenterCard.symm htargetCard.symm)

/-- The exact layer count, with the corridor colors supplied by the
degree and overlap estimates of the actual bag state. -/
theorem layer_source_count {n : ℕ}
    {G : SimpleGraph (Fin n)} (S : ryo.Planar.BagState.State G)
    {RG : G.RotationScheme} (hplanar : RG.IsPlanarMap)
    (r d D C L : ℕ)
    (hdegree : ∀ z, S.auxiliary.degree z ≤ d)
    (hconf : ∀ z, S.supportConflict.degree z ≤ D)
    (E T : Finset (Fin n))
    (hEa : ∀ x ∈ E, x ∈ S.active)
    (hTa : ∀ y ∈ T, y ∈ S.active)
    (hcompare : ∀ z t, z ∈ S.active → t ∈ S.active →
      ¬Disjoint (S.support z) (S.support t) → S.mass t ≤ C * S.mass z)
    (hsmall : ∀ x ∈ E, ∀ z,
      ryo.StableTargets.within S.auxiliary r x z → S.mass z ≤ L)
    (hheavy : ∀ y ∈ T, C * L < S.mass y)
    (I : Fin n → Finset (Fin n))
    (hIind : ∀ x ∈ E, S.supportConflict.IsIndepSet (I x : Set (Fin n)))
    (hIcard : ∀ x ∈ E, (I x).card = 4)
    (hIsub : ∀ x ∈ E, I x ⊆ T)
    (hIreach : ∀ x ∈ E, ∀ y ∈ I x,
      y ∈ ryo.StableTargets.targets S.auxiliary
        (fun z t => (ryo.Planar.BagState.quotient S.H S.active S.bag).Adj z t)
        r x) :
    E.card ≤
      (((d + 1) ^ r) * ((d + 1) ^ r) * (D + 1) + 1) *
        (2 ^ (4 * (D + 1)) * 3 * T.card) := by
  classical
  let K := ((d + 1) ^ r) * ((d + 1) ^ r) * (D + 1) + 1
  obtain ⟨color, hcolor⟩ :=
    ryo.Planar.ExceptionalColor.state_actual_corridor_coloring
      S r d D hdegree hconf
  have hfiber (c : Fin K) :
      (E.filter (fun x => color x = c)).card ≤
        2 ^ (4 * (D + 1)) * 3 * T.card := by
    apply one_color_source_count (I := I) S hplanar r D C L hconf color c hcolor
      (E.filter (fun x => color x = c)) T
    · intro x hx
      exact hEa x (Finset.mem_filter.mp hx).1
    · exact hTa
    · intro x hx
      exact (Finset.mem_filter.mp hx).2
    · exact hcompare
    · intro x hx z hz
      exact hsmall x (Finset.mem_filter.mp hx).1 z hz
    · exact hheavy
    · intro x hx
      exact hIind x (Finset.mem_filter.mp hx).1
    · intro x hx
      exact hIcard x (Finset.mem_filter.mp hx).1
    · intro x hx
      exact hIsub x (Finset.mem_filter.mp hx).1
    · intro x hx y hy
      exact hIreach x (Finset.mem_filter.mp hx).1 y hy
  have hfibers : E.card =
      ∑ c : Fin K, (E.filter (fun x => color x = c)).card := by
    exact Finset.card_eq_sum_card_fiberwise
      (fun x hx => Finset.mem_univ (color x))
  rw [hfibers]
  calc
    _ ≤ ∑ _c : Fin K, 2 ^ (4 * (D + 1)) * 3 * T.card := by
      exact Finset.sum_le_sum (fun c hc => hfiber c)
    _ = _ := by simp [K, Finset.sum_const, mul_assoc]

/-- A two-sided mass comparison on auxiliary edges controls all bags in
the source corridor from the mass of its center. -/
theorem source_ball_mass_le {n : ℕ}
    {G : SimpleGraph (Fin n)} (S : ryo.Planar.BagState.State G)
    (A r s : ℕ) (hA : 1 ≤ A)
    (hlocal : ∀ z t, S.auxiliary.Adj z t → S.mass z ≤ A * S.mass t)
    (x z : Fin n) (hx : S.mass x ≤ 2 * s)
    (hz : ryo.StableTargets.within S.auxiliary r x z) :
    S.mass z ≤ 2 * s * A ^ r := by
  have hroute := ryo.StableTargets.within_symm hz
  have h := ryo.TargetCapacity.mass_growth_of_within
    S.auxiliary S.mass A r hA hlocal z x hroute
  have hmul := Nat.mul_le_mul_left (A ^ r) hx
  nlinarith

/-- The manuscript's dyadic threshold makes every eligible target
strictly heavier than every bag of the source corridor. -/
theorem eligible_target_heavy (A B C r s m : ℕ)
    (hA : 1 ≤ A) (hs : 0 < s)
    (hgap : 2 * C * (A ^ r * A ^ r) < B)
    (heligible : B * s ≤ A ^ r * m) :
    C * (2 * s * A ^ r) < m := by
  have hpow : 0 < A ^ r := pow_pos (by omega) r
  have hmul : (2 * C * (A ^ r * A ^ r)) * s < B * s :=
    Nat.mul_lt_mul_of_pos_right hgap hs
  nlinarith

/-- The layer count with the exact mass-window assumptions used in the
exceptional-center argument. All non-arithmetic round invariants remain
explicit premises. -/
theorem layer_source_count_of_mass_window {n : ℕ}
    {G : SimpleGraph (Fin n)} (S : ryo.Planar.BagState.State G)
    {RG : G.RotationScheme} (hplanar : RG.IsPlanarMap)
    (r d D C A B s : ℕ)
    (hA : 1 ≤ A) (hs : 0 < s)
    (hgap : 2 * C * (A ^ r * A ^ r) < B)
    (hdegree : ∀ z, S.auxiliary.degree z ≤ d)
    (hconf : ∀ z, S.supportConflict.degree z ≤ D)
    (hlocal : ∀ z t, S.auxiliary.Adj z t → S.mass z ≤ A * S.mass t)
    (E T : Finset (Fin n))
    (hEa : ∀ x ∈ E, x ∈ S.active)
    (hTa : ∀ y ∈ T, y ∈ S.active)
    (hcompare : ∀ z t, z ∈ S.active → t ∈ S.active →
      ¬Disjoint (S.support z) (S.support t) → S.mass t ≤ C * S.mass z)
    (hsource : ∀ x ∈ E, S.mass x ≤ 2 * s)
    (htarget : ∀ y ∈ T, B * s ≤ A ^ r * S.mass y)
    (I : Fin n → Finset (Fin n))
    (hIind : ∀ x ∈ E, S.supportConflict.IsIndepSet (I x : Set (Fin n)))
    (hIcard : ∀ x ∈ E, (I x).card = 4)
    (hIsub : ∀ x ∈ E, I x ⊆ T)
    (hIreach : ∀ x ∈ E, ∀ y ∈ I x,
      y ∈ ryo.StableTargets.targets S.auxiliary
        (fun z t => (ryo.Planar.BagState.quotient S.H S.active S.bag).Adj z t)
        r x) :
    E.card ≤
      (((d + 1) ^ r) * ((d + 1) ^ r) * (D + 1) + 1) *
        (2 ^ (4 * (D + 1)) * 3 * T.card) := by
  apply layer_source_count (I := I) S hplanar r d D C
    (2 * s * A ^ r) hdegree hconf E T hEa hTa hcompare
  · intro x hx z hz
    exact source_ball_mass_le S A r s hA hlocal x z (hsource x hx) hz
  · intro y hy
    exact eligible_target_heavy A B C r s (S.mass y) hA hs hgap
      (htarget y hy)
  · exact hIind
  · exact hIcard
  · exact hIsub
  · exact hIreach

/-- Finite exceptional-mass charge in one geometric snapshot. The four
target witnesses and all comparison/degree invariants must still be
constructed by the actual random round. -/
theorem exceptional_mass_charge_of_round_data {n : ℕ}
    {G : SimpleGraph (Fin n)} (S : ryo.Planar.BagState.State G)
    {RG : G.RotationScheme} (hplanar : RG.IsPlanarMap)
    (r d D C A B N : ℕ)
    (hA : 1 ≤ A)
    (hgap : 2 * C * (A ^ r * A ^ r) < B)
    (hdegree : ∀ z, S.auxiliary.degree z ≤ d)
    (hconf : ∀ z, S.supportConflict.degree z ≤ D)
    (hlocal : ∀ z t, S.auxiliary.Adj z t → S.mass z ≤ A * S.mass t)
    (T : Finset (Fin n)) (E : ℕ → Finset (Fin n))
    (hTa : ∀ y ∈ T, y ∈ S.active)
    (hEa : ∀ j < N, ∀ x ∈ E j, x ∈ S.active)
    (hcompare : ∀ z t, z ∈ S.active → t ∈ S.active →
      ¬Disjoint (S.support z) (S.support t) → S.mass t ≤ C * S.mass z)
    (hsource : ∀ j < N, ∀ x ∈ E j, S.mass x ≤ 2 * 2 ^ j)
    (I : ℕ → Fin n → Finset (Fin n))
    (hIind : ∀ j < N, ∀ x ∈ E j,
      S.supportConflict.IsIndepSet (I j x : Set (Fin n)))
    (hIcard : ∀ j < N, ∀ x ∈ E j, (I j x).card = 4)
    (hItarget : ∀ j < N, ∀ x ∈ E j, ∀ y ∈ I j x,
      y ∈ T ∧ B * 2 ^ j ≤ A ^ r * S.mass y)
    (hIreach : ∀ j < N, ∀ x ∈ E j, ∀ y ∈ I j x,
      y ∈ ryo.StableTargets.targets S.auxiliary
        (fun z t => (ryo.Planar.BagState.quotient S.H S.active S.bag).Adj z t)
        r x) :
    B * (∑ j ∈ Finset.range N, ∑ x ∈ E j, S.mass x) ≤
      4 * ((((d + 1) ^ r) * ((d + 1) ^ r) * (D + 1) + 1) *
        (2 ^ (4 * (D + 1)) * 3)) * A ^ r *
        (∑ y ∈ T, S.mass y) := by
  classical
  let K := (((d + 1) ^ r) * ((d + 1) ^ r) * (D + 1) + 1) *
    (2 ^ (4 * (D + 1)) * 3)
  apply ryo.Planar.ExceptionalDyadic.weighted_exceptional_charge
    E T S.mass S.mass (A ^ r) B K N hsource
  intro j hj
  have hcount := layer_source_count_of_mass_window
    (I := I j) S hplanar r d D C A B (2 ^ j)
    hA (pow_pos (by omega : 0 < (2 : ℕ)) j) hgap hdegree hconf hlocal
    (E j) (T.filter (fun y => B * 2 ^ j ≤ A ^ r * S.mass y))
    (hEa j hj) (by
      intro y hy
      exact hTa y (Finset.mem_filter.mp hy).1)
    hcompare (hsource j hj)
    (by
      intro y hy
      exact (Finset.mem_filter.mp hy).2)
    (hIind j hj) (hIcard j hj)
    (by
      intro x hx y hy
      exact Finset.mem_filter.mpr (hItarget j hj x hx y hy))
    (hIreach j hj)
  simpa only [K, mul_assoc] using hcount
end ryo.Planar.ExceptionalLayer
end Unit67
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

/-- The vertices lost from the active original-vertex set by a discard are
exactly the union of its previously active discarded bags. -/
theorem State.discard_covered_sdiff (S : State G) (R : Finset (Fin n)) :
    (S.active.biUnion S.bag) \ ((S.discard R).active.biUnion (S.discard R).bag) =
      (S.active ∩ R).biUnion S.bag := by
  classical
  ext u
  constructor
  · intro hu
    obtain ⟨hcovered, hnot⟩ := Finset.mem_sdiff.mp hu
    rcases S.covered_or_discarded R hcovered with hsurvive | hremoved
    · exact False.elim (hnot hsurvive)
    · exact hremoved
  · intro hu
    obtain ⟨x, hx, hux⟩ := Finset.mem_biUnion.mp hu
    have hactive : x ∈ S.active := (Finset.mem_inter.mp hx).1
    have hR : x ∈ R := (Finset.mem_inter.mp hx).2
    exact Finset.mem_sdiff.mpr
      ⟨Finset.mem_biUnion.mpr ⟨x, hactive, hux⟩,
       S.discarded_bag_not_covered R hactive hR hux⟩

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

/-- The `q` residue classes near a bin boundary under a uniformly shifted
partition of the integer mass levels. The level function is deliberately
arbitrary, so the estimate applies to every state without changing masses. -/
noncomputable def badShifts (T q level : ℕ) : Finset (Fin T) :=
  Finset.univ.filter (fun s => (level + s.val) % T < q)

theorem badShifts_card_le (T q level : ℕ) :
    (badShifts T q level).card ≤ q := by
  classical
  have hmap : Set.MapsTo (fun s : Fin T => (level + s.val) % T)
      (badShifts T q level) (Finset.range q) := by
    intro s hs
    exact Finset.mem_range.mpr (Finset.mem_filter.mp hs).2
  have hinj : Set.InjOn (fun s : Fin T => (level + s.val) % T)
      (badShifts T q level) := by
    intro s hs t ht heq
    apply Fin.ext
    have h : s.val ≡ t.val [MOD T] :=
      Nat.ModEq.add_left_cancel' level heq
    change s.val % T = t.val % T at h
    simpa [Nat.mod_eq_of_lt s.isLt, Nat.mod_eq_of_lt t.isLt] using h
  simpa using Finset.card_le_card_of_injOn _ hmap hinj

variable {n : ℕ} {G : SimpleGraph (Fin n)}
open ryo.Planar.BagState

theorem total_boundary_mass_le (S : State G)
    (level : Fin n → ℕ) (T q : ℕ) :
    (∑ s : Fin T, ∑ x ∈ boundaryBags S level T q s, S.mass x) ≤
      q * ∑ x ∈ S.active, S.mass x := by
  classical
  have hcount : ∀ x : Fin n,
      (∑ s : Fin T, if (level x + s.val) % T < q then S.mass x else 0) ≤
        q * S.mass x := by
    intro x
    have hcard := badShifts_card_le T q (level x)
    have hnonneg : 0 ≤ S.mass x := Nat.zero_le _
    calc
      _ = (badShifts T q (level x)).card * S.mass x := by
        simp [badShifts, Finset.sum_ite, Finset.sum_const_zero,
          Finset.sum_const]
      _ ≤ q * S.mass x := Nat.mul_le_mul_right _ hcard
  calc
    _ = ∑ x ∈ S.active,
        ∑ s : Fin T, if (level x + s.val) % T < q then S.mass x else 0 := by
      simp only [boundaryBags, Finset.sum_filter]
      rw [Finset.sum_comm]
    _ ≤ ∑ x ∈ S.active, q * S.mass x := by
      apply Finset.sum_le_sum
      intro x hx
      exact hcount x
    _ = q * ∑ x ∈ S.active, S.mass x := by
      rw [Finset.mul_sum]

/-- The total edge-and-vertex discard charge over every shift is controlled
by the mass of the boundary strip. This is a real state update, not an
abstract random variable. -/
theorem total_boundary_discard_cost_le (S : State G)
    (level : Fin n → ℕ) (T q : ℕ) :
    (∑ s : Fin T,
      ((S.H.edgeFinset \ (S.discard (boundaryBags S level T q s)).H.edgeFinset).card +
        ((S.active ∩ boundaryBags S level T q s).biUnion S.bag).card)) ≤
      q * ∑ x ∈ S.active, S.mass x := by
  classical
  calc
    _ ≤ ∑ s : Fin T, ∑ x ∈ S.active ∩ boundaryBags S level T q s,
          S.mass x := by
      apply Finset.sum_le_sum
      intro s hs
      exact S.discard_cost_le_mass (boundaryBags S level T q s)
    _ = ∑ s : Fin T, ∑ x ∈ boundaryBags S level T q s, S.mass x := by
      apply Finset.sum_congr rfl
      intro s hs
      have hsub : boundaryBags S level T q s ⊆ S.active := by
        intro x hx
        exact (Finset.mem_filter.mp hx).1
      rw [Finset.inter_eq_right.mpr hsub]
    _ ≤ _ := total_boundary_mass_le S level T q

/-- With a uniform shift, a boundary strip occupying at most a `ρ` fraction
of the residues has expected discard cost at most `ρ` times total mass. -/
theorem average_boundary_discard_cost_le (S : State G)
    (level : Fin n → ℕ) (T q : ℕ) (hT : 0 < T)
    (ρ : ℝ) (hq : (q : ℝ) ≤ ρ * T) :
    (∑ s : Fin T,
      (((S.H.edgeFinset \ (S.discard (boundaryBags S level T q s)).H.edgeFinset).card +
        ((S.active ∩ boundaryBags S level T q s).biUnion S.bag).card : ℕ) : ℝ)) / T ≤
      ρ * (∑ x ∈ S.active, (S.mass x : ℝ)) := by
  classical
  let cost : Fin T → ℕ := fun s =>
    (S.H.edgeFinset \ (S.discard (boundaryBags S level T q s)).H.edgeFinset).card +
      ((S.active ∩ boundaryBags S level T q s).biUnion S.bag).card
  let W : ℕ := ∑ x ∈ S.active, S.mass x
  have hnat : (∑ s : Fin T, cost s) ≤ q * W :=
    total_boundary_discard_cost_le S level T q
  have hreal : (∑ s : Fin T, (cost s : ℝ)) ≤ (q : ℝ) * (W : ℝ) := by
    exact_mod_cast hnat
  have hW : 0 ≤ (W : ℝ) := by positivity
  have hTreal : (0 : ℝ) < T := by exact_mod_cast hT
  change (∑ s : Fin T, (cost s : ℝ)) / T ≤
    ρ * (∑ x ∈ S.active, (S.mass x : ℝ))
  have hWcast : (W : ℝ) = ∑ x ∈ S.active, (S.mass x : ℝ) := by
    simp [W]
  rw [← hWcast]
  apply (div_le_iff₀ hTreal).2
  nlinarith [mul_nonneg (sub_nonneg.mpr hq) hW]

theorem average_log_boundary_discard_cost_le (S : State G)
    (T k : ℕ) (hT : 0 < T) (ρ : ℝ)
    (hq : ((2 * k + 1 : ℕ) : ℝ) ≤ ρ * T) :
    (∑ s : Fin T,
      (((S.H.edgeFinset \ (S.discard (logBoundaryBags S T k s)).H.edgeFinset).card +
        ((S.active ∩ logBoundaryBags S T k s).biUnion S.bag).card : ℕ) : ℝ)) / T ≤
      ρ * (∑ x ∈ S.active, (S.mass x : ℝ)) := by
  exact average_boundary_discard_cost_le S
    (fun x => Nat.log2 (S.mass x) + k) T (2 * k + 1) hT ρ hq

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

noncomputable def pairWitnesses (S : State G) (a b : Fin n) :
    Finset (Fin n × Fin n) :=
  ((S.bag a).product (S.bag b)).filter (fun z => S.H.Adj z.1 z.2)

private theorem card_pairWitnesses (S : State G) (a b : Fin n) :
    (pairWitnesses S a b).card = ryo.BagMass.linkWeight S.H S.bag a b := by
  classical
  simp only [pairWitnesses, ryo.BagMass.linkWeight, Finset.card_filter]
  exact Finset.sum_product' (S.bag a) (S.bag b)
    (fun x y => if S.H.Adj x y then (1 : ℕ) else 0)

theorem State.cutPair_card_le_weight (S : State G) (a b : Fin n) :
    (S.H.edgeFinset.filter (· ∈ cutPairEdges S.bag a b)).card ≤
      ryo.BagMass.linkWeight S.H S.bag a b := by
  classical
  calc
    (S.H.edgeFinset.filter (· ∈ cutPairEdges S.bag a b)).card ≤
        ((pairWitnesses S a b).image (fun z => s(z.1, z.2))).card := by
      apply Finset.card_le_card
      intro e he
      obtain ⟨hedge, hcut⟩ := Finset.mem_filter.mp he
      obtain ⟨u, hu, v, hv, rfl⟩ := hcut
      apply Finset.mem_image.mpr
      refine ⟨(u,v), ?_, rfl⟩
      simp only [pairWitnesses, Finset.mem_filter]
      exact ⟨Finset.mem_product.mpr ⟨hu, hv⟩,
        (SimpleGraph.mem_edgeSet S.H).mp (SimpleGraph.mem_edgeFinset.mp hedge)⟩
    _ ≤ (pairWitnesses S a b).card := Finset.card_image_le
    _ = ryo.BagMass.linkWeight S.H S.bag a b := card_pairWitnesses S a b

noncomputable def cutPairs (K : Set (Sym2 (Fin n))) : Finset (Fin n × Fin n) :=
  Finset.univ.filter (fun z => s(z.1,z.2) ∈ K)

theorem State.cutLinks_card_le_sum_weight (S : State G)
    (K : Set (Sym2 (Fin n))) :
    (S.H.edgeFinset.filter (· ∈ cutLinksEdges S K)).card ≤
      ∑ z ∈ cutPairs K, ryo.BagMass.linkWeight S.H S.bag z.1 z.2 := by
  classical
  calc
    (S.H.edgeFinset.filter (· ∈ cutLinksEdges S K)).card ≤
        ( (cutPairs K).biUnion (fun z =>
            S.H.edgeFinset.filter (· ∈ cutPairEdges S.bag z.1 z.2)) ).card := by
      apply Finset.card_le_card
      intro e he
      obtain ⟨hedge, hcut⟩ := Finset.mem_filter.mp he
      obtain ⟨a, b, hab, ha, hb, hpair⟩ := hcut
      apply Finset.mem_biUnion.mpr
      refine ⟨(a,b), ?_, ?_⟩
      · simp only [cutPairs, Finset.mem_filter, Finset.mem_univ, true_and]
        exact hab
      · exact Finset.mem_filter.mpr ⟨hedge, hpair⟩
    _ ≤ ∑ z ∈ cutPairs K,
          (S.H.edgeFinset.filter (· ∈ cutPairEdges S.bag z.1 z.2)).card :=
      Finset.card_biUnion_le
    _ ≤ ∑ z ∈ cutPairs K,
          ryo.BagMass.linkWeight S.H S.bag z.1 z.2 := by
      apply Finset.sum_le_sum
      intro z hz
      exact S.cutPair_card_le_weight z.1 z.2

theorem State.cutLinks_deleted_card_le_sum_weight (S : State G)
    (K : Set (Sym2 (Fin n))) :
    (S.H.edgeFinset \ (S.cutLinks K).H.edgeFinset).card ≤
      ∑ z ∈ cutPairs K, ryo.BagMass.linkWeight S.H S.bag z.1 z.2 := by
  have hfin : S.H.edgeFinset \ (S.cutLinks K).H.edgeFinset =
      S.H.edgeFinset.filter (· ∈ cutLinksEdges S K) := by
    ext e
    simp only [Finset.mem_sdiff, Finset.mem_filter, SimpleGraph.mem_edgeFinset]
    change e ∈ S.H.edgeSet ∧
      e ∉ (S.H.deleteEdges (cutLinksEdges S K)).edgeSet ↔
      e ∈ S.H.edgeSet ∧ e ∈ cutLinksEdges S K
    rw [SimpleGraph.edgeSet_deleteEdges]
    simp only [Set.mem_sdiff]
    tauto
  rw [hfin]
  exact S.cutLinks_card_le_sum_weight K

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

theorem gapPairs_iff (S : State G) (A B : ℕ) (x y : Fin n) :
    s(x, y) ∈ gapPairs S A B ↔
      (quotient S.H S.active S.bag).Adj x y ∧ gapRatio S A B x y := by
  constructor
  · rintro ⟨u, v, huv, hq, hgap⟩
    rcases Sym2.eq_iff.mp huv with ⟨hxu, hyv⟩ | ⟨hxv, hyu⟩
    · subst u; subst v
      exact ⟨hq, hgap⟩
    · subst u; subst v
      exact ⟨hq.symm, by simpa only [gapRatio, or_comm] using hgap⟩
  · rintro ⟨hq, hgap⟩
    exact ⟨x, y, rfl, hq, hgap⟩

/-- Ordered, disjoint mass-ratio windows cannot both contain the same link. -/
theorem gapRatio_disjoint_of_separated (S : State G)
    (A B A' B' : ℕ) (hA : 1 ≤ A) (hA' : 1 ≤ A')
    (hsep : B ≤ A') (x y : Fin n)
    (h : gapRatio S A B x y) (h' : gapRatio S A' B' x y) : False := by
  rcases h with h | h <;> rcases h' with h' | h'
  · nlinarith [Nat.mul_le_mul_right (S.mass x) hsep]
  · nlinarith [Nat.zero_le (S.mass x), Nat.zero_le (S.mass y)]
  · nlinarith [Nat.zero_le (S.mass x), Nat.zero_le (S.mass y)]
  · nlinarith [Nat.mul_le_mul_right (S.mass y) hsep]

theorem gapPairs_choice_unique (S : State G) {N : ℕ}
    (A B : Fin N → ℕ) (hA : ∀ i, 1 ≤ A i)
    (hsep : ∀ i j, i < j → B i ≤ A j)
    (x y : Fin n) :
    (Finset.univ.filter (fun i => s(x, y) ∈ gapPairs S (A i) (B i))).card ≤ 1 := by
  classical
  apply Finset.card_le_one_iff.mpr
  intro i j hi hj
  have hgi := (gapPairs_iff S (A i) (B i) x y).mp
    (Finset.mem_filter.mp hi).2 |>.2
  have hgj := (gapPairs_iff S (A j) (B j) x y).mp
    (Finset.mem_filter.mp hj).2 |>.2
  rcases lt_trichotomy i j with hij | heq | hji
  · exact False.elim (gapRatio_disjoint_of_separated S
      (A i) (B i) (A j) (B j) (hA i) (hA j) (hsep i j hij) x y hgi hgj)
  · exact heq
  · exact False.elim (gapRatio_disjoint_of_separated S
      (A j) (B j) (A i) (B i) (hA j) (hA i) (hsep j i hji) x y hgj hgi)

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

/-- Cutting one uniformly selected gap from an ordered family costs at most
the total bag mass after summing over all choices. The bound uses the safe
oriented-pair charge, so it does not need uniqueness of an original edge's
bag owner. -/
theorem State.total_separated_gap_cut_cost_le_mass (S : State G) {N : ℕ}
    (A B : Fin N → ℕ) (hA : ∀ i, 1 ≤ A i)
    (hsep : ∀ i j, i < j → B i ≤ A j) :
    (∑ i : Fin N,
      (S.H.edgeFinset \ (S.cutLinks (gapPairs S (A i) (B i))).H.edgeFinset).card) ≤
      ∑ x ∈ S.active, S.mass x := by
  classical
  let w : Fin n × Fin n → ℕ := fun z =>
    ryo.BagMass.linkWeight S.H S.activeBag z.1 z.2
  have hactive : ∀ i : Fin N, ∀ z ∈ cutPairs (gapPairs S (A i) (B i)),
      z.1 ∈ S.active ∧ z.2 ∈ S.active := by
    intro i z hz
    have hpair : s(z.1, z.2) ∈ gapPairs S (A i) (B i) := by
      simpa [cutPairs] using hz
    have hq := (gapPairs_iff S (A i) (B i) z.1 z.2).mp hpair |>.1
    exact ⟨hq.2.1, hq.2.2.1⟩
  have hone : ∀ z : Fin n × Fin n,
      (∑ i : Fin N, if z ∈ cutPairs (gapPairs S (A i) (B i))
        then w z else 0) ≤ w z := by
    intro z
    have hcount := gapPairs_choice_unique S A B hA hsep z.1 z.2
    have hcount' :
        (Finset.univ.filter (fun i =>
          z ∈ cutPairs (gapPairs S (A i) (B i)))).card ≤ 1 := by
      simpa [cutPairs] using hcount
    calc
      _ = (Finset.univ.filter (fun i =>
          z ∈ cutPairs (gapPairs S (A i) (B i)))).card * w z := by
        simp [Finset.sum_ite, Finset.sum_const_zero, Finset.sum_const]
      _ ≤ 1 * w z := Nat.mul_le_mul_right _ hcount'
      _ = w z := one_mul _
  have hweight : ∀ i : Fin N,
      (∑ z ∈ cutPairs (gapPairs S (A i) (B i)),
        ryo.BagMass.linkWeight S.H S.bag z.1 z.2) =
      ∑ z ∈ cutPairs (gapPairs S (A i) (B i)), w z := by
    intro i
    apply Finset.sum_congr rfl
    intro z hz
    obtain ⟨hx, hy⟩ := hactive i z hz
    simp [w, ryo.BagMass.linkWeight, State.activeBag, hx, hy]
  have hlocal : ∀ x : Fin n,
      (∑ y : Fin n, ryo.BagMass.linkWeight
        S.H S.activeBag x y) ≤
      if x ∈ S.active then S.mass x else 0 := by
    intro x
    by_cases hx : x ∈ S.active
    · simpa only [if_pos hx] using S.activeBag_linkWeight_sum_le_mass x hx
    · simp [State.activeBag, hx, ryo.BagMass.linkWeight]
  calc
    _ ≤ ∑ i : Fin N, ∑ z ∈ cutPairs (gapPairs S (A i) (B i)),
          ryo.BagMass.linkWeight S.H S.bag z.1 z.2 := by
      apply Finset.sum_le_sum
      intro i hi
      exact S.cutLinks_deleted_card_le_sum_weight (gapPairs S (A i) (B i))
    _ = ∑ i : Fin N, ∑ z ∈ cutPairs (gapPairs S (A i) (B i)), w z := by
      apply Finset.sum_congr rfl
      intro i hi
      exact hweight i
    _ = ∑ z : Fin n × Fin n, ∑ i : Fin N,
          if z ∈ cutPairs (gapPairs S (A i) (B i)) then w z else 0 := by
      rw [Finset.sum_comm]
      simp
    _ ≤ ∑ z : Fin n × Fin n, w z := by
      apply Finset.sum_le_sum
      intro z hz
      exact hone z
    _ = ∑ x : Fin n, ∑ y : Fin n,
          ryo.BagMass.linkWeight S.H S.activeBag x y := by
      simp only [w, Fintype.sum_prod_type]
    _ ≤ ∑ x : Fin n, if x ∈ S.active then S.mass x else 0 := by
      apply Finset.sum_le_sum
      intro x hx
      exact hlocal x
    _ = ∑ x ∈ S.active, S.mass x := by
      simp

theorem State.average_separated_gap_cut_cost_le (S : State G) {N : ℕ}
    (A B : Fin N → ℕ) (hN : 0 < N)
    (hA : ∀ i, 1 ≤ A i)
    (hsep : ∀ i j, i < j → B i ≤ A j)
    (ρ : ℝ) (hρ : (1 : ℝ) ≤ ρ * N) :
    (∑ i : Fin N,
      (((S.H.edgeFinset \ (S.cutLinks (gapPairs S (A i) (B i))).H.edgeFinset).card : ℕ) : ℝ)) / N ≤
      ρ * ∑ x ∈ S.active, (S.mass x : ℝ) := by
  classical
  let cost : Fin N → ℕ := fun i =>
    (S.H.edgeFinset \ (S.cutLinks (gapPairs S (A i) (B i))).H.edgeFinset).card
  let W : ℕ := ∑ x ∈ S.active, S.mass x
  have hnat : (∑ i : Fin N, cost i) ≤ W :=
    S.total_separated_gap_cut_cost_le_mass A B hA hsep
  have hreal : (∑ i : Fin N, (cost i : ℝ)) ≤ (W : ℝ) := by
    exact_mod_cast hnat
  have hW : 0 ≤ (W : ℝ) := by positivity
  have hNreal : (0 : ℝ) < N := by exact_mod_cast hN
  change (∑ i : Fin N, (cost i : ℝ)) / N ≤
    ρ * ∑ x ∈ S.active, (S.mass x : ℝ)
  have hWcast : (W : ℝ) = ∑ x ∈ S.active, (S.mass x : ℝ) := by
    simp [W]
  rw [← hWcast]
  apply (div_le_iff₀ hNreal).2
  nlinarith [mul_nonneg (sub_nonneg.mpr hρ) hW]

end ryo.Planar.BagState
end Unit74
section Unit75
-- ryo.GapWindowChoice
open scoped Classical BigOperators

namespace ryo.Planar.GapWindowChoice

def lower (base : ℕ) (required : ℕ → ℕ) (i : ℕ) : ℕ :=
  2 ^ exponent base required i

theorem lower_lt_upper (base : ℕ) (required : ℕ → ℕ) (i : ℕ) :
    lower base required i < upper base required i := by
  simp only [lower, upper, exponent]
  omega

theorem required_lt_upper (base : ℕ) (required : ℕ → ℕ) (i : ℕ) :
    required (lower base required i) < upper base required i := by
  simp only [lower, upper, exponent]
  omega

theorem upper_lt_next_lower (base : ℕ) (required : ℕ → ℕ) (i : ℕ) :
    upper base required i < lower base required (i + 1) := by
  simpa only [upper, lower] using
    (Nat.lt_pow_self (n := exponent base required (i + 1)) (a := 2) (by decide))

theorem lower_strictMono (base : ℕ) (required : ℕ → ℕ) :
    StrictMono (lower base required) := by
  apply strictMono_nat_of_lt_succ
  intro i
  exact (lower_lt_upper base required i).trans
    (upper_lt_next_lower base required i)

theorem separated (base : ℕ) (required : ℕ → ℕ)
    {i j : ℕ} (hij : i < j) :
    upper base required i ≤ lower base required j := by
  have hstep := (upper_lt_next_lower base required i).le
  exact hstep.trans ((lower_strictMono base required).monotone (Nat.succ_le_iff.mpr hij))

theorem positive_lower (base : ℕ) (required : ℕ → ℕ) (i : ℕ) :
    1 ≤ lower base required i := by
  simp only [lower]
  exact Nat.one_le_two_pow

/-- The endpoints supplied here discharge the separated-window hypotheses
of `BagRatioGap` for every finite choice of gaps. -/
theorem finite_separated (base N : ℕ) (required : ℕ → ℕ) :
    (∀ i : Fin N, 1 ≤ lower base required i) ∧
    (∀ i j : Fin N, i < j →
      upper base required i ≤ lower base required j) ∧
    (∀ i : Fin N, required (lower base required i) < upper base required i) := by
  refine ⟨fun i => positive_lower base required i, ?_,
    fun i => required_lt_upper base required i⟩
  intro i j hij
  exact separated base required hij

/-- Apply the finite window construction to the actual quotient-edge cuts. -/
theorem average_constructed_gap_cost_le {n : ℕ}
    {G : SimpleGraph (Fin n)} (S : ryo.Planar.BagState.State G)
    (base N : ℕ) (required : ℕ → ℕ) (hN : 0 < N)
    (ρ : ℝ) (hρ : (1 : ℝ) ≤ ρ * N) :
    (∑ i : Fin N,
      (((S.H.edgeFinset \ (S.cutLinks
        (ryo.Planar.BagState.gapPairs S
          (lower base required i) (upper base required i))).H.edgeFinset).card : ℕ) : ℝ)) / N ≤
      ρ * ∑ x ∈ S.active, (S.mass x : ℝ) := by
  classical
  obtain ⟨hA, hsep, _⟩ := finite_separated base N required
  exact S.average_separated_gap_cut_cost_le
    (fun i => lower base required i) (fun i => upper base required i)
    hN hA hsep ρ hρ

end ryo.Planar.GapWindowChoice
end Unit75
section Unit76
-- ryo.WeightedSparse
open MeasureTheory Finset
open scoped Classical

namespace ryo.WeightedSparse

theorem tail_integrable {α : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (w : α → ℝ)
    (hw : ∀ x, 0 ≤ w x) :
    IntegrableOn (fun t : ℝ => (Measure.count : Measure α).real {x | t < w x})
      (Set.Ioi 0) volume := by
  let M : ℝ := ∑ x : α, w x
  have hwm (x : α) : w x ≤ M := by
    exact Finset.single_le_sum (fun y hy => hw y) (Finset.mem_univ x)
  have hmeas : Measurable (fun t : ℝ => (Measure.count : Measure α).real {x | t < w x}) := by
    apply Measurable.ennreal_toReal
    exact Antitone.measurable (fun t s hts => MeasureTheory.measure_mono (fun x hx => lt_of_le_of_lt hts hx))
  have hbounded : ∀ t : ℝ, ‖(Measure.count : Measure α).real {x | t < w x}‖ ≤ (Fintype.card α : ℝ) := by
    intro t
    simp only [Measure.real, Measure.count_apply_finite (hs := Set.toFinite _), ENNReal.toReal_natCast]
    simp only [Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _ : (0 : ℝ) ≤ _)]
    exact_mod_cast Finset.card_le_card (Finset.subset_univ _)
  have hlocal : IntegrableOn (fun t : ℝ => (Measure.count : Measure α).real {x | t < w x})
      (Set.Ioc 0 M) volume := by
    apply Measure.integrableOn_of_bounded
    · simp
    · exact hmeas.aestronglyMeasurable
    · exact Filter.Eventually.of_forall (fun t => hbounded t)
  apply (hlocal.of_forall_sdiff_eq_zero (t := Set.Ioi 0) measurableSet_Ioi)
  intro t ht
  have hMt : M < t := by
    simp only [Set.mem_sdiff, Set.mem_Ioi, Set.mem_Ioc] at ht
    exact lt_of_not_ge (fun h => ht.2 ⟨ht.1, h⟩)
  have hz : {x : α | t < w x} = ∅ := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    exact not_lt.mpr ((hwm x).trans hMt.le)
  simp [hz, Measure.real]

theorem weighted_incidence {V E : Type*} [Fintype V] [Fintype E]
    (u v : E → V) (m : V → ℝ) (a : ℕ)
    (hm : ∀ x, 0 ≤ m x)
    (hsparse : ∀ S : Finset V,
      (Finset.univ.filter fun e : E => u e ∈ S ∧ v e ∈ S).card ≤ a * S.card) :
    (∑ e : E, min (m (u e)) (m (v e))) ≤ (a : ℝ) * ∑ x : V, m x := by
  letI : MeasurableSpace E := ⊤
  letI : MeasurableSpace V := ⊤
  let f : E → ℝ := fun e => min (m (u e)) (m (v e))
  have hf_nn : 0 ≤ᵐ[Measure.count] f := Filter.Eventually.of_forall (fun e => le_min (hm _) (hm _))
  have hm_nn : 0 ≤ᵐ[Measure.count] m := Filter.Eventually.of_forall hm
  have hf_int : Integrable f Measure.count := Integrable.of_finite
  have hm_int : Integrable m Measure.count := Integrable.of_finite
  have hE := hf_int.integral_eq_integral_meas_lt hf_nn
  have hV := hm_int.integral_eq_integral_meas_lt hm_nn
  rw [integral_count] at hE hV
  change (∑ e : E, f e) ≤ (a : ℝ) * ∑ x : V, m x
  rw [hE, hV]
  rw [← MeasureTheory.integral_const_mul]
  apply MeasureTheory.setIntegral_mono_on
  · exact tail_integrable f (fun e => le_min (hm _) (hm _))
  · exact (tail_integrable m hm).const_mul (a : ℝ)
  · exact measurableSet_Ioi
  · intro t ht
    simp only [Measure.real, Measure.count_apply_finite (hs := Set.toFinite _), ENNReal.toReal_natCast]
    have hl : (Set.toFinite {e : E | t < f e}).toFinset =
        Finset.univ.filter (fun e : E => u e ∈ Finset.univ.filter (fun x : V => t < m x) ∧
          v e ∈ Finset.univ.filter (fun x : V => t < m x)) := by
      ext e
      simp [f]
    have hr : (Set.toFinite {x : V | t < m x}).toFinset =
        Finset.univ.filter (fun x : V => t < m x) := by
      ext x
      simp
    rw [hl, hr]
    exact_mod_cast hsparse (Finset.univ.filter (fun x : V => t < m x))

theorem weighted_graph {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (m : V → ℝ) (a : ℕ)
    (hm : ∀ x, 0 ≤ m x)
    (hsparse : ∀ S : Finset V, (G.induce (S : Set V)).edgeFinset.card ≤ a * S.card) :
    (∑ e ∈ G.edgeFinset, min (m e.out.1) (m e.out.2)) ≤
      (a : ℝ) * ∑ x : V, m x := by
  classical
  have hfilter (S : Finset V) :
      (Finset.univ.filter (fun e : G.edgeFinset => e.val.out.1 ∈ S ∧ e.val.out.2 ∈ S)).card ≤
        a * S.card := by
    have h := hsparse S
    rw [← G.card_filter_edgeFinset_toFinset_subset] at h
    have heq : (Finset.univ.filter (fun e : G.edgeFinset => e.val.out.1 ∈ S ∧ e.val.out.2 ∈ S)).card =
        (G.edgeFinset.filter (fun e => e.toFinset ⊆ S)).card := by
      rw [Finset.card_filter, Finset.card_filter]
      rw [Finset.sum_subtype G.edgeFinset (fun _ => Iff.rfl)
        (fun e => if e.toFinset ⊆ S then 1 else 0)]
      apply Finset.sum_congr rfl
      intro e he
      congr 1
      have hp : e.val.toFinset ⊆ S ↔ e.val.out.1 ∈ S ∧ e.val.out.2 ∈ S := by
        rw [← e.val.out_eq, Sym2.toFinset_mk_eq]
        simp [Finset.insert_subset_iff]
      exact propext hp.symm
    rw [heq]
    exact h
  have h := weighted_incidence (E := G.edgeFinset)
    (fun e => e.val.out.1) (fun e => e.val.out.2) m a hm (by
      intro S
      convert hfilter S using 1
      · congr 1
        ext e
        simp)
  rw [Finset.sum_subtype G.edgeFinset (fun _ => Iff.rfl)
    (fun e => min (m e.out.1) (m e.out.2))]
  exact h

end ryo.WeightedSparse
end Unit76
section Unit77
-- ryo.RetainedSparseOfficial
open SimpleGraph Finset
open scoped Classical
namespace ryo.OfficialSparse
open ryo.SamplingCount

theorem pair_incidence_bound {A B : Type*} [DecidableEq A] [DecidableEq B]
    (E : Finset A) (Ω : Finset B) (inc : B → A → Prop)
    (p cap : ℕ)
    (hper : ∀ e ∈ E, Ω.card ≤ p * (Ω.filter fun ω => inc ω e).card)
    (hsample : ∀ ω ∈ Ω, (E.filter fun e => inc ω e).card ≤ cap) :
    E.card * Ω.card ≤ p * Ω.card * cap := by
  classical
  have hswap :
      (∑ e ∈ E, (Ω.filter fun ω => inc ω e).card) =
        ∑ ω ∈ Ω, (E.filter fun e => inc ω e).card := by
    simp_rw [Finset.card_eq_sum_ones, Finset.sum_filter]
    rw [Finset.sum_comm]
  have hleft : E.card * Ω.card ≤
      p * (∑ e ∈ E, (Ω.filter fun ω => inc ω e).card) := by
    calc
      E.card * Ω.card = ∑ _e ∈ E, Ω.card := by simp
      _ ≤ ∑ e ∈ E, p * (Ω.filter fun ω => inc ω e).card := by
        apply Finset.sum_le_sum
        intro e he
        exact hper e he
      _ = p * (∑ e ∈ E, (Ω.filter fun ω => inc ω e).card) := by rw [Finset.mul_sum]
  have hright : (∑ ω ∈ Ω, (E.filter fun e => inc ω e).card) ≤ Ω.card * cap := by
    calc
      _ ≤ ∑ _ω ∈ Ω, cap := by
        apply Finset.sum_le_sum
        intro ω hω
        exact hsample ω hω
      _ = Ω.card * cap := by simp
  rw [hswap] at hleft
  simpa only [Nat.mul_assoc] using hleft.trans (Nat.mul_le_mul_left p hright)

noncomputable def retainedSet {W : Type*} [Fintype W] [DecidableEq W]
    (C : SimpleGraph W) (S : Finset W) : Finset W := by
  classical
  exact S.filter (sampledRetained C S)

private theorem retained_indep {W : Type*} [Fintype W] [DecidableEq W]
    (C : SimpleGraph W) (S : Finset W) :
    ∀ x ∈ retainedSet C S, ∀ y ∈ retainedSet C S, ¬ C.Adj x y := by
  classical
  intro x hx y hy hxy
  have hx' : sampledRetained C S x := (Finset.mem_filter.mp hx).2
  have hyS : y ∈ S := (Finset.mem_filter.mp hy).1
  exact (Finset.disjoint_left.mp hx'.2 hyS) (C.mem_neighborFinset x y |>.mpr hxy)

private theorem sample_minor_edges_le {n : ℕ} {W : Type*} [Fintype W] [DecidableEq W] (G : SimpleGraph (Fin n)) (H C : SimpleGraph W)
    (support : W → Finset (Fin n)) (S : Finset W)
    (hmap : ∃ R : G.RotationScheme, R.IsPlanarMap)
    (hne : ∀ x, (support x).Nonempty)
    (hconn : ∀ x, (G.induce (↑(support x) : Set (Fin n))).Connected)
    (hconflict : ∀ x y, x ≠ y →
      (∃ v, v ∈ support x ∧ v ∈ support y) → C.Adj x y)
    (hlink : ∀ x y, H.Adj x y →
      ∃ a ∈ support x, ∃ b ∈ support y, G.Adj a b) :
    (H.induce (↑(retainedSet C S) : Set W)).edgeSet.ncard ≤
      3 * Fintype.card W := by
  let R := retainedSet C S
  obtain ⟨rot, hrot⟩ := hmap
  have hminor : (H.induce (↑R : Set W)).edgeSet.ncard ≤ 3 * R.card := by
    have h := hrot.branchSet_edge_bound
      (H := H.induce (↑R : Set W))
      (fun x : (↑R : Set W) => (↑(support x.1) : Set (Fin n)))
      (fun x => by simpa using hne x.1)
      (fun x => hconn x.1)
      (by
        intro x y hxy
        apply Set.disjoint_left.mpr
        intro v hvx hvy
        have hbase : x.1 ≠ y.1 := by
          intro hxyval
          exact hxy (Subtype.ext hxyval)
        have hc := hconflict x.1 y.1 hbase ⟨v, hvx, hvy⟩
        exact (retained_indep C S x.1 x.2 y.1 y.2) hc)
      (by
        intro x y hadj
        exact hlink x.1 y.1 hadj)
    have hcard : Nat.card (↑R : Set W) = R.card := by
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
      simp
    simpa only [hcard] using h
  have hRcard : R.card ≤ Fintype.card W := by
    simpa only [Finset.card_univ] using
      Finset.card_le_card (Finset.subset_univ R)
  exact hminor.trans (Nat.mul_le_mul_left 3 hRcard)

private theorem sample_nonconflict_edges_le {n : ℕ} {W : Type*} [Fintype W] [DecidableEq W] (G : SimpleGraph (Fin n)) (H C : SimpleGraph W)
    (support : W → Finset (Fin n)) (S : Finset W)
    (hmap : ∃ R : G.RotationScheme, R.IsPlanarMap)
    (hne : ∀ x, (support x).Nonempty)
    (hconn : ∀ x, (G.induce (↑(support x) : Set (Fin n))).Connected)
    (hconflict : ∀ x y, x ≠ y →
      (∃ v, v ∈ support x ∧ v ∈ support y) → C.Adj x y)
    (hlink : ∀ x y, H.Adj x y →
      ∃ a ∈ support x, ∃ b ∈ support y, G.Adj a b) :
    (((H.edgeFinset \ C.edgeFinset).filter
       (fun e => e.toFinset ⊆ retainedSet C S)).card) ≤
      3 * Fintype.card W := by
  classical
  let R := retainedSet C S
  have hsub : ((H.edgeFinset \ C.edgeFinset).filter
        (fun e => e.toFinset ⊆ R)) ⊆
      H.edgeFinset.filter (fun e => e.toFinset ⊆ R) := by
    intro e he
    rcases Finset.mem_filter.mp he with ⟨heE, heR⟩
    exact Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp heE).1, heR⟩
  calc
    _ ≤ (H.edgeFinset.filter (fun e => e.toFinset ⊆ R)).card :=
      Finset.card_le_card hsub
    _ = (H.induce (↑R : Set W)).edgeFinset.card :=
      H.card_filter_edgeFinset_toFinset_subset R
    _ = (H.induce (↑R : Set W)).edgeSet.ncard := by
      rw [← (H.induce (↑R : Set W)).coe_edgeFinset]
      exact Set.ncard_coe_finset _ |>.symm
    _ ≤ 3 * Fintype.card W :=
      sample_minor_edges_le G H C support S hmap hne hconn hconflict hlink

private theorem pair_edge_sample_fraction {W : Type*} [Fintype W] [DecidableEq W]
    (C : SimpleGraph W) (D : ℕ) (hdeg : ∀ z, C.degree z ≤ D)
    (e : Sym2 W) (heC : e ∉ C.edgeFinset) :
    2 ^ (Fintype.card W) ≤
      2 ^ (2 * (D + 1)) *
        ((Finset.univ.powerset).filter
          (fun S => e.toFinset ⊆ retainedSet C S)).card := by
  classical
  induction e using Sym2.ind with
  | h x y =>
    have hxy : ¬C.Adj x y := by
      intro h
      exact heC (C.mem_edgeFinset.mpr h)
    have hpair := pair_retained_fraction C D hdeg x y hxy
    have hevent :
        (Finset.univ.powerset).filter
          (fun S => s(x, y).toFinset ⊆ retainedSet C S) =
        (Finset.univ.powerset).filter
          (fun S => sampledRetained C S x ∧ sampledRetained C S y) := by
      ext S
      simp [retainedSet, sampledRetained, Sym2.toFinset_mk_eq,
        Finset.insert_subset_iff, Finset.singleton_subset_iff]
    rwa [hevent]

/-- A conflict graph of bounded degree and planar branch-support graph force a
linear bound on quotient links joining nonconflicting supports. -/
theorem nonconflicting_quotient_edges_le
    {n : ℕ} {W : Type*} [Fintype W] [DecidableEq W]
    (G : SimpleGraph (Fin n)) (H C : SimpleGraph W) (support : W → Finset (Fin n))
    (hmap : ∃ R : G.RotationScheme, R.IsPlanarMap)
    (hne : ∀ x, (support x).Nonempty)
    (hconn : ∀ x, (G.induce (↑(support x) : Set (Fin n))).Connected)
    (hconflict : ∀ x y, x ≠ y →
      (∃ v, v ∈ support x ∧ v ∈ support y) → C.Adj x y)
    (hlink : ∀ x y, H.Adj x y →
      ∃ a ∈ support x, ∃ b ∈ support y, G.Adj a b)
    (D : ℕ) (hdeg : ∀ x, C.degree x ≤ D) :
    (H.edgeFinset \ C.edgeFinset).card ≤
      2 ^ (2 * (D + 1)) * (3 * Fintype.card W) := by
  classical
  let E : Finset (Sym2 W) := H.edgeFinset \ C.edgeFinset
  let Ω : Finset (Finset W) := Finset.univ.powerset
  let inc : Finset W → Sym2 W → Prop :=
    fun S e => e.toFinset ⊆ retainedSet C S
  have h := pair_incidence_bound E Ω inc
    (2 ^ (2 * (D + 1))) (3 * Fintype.card W) (by
      intro e he
      have heC : e ∉ C.edgeFinset := (Finset.mem_sdiff.mp he).2
      simpa only [Ω, inc, Finset.card_powerset, Finset.card_univ] using
        pair_edge_sample_fraction C D hdeg e heC) (by
      intro S _
      simpa only [E, inc] using
        sample_nonconflict_edges_le G H C support S hmap hne hconn hconflict hlink)
  have hpos : 0 < Ω.card := by simp [Ω]
  have h' : E.card * Ω.card ≤
      (2 ^ (2 * (D + 1)) * (3 * Fintype.card W)) * Ω.card := by
    simpa only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using h
  exact Nat.le_of_mul_le_mul_right h' hpos

/-- Full edge count: conflicting links are paid by the conflict graph's degree. -/
theorem quotient_edges_le_of_supports
    {n : ℕ} {W : Type*} [Fintype W] [DecidableEq W]
    (G : SimpleGraph (Fin n)) (H C : SimpleGraph W) (support : W → Finset (Fin n))
    (hmap : ∃ R : G.RotationScheme, R.IsPlanarMap)
    (hne : ∀ x, (support x).Nonempty)
    (hconn : ∀ x, (G.induce (↑(support x) : Set (Fin n))).Connected)
    (hconflict : ∀ x y, x ≠ y →
      (∃ v, v ∈ support x ∧ v ∈ support y) → C.Adj x y)
    (hlink : ∀ x y, H.Adj x y →
      ∃ a ∈ support x, ∃ b ∈ support y, G.Adj a b)
    (D : ℕ) (hdeg : ∀ x, C.degree x ≤ D) :
    2 * H.edgeFinset.card ≤
      (6 * 2 ^ (2 * (D + 1)) + D) * Fintype.card W := by
  classical
  have hnonconf := nonconflicting_quotient_edges_le
    G H C support hmap hne hconn hconflict hlink D hdeg
  have hconf : 2 * C.edgeFinset.card ≤ D * Fintype.card W := by
    rw [← C.sum_degrees_eq_twice_card_edges]
    calc
      (∑ x, C.degree x) ≤ ∑ _x : W, D := by
        apply Finset.sum_le_sum
        intro x _
        exact hdeg x
      _ = D * Fintype.card W := by simp [Nat.mul_comm]
  have hsplit : H.edgeFinset.card ≤
      (H.edgeFinset \ C.edgeFinset).card + C.edgeFinset.card := by
    have h := Finset.card_sdiff_add_card_inter H.edgeFinset C.edgeFinset
    have hi : (H.edgeFinset ∩ C.edgeFinset).card ≤ C.edgeFinset.card :=
      Finset.card_le_card Finset.inter_subset_right
    omega
  have hnon2 : 2 * (H.edgeFinset \ C.edgeFinset).card ≤
      6 * 2 ^ (2 * (D + 1)) * Fintype.card W := by
    calc
      _ ≤ 2 * (2 ^ (2 * (D + 1)) * (3 * Fintype.card W)) :=
        Nat.mul_le_mul_left 2 hnonconf
      _ = _ := by ring
  calc
    2 * H.edgeFinset.card ≤
        2 * ((H.edgeFinset \ C.edgeFinset).card + C.edgeFinset.card) :=
      Nat.mul_le_mul_left 2 hsplit
    _ = 2 * (H.edgeFinset \ C.edgeFinset).card + 2 * C.edgeFinset.card := by ring
    _ ≤ 6 * 2 ^ (2 * (D + 1)) * Fintype.card W + D * Fintype.card W :=
      Nat.add_le_add hnon2 hconf
    _ = (6 * 2 ^ (2 * (D + 1)) + D) * Fintype.card W := by ring

/-- Hereditary form used by the layer-cake estimate: every selected set of bags
has linearly many quotient links. -/
theorem induced_quotient_edges_le_of_supports
    {n : ℕ} {W : Type*} [Fintype W] [DecidableEq W]
    (G : SimpleGraph (Fin n)) (H C : SimpleGraph W) (support : W → Finset (Fin n))
    (U : Finset W) (hmap : ∃ R : G.RotationScheme, R.IsPlanarMap)
    (hne : ∀ x ∈ U, (support x).Nonempty)
    (hconn : ∀ x ∈ U, (G.induce (↑(support x) : Set (Fin n))).Connected)
    (hconflict : ∀ x ∈ U, ∀ y ∈ U, x ≠ y →
      (∃ v, v ∈ support x ∧ v ∈ support y) → C.Adj x y)
    (hlink : ∀ x ∈ U, ∀ y ∈ U, H.Adj x y →
      ∃ a ∈ support x, ∃ b ∈ support y, G.Adj a b)
    (D : ℕ) (hdeg : ∀ x ∈ U, C.degree x ≤ D) :
    (H.induce (↑U : Set W)).edgeFinset.card ≤
      (3 * 2 ^ (2 * (D + 1)) + D) * U.card := by
  classical
  let H' := H.induce (↑U : Set W)
  let C' := C.induce (↑U : Set W)
  let support' : (↑U : Set W) → Finset (Fin n) := fun x => support x.1
  have hdeg' : ∀ x : (↑U : Set W), C'.degree x ≤ D := by
    intro x
    have hsub : (C'.neighborFinset x).map
        (Function.Embedding.subtype (· ∈ (↑U : Set W))) ⊆ C.neighborFinset x.1 := by
      intro v hv
      obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hv
      have hadj' : C'.Adj x y := (C'.mem_neighborFinset x y).mp hy
      exact (C.mem_neighborFinset x.1 y.1).mpr hadj'
    have hle : C'.degree x ≤ C.degree x.1 := by
      calc
        _ = (C'.neighborFinset x).card := rfl
        _ = ((C'.neighborFinset x).map
          (Function.Embedding.subtype (· ∈ (↑U : Set W)))).card :=
            (Finset.card_map _).symm
        _ ≤ (C.neighborFinset x.1).card := Finset.card_le_card hsub
        _ = C.degree x.1 := rfl
    exact hle.trans (hdeg x.1 x.2)
  have hbound := quotient_edges_le_of_supports G H' C' support'
    hmap (fun x => hne x.1 x.2)
    (fun x => hconn x.1 x.2)
    (by
      intro x y hxy hoverlap
      exact hconflict x.1 x.2 y.1 y.2
        (by intro h; exact hxy (Subtype.ext h)) hoverlap)
    (fun x y hxy => hlink x.1 x.2 y.1 y.2 hxy)
    D hdeg'
  have hcoef : 6 * 2 ^ (2 * (D + 1)) + D ≤
      2 * (3 * 2 ^ (2 * (D + 1)) + D) := by omega
  have hscaled : 2 * H'.edgeFinset.card ≤
      2 * ((3 * 2 ^ (2 * (D + 1)) + D) * U.card) := by
    have hUcard : Fintype.card (↑U : Set W) = U.card := by
      rw [Fintype.card_subtype]
      simp
    calc
      _ ≤ (6 * 2 ^ (2 * (D + 1)) + D) * Fintype.card (↑U : Set W) := hbound
      _ ≤ (2 * (3 * 2 ^ (2 * (D + 1)) + D)) * U.card := by
        rw [hUcard]
        exact Nat.mul_le_mul_right U.card hcoef
      _ = _ := by ring
  exact Nat.le_of_mul_le_mul_left hscaled (by omega)

/-- The layer-cake consequence: all quotient links, counted with their smaller
endpoint mass, have total weight linear in the total bag mass. -/
theorem weighted_quotient_links_le_of_supports
    {n : ℕ} {W : Type*} [Fintype W] [DecidableEq W]
    (G : SimpleGraph (Fin n)) (H C : SimpleGraph W) (support : W → Finset (Fin n))
    (hmap : ∃ R : G.RotationScheme, R.IsPlanarMap)
    (hne : ∀ x, (support x).Nonempty)
    (hconn : ∀ x, (G.induce (↑(support x) : Set (Fin n))).Connected)
    (hconflict : ∀ x y, x ≠ y →
      (∃ v, v ∈ support x ∧ v ∈ support y) → C.Adj x y)
    (hlink : ∀ x y, H.Adj x y →
      ∃ a ∈ support x, ∃ b ∈ support y, G.Adj a b)
    (D : ℕ) (hdeg : ∀ x, C.degree x ≤ D)
    (m : W → ℝ) (hm : ∀ x, 0 ≤ m x) :
    (∑ e ∈ H.edgeFinset, min (m e.out.1) (m e.out.2)) ≤
      ((3 * 2 ^ (2 * (D + 1)) + D : ℕ) : ℝ) * ∑ x : W, m x := by
  classical
  apply ryo.WeightedSparse.weighted_graph H m
    (3 * 2 ^ (2 * (D + 1)) + D) hm
  intro U
  exact induced_quotient_edges_le_of_supports G H C support U hmap
    (fun x _ => hne x) (fun x _ => hconn x)
    (fun x _ y _ hxy hoverlap => hconflict x y hxy hoverlap)
    (fun x _ y _ hxy => hlink x y hxy)
    D (fun x _ => hdeg x)

/-- The hereditary weighted quotient bound for a graph with the official
straight-line plane witness. The support and conflict hypotheses are explicit. -/
theorem weighted_official_quotient_links_le
    {n : ℕ} {W : Type*} [Fintype W] [DecidableEq W]
    (g : AtlasA.Graph n) (hg : AtlasA.simple g) (hp : AtlasA.plane g)
    (H C : SimpleGraph W) (support : W → Finset (Fin n))
    (hne : ∀ x, (support x).Nonempty)
    (hconn : ∀ x, ((ryo.PlaneDrawingBridge.graph g).induce
      (↑(support x) : Set (Fin n))).Connected)
    (hconflict : ∀ x y, x ≠ y →
      (∃ v, v ∈ support x ∧ v ∈ support y) → C.Adj x y)
    (hlink : ∀ x y, H.Adj x y →
      ∃ a ∈ support x, ∃ b ∈ support y,
        (ryo.PlaneDrawingBridge.graph g).Adj a b)
    (D : ℕ) (hdeg : ∀ x, C.degree x ≤ D)
    (m : W → ℝ) (hm : ∀ x, 0 ≤ m x) :
    (∑ e ∈ H.edgeFinset, min (m e.out.1) (m e.out.2)) ≤
      ((3 * 2 ^ (2 * (D + 1)) + D : ℕ) : ℝ) * ∑ x : W, m x := by
  obtain ⟨p, hd⟩ := ryo.PlaneDrawingBridge.straightLineDrawing_of_plane g hg hp
  have hmap : ∃ R : (ryo.PlaneDrawingBridge.graph g).RotationScheme,
      R.IsPlanarMap :=
    ⟨_, SimpleGraph.isPlanarMap_geomCCWRotationScheme
      (ryo.PlaneDrawingBridge.graph g) p hd⟩
  exact weighted_quotient_links_le_of_supports
    (ryo.PlaneDrawingBridge.graph g) H C support hmap
    hne hconn hconflict hlink D hdeg m hm

end ryo.OfficialSparse
end Unit77
section Unit78
-- ryo.StateSparseBridge
open SimpleGraph
open scoped Classical BigOperators
namespace ryo.Planar.BagState

variable {n : ℕ} (g : AtlasA.Graph n)

noncomputable def State.activeQuotient
    (S : State (ryo.PlaneDrawingBridge.graph g)) :
    SimpleGraph (↑S.active : Set (Fin n)) :=
  (quotient S.H S.active S.bag).induce (↑S.active : Set (Fin n))

/-- The state invariants supply the branch-support and original-edge witnesses
needed for weighted quotient sparsity. Bounded support conflict is still a
separate premise to be established in the grouping round. -/
theorem State.weighted_activeQuotient_le
    (hg : AtlasA.simple g) (hp : AtlasA.plane g)
    (S : State (ryo.PlaneDrawingBridge.graph g))
    (C : SimpleGraph (↑S.active : Set (Fin n)))
    (hconflict : ∀ x y : (↑S.active : Set (Fin n)), x ≠ y →
      (∃ v, v ∈ S.support x.1 ∧ v ∈ S.support y.1) → C.Adj x y)
    (D : ℕ) (hdeg : ∀ x, C.degree x ≤ D) :
    (∑ e ∈ (S.activeQuotient g).edgeFinset,
      min ((S.mass e.out.1.1 : ℕ) : ℝ) ((S.mass e.out.2.1 : ℕ) : ℝ)) ≤
      ((3 * 2 ^ (2 * (D + 1)) + D : ℕ) : ℝ) *
        ∑ x : (↑S.active : Set (Fin n)), ((S.mass x.1 : ℕ) : ℝ) := by
  classical
  let Hq := S.activeQuotient g
  let B : (↑S.active : Set (Fin n)) → Finset (Fin n) := fun x => S.support x.1
  have hne : ∀ x, (B x).Nonempty := by
    intro x
    obtain ⟨v, hv⟩ := S.nonempty x.1 x.2
    exact ⟨v, S.contained x.1 x.2 hv⟩
  have hconn : ∀ x, ((ryo.PlaneDrawingBridge.graph g).induce
      (↑(B x) : Set (Fin n))).Connected := by
    intro x
    exact S.connected x.1 x.2
  have hlink : ∀ x y, Hq.Adj x y →
      ∃ a ∈ B x, ∃ b ∈ B y,
        (ryo.PlaneDrawingBridge.graph g).Adj a b := by
    intro x y hxy
    exact S.quotient_link_supported_by_original hxy
  exact ryo.OfficialSparse.weighted_official_quotient_links_le
    g hg hp Hq C B hne hconn hconflict hlink D hdeg
    (fun x => ((S.mass x.1 : ℕ) : ℝ)) (fun x => Nat.cast_nonneg _)

end ryo.Planar.BagState
end Unit78
section Unit79
-- ryo.WeightedEdgeDouble
open SimpleGraph Finset
open scoped Classical BigOperators
namespace ryo.WeightedEdgeDouble

/-- Symmetric edge weights summed over ordered graph edges are counted
exactly twice. This version includes zero weights and isolated vertices. -/
theorem ordered_eq_twice_undirected {n : ℕ}
    (H : SimpleGraph (Fin n)) (w : Sym2 (Fin n) → ℝ) :
    (∑ z : Fin n × Fin n,
      if H.Adj z.1 z.2 then w s(z.1, z.2) else 0) =
      2 * ∑ e ∈ H.edgeFinset, w e := by
  classical
  have hmap : ∀ d ∈ (Finset.univ : Finset H.Dart), d.edge ∈ H.edgeFinset := by
    intro d hd
    exact SimpleGraph.mem_edgeFinset.mpr d.edge_mem
  have hfiber : (∑ d : H.Dart, w d.edge) =
      2 * ∑ e ∈ H.edgeFinset, w e := by
    calc
      _ = ∑ e ∈ H.edgeFinset,
          ∑ d ∈ (Finset.univ : Finset H.Dart) with d.edge = e, w d.edge := by
            rw [Finset.sum_fiberwise_of_maps_to hmap]
      _ = ∑ e ∈ H.edgeFinset, 2 * w e := by
            apply Finset.sum_congr rfl
            intro e he
            have hconstant : ∀ d ∈ (Finset.univ.filter
                (fun d : H.Dart => d.edge = e)), w d.edge = w e := by
              intro d hd
              rw [(Finset.mem_filter.mp hd).2]
            rw [Finset.sum_congr rfl hconstant]
            simp [H.dart_edge_fiber_card e (SimpleGraph.mem_edgeFinset.mp he)]
      _ = _ := by rw [Finset.mul_sum]
  have hpair : (∑ d : H.Dart, w d.edge) =
      ∑ z ∈ (Finset.univ : Finset (Fin n × Fin n)).filter
        (fun z => H.Adj z.1 z.2), w s(z.1,z.2) := by
    apply Finset.sum_bij (fun d _ => d.toProd)
    · intro d hd
      simp [d.adj]
    · intro d hd e he hde
      exact SimpleGraph.Dart.toProd_injective hde
    · intro z hz
      have hadj : H.Adj z.1 z.2 := (Finset.mem_filter.mp hz).2
      exact ⟨⟨z, hadj⟩, Finset.mem_univ _, rfl⟩
    · intro d hd
      rfl
  rw [hpair] at hfiber
  simpa only [Finset.sum_filter] using hfiber

end ryo.WeightedEdgeDouble
end Unit79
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

/-- The actual edge-deletion cost of cutting light links, conditional on
the weighted sparsity bound of the current quotient. The factor two comes
from the safe oriented-pair charge in `BagMultiCut`. -/
theorem State.light_cut_cost_le_of_weighted_sparse (S : State G)
    (τ C : ℝ) (hτ : 0 ≤ τ)
    (hsparse : (∑ e ∈ (quotient S.H S.active S.bag).edgeFinset,
        S.minMassWeight e) ≤
      C * ∑ x ∈ S.active, (S.mass x : ℝ)) :
    (((S.H.edgeFinset \ (S.cutLinks (S.lightPairs τ)).H.edgeFinset).card : ℕ) : ℝ) ≤
      2 * τ * C * ∑ x ∈ S.active, (S.mass x : ℝ) := by
  classical
  let Q := quotient S.H S.active S.bag
  let K := S.lightPairs τ
  have hnat := S.cutLinks_deleted_card_le_sum_weight K
  have hcast : (((S.H.edgeFinset \ (S.cutLinks K).H.edgeFinset).card : ℕ) : ℝ) ≤
      ∑ z ∈ cutPairs K,
        (ryo.BagMass.linkWeight S.H S.bag z.1 z.2 : ℝ) := by
    exact_mod_cast hnat
  have hactive : ∀ z ∈ cutPairs K, z.1 ∈ S.active ∧ z.2 ∈ S.active := by
    intro z hz
    have hK : s(z.1,z.2) ∈ K := by simpa [cutPairs] using hz
    have hq : Q.Adj z.1 z.2 := (S.lightPairs_iff τ z.1 z.2).mp hK |>.1
    exact ⟨hq.2.1, hq.2.2.1⟩
  have hweight : (∑ z ∈ cutPairs K,
      (ryo.BagMass.linkWeight S.H S.bag z.1 z.2 : ℝ)) =
      ∑ z ∈ cutPairs K, S.linkWeightSym s(z.1,z.2) := by
    apply Finset.sum_congr rfl
    intro z hz
    obtain ⟨hx, hy⟩ := hactive z hz
    simp [State.linkWeightSym, ryo.BagMass.linkWeight,
      State.activeBag, hx, hy]
  have hpoint : ∀ z : Fin n × Fin n,
      (if z ∈ cutPairs K then S.linkWeightSym s(z.1,z.2) else 0) ≤
        τ * (if Q.Adj z.1 z.2 then S.minMassWeight s(z.1,z.2) else 0) := by
    intro z
    by_cases hz : z ∈ cutPairs K
    · have hk : s(z.1,z.2) ∈ K := by simpa [cutPairs] using hz
      have hinfo := (S.lightPairs_iff τ z.1 z.2).mp hk
      have hq : Q.Adj z.1 z.2 := hinfo.1
      simp only [if_pos hz, if_pos hq]
      simpa [State.linkWeightSym, State.minMassWeight]
        using (le_of_lt hinfo.2)
    · by_cases hq : Q.Adj z.1 z.2
      · simp only [if_neg hz, if_pos hq]
        exact mul_nonneg hτ (by simp [State.minMassWeight])
      · simp [hz, hq]
  have hdouble := ryo.WeightedEdgeDouble.ordered_eq_twice_undirected
    Q S.minMassWeight
  calc
    _ ≤ ∑ z ∈ cutPairs K,
        (ryo.BagMass.linkWeight S.H S.bag z.1 z.2 : ℝ) := hcast
    _ = ∑ z ∈ cutPairs K, S.linkWeightSym s(z.1,z.2) := hweight
    _ = ∑ z : Fin n × Fin n,
          if z ∈ cutPairs K then S.linkWeightSym s(z.1,z.2) else 0 := by simp
    _ ≤ τ * ∑ z : Fin n × Fin n,
          if Q.Adj z.1 z.2 then S.minMassWeight s(z.1,z.2) else 0 := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro z hz
      exact hpoint z
    _ = τ * (2 * ∑ e ∈ Q.edgeFinset, S.minMassWeight e) := by
      rw [hdouble]
    _ ≤ τ * (2 * (C * ∑ x ∈ S.active, (S.mass x : ℝ))) := by
      apply mul_le_mul_of_nonneg_left _ hτ
      exact mul_le_mul_of_nonneg_left hsparse (by norm_num)
    _ = _ := by ring

end ryo.Planar.BagState
end Unit80
section Unit81
-- ryo.StateSparseLightBridge
open SimpleGraph Finset
open scoped Classical BigOperators
namespace ryo.Planar.BagState

variable {n : ℕ} {G : SimpleGraph (Fin n)}

/-- The full-label quotient has no edges outside active labels, so its
weighted edge sum equals the induced active quotient's edge sum. -/
theorem State.full_quotient_min_mass_eq_active (S : State G) :
    (∑ e ∈ (quotient S.H S.active S.bag).edgeFinset,
      S.minMassWeight e) =
    ∑ e ∈ ((quotient S.H S.active S.bag).induce
      (↑S.active : Set (Fin n))).edgeFinset,
      min (S.mass e.out.1.1 : ℝ) (S.mass e.out.2.1 : ℝ) := by
  classical
  let Q := quotient S.H S.active S.bag
  have hsupport : Q.support ⊆ (↑S.active : Set (Fin n)) := by
    intro x hx
    obtain ⟨y, hxy⟩ := (Q.mem_support).mp hx
    exact hxy.2.1
  have hmap := Q.map_edgeFinset_induce_of_support_subset hsupport
  change (∑ e ∈ Q.edgeFinset, S.minMassWeight e) =
    ∑ e ∈ (Q.induce (↑S.active : Set (Fin n))).edgeFinset,
      min (S.mass e.out.1.1 : ℝ) (S.mass e.out.2.1 : ℝ)
  rw [← hmap, Finset.sum_map]
  apply Finset.sum_congr
  · ext e
    simp only [SimpleGraph.mem_edgeFinset]
  intro e he
  induction e using Sym2.ind with
  | h x y =>
      simp only [State.minMassWeight, Sym2.lift_mk,
        Function.Embedding.sym2Map_apply, Sym2.map_mk]
      have hout := (s(x,y)).out_eq
      rcases Sym2.eq_iff.mp hout with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
      · change (s(x,y)).out.1 = x at h₁
        change (s(x,y)).out.2 = y at h₂
        rw [h₁, h₂]
        rfl
      · change (s(x,y)).out.1 = y at h₁
        change (s(x,y)).out.2 = x at h₂
        rw [h₁, h₂, min_comm]
        rfl

/-- Instantiate the light-link cutting cost on an official plane graph.
Only the round's bounded support-conflict hypothesis remains explicit. -/
theorem State.official_light_cut_cost_le
    (g : AtlasA.Graph n) (hg : AtlasA.simple g) (hp : AtlasA.plane g)
    (S : State (ryo.PlaneDrawingBridge.graph g))
    (C : SimpleGraph (↑S.active : Set (Fin n)))
    (hconflict : ∀ x y : (↑S.active : Set (Fin n)), x ≠ y →
      (∃ v, v ∈ S.support x.1 ∧ v ∈ S.support y.1) → C.Adj x y)
    (D : ℕ) (hdeg : ∀ x, C.degree x ≤ D)
    (τ : ℝ) (hτ : 0 ≤ τ) :
    (((S.H.edgeFinset \ (S.cutLinks (S.lightPairs τ)).H.edgeFinset).card : ℕ) : ℝ) ≤
      2 * τ * ((3 * 2 ^ (2 * (D + 1)) + D : ℕ) : ℝ) *
        ∑ x ∈ S.active, (S.mass x : ℝ) := by
  have hsparse := S.weighted_activeQuotient_le g hg hp C hconflict D hdeg
  unfold State.activeQuotient at hsparse
  have hsum : (∑ x : (↑S.active : Set (Fin n)), (S.mass x.1 : ℝ)) =
      ∑ x ∈ S.active, (S.mass x : ℝ) := by
    rw [← Finset.sum_coe_sort S.active]
    apply Finset.sum_congr
    · ext x
      simp
    · intro x hx
      rfl
  rw [hsum] at hsparse
  change (∑ e ∈ ((quotient S.H S.active S.bag).induce
    (↑S.active : Set (Fin n))).edgeFinset,
      min (S.mass e.out.1.1 : ℝ) (S.mass e.out.2.1 : ℝ)) ≤
    ((3 * 2 ^ (2 * (D + 1)) + D : ℕ) : ℝ) *
      ∑ x ∈ S.active, (S.mass x : ℝ) at hsparse
  rw [← S.full_quotient_min_mass_eq_active] at hsparse
  exact S.light_cut_cost_le_of_weighted_sparse τ _ hτ hsparse

end ryo.Planar.BagState

namespace ryo.Planar.BagState

/-- The actual active-support conflict graph supplies the conflict witness in
the weighted planar estimate. Only its quantitative degree bound remains. -/
theorem State.official_light_cut_cost_le_of_conflict_degree {n : ℕ}
    (g : AtlasA.Graph n) (hg : AtlasA.simple g) (hp : AtlasA.plane g)
    (S : State (ryo.PlaneDrawingBridge.graph g))
    (D : ℕ) (hdeg : ∀ x, S.supportConflict.degree x ≤ D)
    (τ : ℝ) (hτ : 0 ≤ τ) :
    (((S.H.edgeFinset \ (S.cutLinks (S.lightPairs τ)).H.edgeFinset).card : ℕ) : ℝ) ≤
      2 * τ * ((3 * 2 ^ (2 * (D + 1)) + D : ℕ) : ℝ) *
        ∑ x ∈ S.active, (S.mass x : ℝ) := by
  classical
  let C := S.supportConflict.induce (↑S.active : Set (Fin n))
  have hsupport : S.supportConflict.support ⊆ (↑S.active : Set (Fin n)) := by
    intro x hx
    obtain ⟨y, hxy⟩ := (S.supportConflict.mem_support).mp hx
    exact hxy.2.1
  have hCdeg : ∀ x, C.degree x ≤ D := by
    intro x
    change (S.supportConflict.induce (↑S.active : Set (Fin n))).degree x ≤ D
    have hneigh : S.supportConflict.neighborSet x.1 ⊆
        (↑S.active : Set (Fin n)) :=
      (S.supportConflict.neighborSet_subset_support x.1).trans hsupport
    have hmap :
        ((S.supportConflict.induce (↑S.active : Set (Fin n))).neighborFinset x).map
          (Function.Embedding.subtype (· ∈ (↑S.active : Set (Fin n)))) =
        S.supportConflict.neighborFinset x.1 := by
      ext y
      simp [SimpleGraph.mem_neighborFinset]
      intro hadj
      exact hneigh hadj
    calc
      (S.supportConflict.induce (↑S.active : Set (Fin n))).degree x =
          ((S.supportConflict.induce (↑S.active : Set (Fin n))).neighborFinset x).card := by
            exact ((S.supportConflict.induce (↑S.active : Set (Fin n))).card_neighborFinset_eq_degree x).symm
      _ = (S.supportConflict.neighborFinset x.1).card := by
        simpa only [Finset.card_map] using congrArg Finset.card hmap
      _ = S.supportConflict.degree x.1 := S.supportConflict.card_neighborFinset_eq_degree x.1
      _ ≤ D := hdeg x.1
  have hCconflict : ∀ x y : (↑S.active : Set (Fin n)), x ≠ y →
      (∃ v, v ∈ S.support x.1 ∧ v ∈ S.support y.1) → C.Adj x y := by
    intro x y hne hmeet
    change S.supportConflict.Adj x.1 y.1
    refine ⟨?_, x.2, y.2, ?_⟩
    · intro hxy
      exact hne (Subtype.ext hxy)
    · obtain ⟨v, hxv, hyv⟩ := hmeet
      intro hd
      exact (Finset.disjoint_left.mp hd) hxv hyv
  exact S.official_light_cut_cost_le g hg hp C hCconflict D hCdeg τ hτ

end ryo.Planar.BagState
end Unit81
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
section Unit85
-- ryo.BagPreRoundCost
open SimpleGraph Finset
open scoped Classical BigOperators
namespace ryo.Planar.BagState

variable {n : ℕ} {G : SimpleGraph (Fin n)}

/-- A set removed over three successive stages is charged to the first
stage at which each of its members disappears. No nesting hypothesis is
needed for this upper bound. -/
theorem three_sdiff_card_le {α : Type*} [DecidableEq α]
    (A B C D : Finset α) :
    (A \ D).card ≤ (A \ B).card + (B \ C).card + (C \ D).card := by
  have hsub : A \ D ⊆ (A \ B) ∪ ((B \ C) ∪ (C \ D)) := by
    intro x hx
    have hA := (Finset.mem_sdiff.mp hx).1
    have hD := (Finset.mem_sdiff.mp hx).2
    by_cases hB : x ∈ B
    · by_cases hC : x ∈ C
      · exact Finset.mem_union_right _ (Finset.mem_union_right _
          (Finset.mem_sdiff.mpr ⟨hC, hD⟩))
      · exact Finset.mem_union_right _ (Finset.mem_union_left _
          (Finset.mem_sdiff.mpr ⟨hB, hC⟩))
    · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hA, hB⟩)
  calc
    (A \ D).card ≤ ((A \ B) ∪ ((B \ C) ∪ (C \ D))).card :=
      Finset.card_le_card hsub
    _ ≤ (A \ B).card + ((B \ C) ∪ (C \ D)).card := Finset.card_union_le _ _
    _ ≤ (A \ B).card + ((B \ C).card + (C \ D).card) :=
      Nat.add_le_add_left (Finset.card_union_le _ _) _
    _ = _ := by omega

/-- The actual final edge-and-isolate loss is bounded by the costs of the
light cut, selected gap cut, and boundary discard in their own states. -/
theorem State.preRound_cost_le_stage_costs (S : State G)
    (τ : ℝ) (k B T : ℕ) (s : Fin T) :
    let X := S.cutLinks (S.lightPairs τ)
    let Y := X.cutGap k B
    let Z := Y.markComparable k
    let R := ryo.Planar.BinBoundary.logBoundaryBags Z T k s
    (S.H.edgeFinset \ (Z.discard R).H.edgeFinset).card +
      ((Z.active ∩ R).biUnion Z.bag).card ≤
      (S.H.edgeFinset \ X.H.edgeFinset).card +
      (X.H.edgeFinset \ Y.H.edgeFinset).card +
      (Z.H.edgeFinset \ (Z.discard R).H.edgeFinset).card +
      ((Z.active ∩ R).biUnion Z.bag).card := by
  let X := S.cutLinks (S.lightPairs τ)
  let Y := X.cutGap k B
  let Z := Y.markComparable k
  let R := ryo.Planar.BinBoundary.logBoundaryBags Z T k s
  change (S.H.edgeFinset \ (Z.discard R).H.edgeFinset).card +
      ((Z.active ∩ R).biUnion Z.bag).card ≤
      (S.H.edgeFinset \ X.H.edgeFinset).card +
      (X.H.edgeFinset \ Y.H.edgeFinset).card +
      (Z.H.edgeFinset \ (Z.discard R).H.edgeFinset).card +
      ((Z.active ∩ R).biUnion Z.bag).card
  have h := three_sdiff_card_le S.H.edgeFinset X.H.edgeFinset
    Y.H.edgeFinset (Z.discard R).H.edgeFinset
  have hZ : Z.H.edgeFinset = Y.H.edgeFinset := rfl
  rw [hZ]
  omega

/-- Averaging a pointwise three-stage cost inequality over a finite shift.
This arithmetic step is kept separate from the state-specific costs. -/
theorem average_three_stage_cost {T : ℕ} (hT : 0 < T)
    (L G : ℕ) (C total : Fin T → ℕ) (ρ W : ℝ)
    (hpoint : ∀ s, total s ≤ L + G + C s)
    (hC : (∑ s : Fin T, (C s : ℝ)) / T ≤ ρ * W) :
    (∑ s : Fin T, (total s : ℝ)) / T ≤
      (L : ℝ) + (G : ℝ) + ρ * W := by
  have hpointR : ∀ s, (total s : ℝ) ≤ (L : ℝ) + (G : ℝ) + C s := by
    intro s
    exact_mod_cast hpoint s
  have hsum : (∑ s : Fin T, (total s : ℝ)) ≤
      ∑ s : Fin T, ((L : ℝ) + (G : ℝ) + C s) := by
    apply Finset.sum_le_sum
    intro s hs
    exact hpointR s
  have hT' : (0 : ℝ) < T := by exact_mod_cast hT
  have hconstant : (∑ s : Fin T, ((L : ℝ) + (G : ℝ) + C s)) / T =
      (L : ℝ) + (G : ℝ) + (∑ s : Fin T, (C s : ℝ)) / T := by
    simp only [Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_fin, nsmul_eq_mul]
    field_simp
  calc
    _ ≤ (∑ s : Fin T, ((L : ℝ) + (G : ℝ) + C s)) / T :=
      div_le_div_of_nonneg_right hsum hT'.le
    _ = (L : ℝ) + (G : ℝ) + (∑ s : Fin T, (C s : ℝ)) / T := hconstant
    _ ≤ _ := by linarith

/-- Average the actual final edge-and-isolate loss over the logarithmic
boundary shift, after fixing the light and ratio-gap cuts. -/
theorem State.average_preRound_shift_cost_le (S : State G)
    (τ : ℝ) (k B T : ℕ) (hT : 0 < T) (ρ : ℝ)
    (hq : ((2 * k + 1 : ℕ) : ℝ) ≤ ρ * T) :
    let X := S.cutLinks (S.lightPairs τ)
    let Y := X.cutGap k B
    let Z := Y.markComparable k
    let R := fun s : Fin T => ryo.Planar.BinBoundary.logBoundaryBags Z T k s
    (∑ s : Fin T,
      (((S.H.edgeFinset \ (Z.discard (R s)).H.edgeFinset).card +
        ((Z.active ∩ R s).biUnion Z.bag).card : ℕ) : ℝ)) / T ≤
      (((S.H.edgeFinset \ X.H.edgeFinset).card : ℕ) : ℝ) +
      (((X.H.edgeFinset \ Y.H.edgeFinset).card : ℕ) : ℝ) +
      ρ * ∑ x ∈ S.active, (S.mass x : ℝ) := by
  classical
  let X := S.cutLinks (S.lightPairs τ)
  let Y := X.cutGap k B
  let Z := Y.markComparable k
  let R : Fin T → Finset (Fin n) :=
    fun s => ryo.Planar.BinBoundary.logBoundaryBags Z T k s
  let L := (S.H.edgeFinset \ X.H.edgeFinset).card
  let F := (X.H.edgeFinset \ Y.H.edgeFinset).card
  let C : Fin T → ℕ := fun s =>
    (Z.H.edgeFinset \ (Z.discard (R s)).H.edgeFinset).card +
      ((Z.active ∩ R s).biUnion Z.bag).card
  let total : Fin T → ℕ := fun s =>
    (S.H.edgeFinset \ (Z.discard (R s)).H.edgeFinset).card +
      ((Z.active ∩ R s).biUnion Z.bag).card
  have hpoint : ∀ s, total s ≤ L + F + C s := by
    intro s
    simpa only [total, L, F, C, R, X, Y, Z, Nat.add_assoc]
      using S.preRound_cost_le_stage_costs τ k B T s
  have hC := ryo.Planar.BinBoundary.average_log_boundary_discard_cost_le
    Z T k hT ρ hq
  change (∑ s : Fin T, (C s : ℝ)) / T ≤
    ρ * ∑ x ∈ S.active, (S.mass x : ℝ) at hC
  exact average_three_stage_cost hT L F C total ρ
    (∑ x ∈ S.active, (S.mass x : ℝ)) hpoint hC

end ryo.Planar.BagState
end Unit85
section Unit86
-- ryo.BagPreRoundAverage
open SimpleGraph Finset
open scoped Classical BigOperators
namespace ryo.Planar.BagState

variable {n : ℕ} {G : SimpleGraph (Fin n)}

/-- Combine a fixed first-stage charge, an average over ratio windows, and
conditional averages over window-dependent boundary shifts. -/
theorem average_nested_three_charges {N : ℕ} (hN : 0 < N)
    (T : Fin N → ℕ) (L : ℕ) (F : Fin N → ℕ)
    (cost : (i : Fin N) → Fin (T i) → ℕ)
    (ρ W : ℝ)
    (hshift : ∀ i,
      (∑ s : Fin (T i), (cost i s : ℝ)) / (T i : ℝ) ≤
        (L : ℝ) + (F i : ℝ) + ρ * W)
    (hfirst : (L : ℝ) ≤ ρ * W)
    (hgap : (∑ i : Fin N, (F i : ℝ)) / (N : ℝ) ≤ ρ * W) :
    (∑ i : Fin N,
      (∑ s : Fin (T i), (cost i s : ℝ)) / (T i : ℝ)) / (N : ℝ) ≤
        3 * ρ * W := by
  have hsum : (∑ i : Fin N,
      (∑ s : Fin (T i), (cost i s : ℝ)) / (T i : ℝ)) ≤
      ∑ i : Fin N, ((L : ℝ) + (F i : ℝ) + ρ * W) := by
    apply Finset.sum_le_sum
    intro i hi
    exact hshift i
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hconst :
      (∑ i : Fin N, ((L : ℝ) + (F i : ℝ) + ρ * W)) / N =
        (L : ℝ) + (∑ i : Fin N, (F i : ℝ)) / N + ρ * W := by
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin,
      nsmul_eq_mul]
    field_simp
  calc
    _ ≤ (∑ i : Fin N, ((L : ℝ) + (F i : ℝ) + ρ * W)) / N :=
      div_le_div_of_nonneg_right hsum hN'.le
    _ = (L : ℝ) + (∑ i : Fin N, (F i : ℝ)) / N + ρ * W := hconst
    _ ≤ 3 * ρ * W := by linarith

/-- The first three actual round charges for a window chosen uniformly from
`Fin N`, followed by a conditionally uniform logarithmic shift. The shift
length may depend on the window. -/
theorem State.average_preRound_three_charges (S : State G)
    (τ ρ : ℝ) (base N : ℕ) (required : ℕ → ℕ)
    (hN : 0 < N) (hNrho : (1 : ℝ) ≤ ρ * N)
    (T : Fin N → ℕ) (hT : ∀ i, 0 < T i)
    (hq : ∀ i : Fin N, ((2 * ryo.Planar.GapWindowChoice.exponent base required i + 1 : ℕ) : ℝ) ≤
      ρ * T i)
    (hfirst : (((S.H.edgeFinset \ (S.cutLinks (S.lightPairs τ)).H.edgeFinset).card : ℕ) : ℝ) ≤
      ρ * ∑ x ∈ S.active, (S.mass x : ℝ)) :
    let k := fun i : Fin N => ryo.Planar.GapWindowChoice.exponent base required i
    let B := fun i : Fin N => ryo.Planar.GapWindowChoice.upper base required i
    let X := S.cutLinks (S.lightPairs τ)
    let Z := fun i : Fin N => ((X.cutGap (k i) (B i)).markComparable (k i))
    let R := fun (i : Fin N) (s : Fin (T i)) =>
      ryo.Planar.BinBoundary.logBoundaryBags (Z i) (T i) (k i) s
    (∑ i : Fin N,
      (∑ s : Fin (T i),
        (((S.H.edgeFinset \ ((Z i).discard (R i s)).H.edgeFinset).card +
          (((Z i).active ∩ R i s).biUnion (Z i).bag).card : ℕ) : ℝ)) / (T i : ℝ)) /
        (N : ℝ) ≤ 3 * ρ * ∑ x ∈ S.active, (S.mass x : ℝ) := by
  classical
  let k : Fin N → ℕ := fun i => ryo.Planar.GapWindowChoice.exponent base required i
  let B : Fin N → ℕ := fun i => ryo.Planar.GapWindowChoice.upper base required i
  let X := S.cutLinks (S.lightPairs τ)
  let Y : Fin N → State G := fun i => X.cutGap (k i) (B i)
  let Z : Fin N → State G := fun i => (Y i).markComparable (k i)
  let R : (i : Fin N) → Fin (T i) → Finset (Fin n) :=
    fun i s => ryo.Planar.BinBoundary.logBoundaryBags (Z i) (T i) (k i) s
  let L := (S.H.edgeFinset \ X.H.edgeFinset).card
  let F : Fin N → ℕ := fun i => (X.H.edgeFinset \ (Y i).H.edgeFinset).card
  let cost : (i : Fin N) → Fin (T i) → ℕ := fun i s =>
    (S.H.edgeFinset \ ((Z i).discard (R i s)).H.edgeFinset).card +
      (((Z i).active ∩ R i s).biUnion (Z i).bag).card
  have hshift : ∀ i,
      (∑ s : Fin (T i), (cost i s : ℝ)) / (T i : ℝ) ≤
        (L : ℝ) + (F i : ℝ) +
          ρ * ∑ x ∈ S.active, (S.mass x : ℝ) := by
    intro i
    simpa only [cost, L, F, Y, Z, R, X, k, B] using
      S.average_preRound_shift_cost_le τ (k i) (B i) (T i)
        (hT i) ρ (hq i)
  have hgap : (∑ i : Fin N, (F i : ℝ)) / (N : ℝ) ≤
      ρ * ∑ x ∈ S.active, (S.mass x : ℝ) := by
    have h := ryo.Planar.GapWindowChoice.average_constructed_gap_cost_le
      X base N required hN ρ hNrho
    have hactive : X.active = S.active := rfl
    rw [hactive] at h
    convert h using 1
    · congr 1
    · simp [X, State.cutLinks_mass]
  change (L : ℝ) ≤ ρ * ∑ x ∈ S.active, (S.mass x : ℝ) at hfirst
  exact average_nested_three_charges hN T L F cost ρ
    (∑ x ∈ S.active, (S.mass x : ℝ)) hshift hfirst hgap

end ryo.Planar.BagState
end Unit86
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
section Unit89
-- ryo.ExceptionalActualCenters
open SimpleGraph Finset
open scoped Classical BigOperators
namespace ryo.Planar.ExceptionalActualCenters

open ryo.Planar.BagState

noncomputable def witness {n : ℕ} {G : SimpleGraph (Fin n)}
    (S : State G) (r A B j : ℕ) (x : Fin n) : Finset (Fin n) :=
  if h : HasFourTargets S r A B j x then Classical.choose h else ∅

theorem witness_spec {n : ℕ} {G : SimpleGraph (Fin n)}
    (S : State G) (r A B j : ℕ) (x : Fin n)
    (hx : x ∈ centers S r A B j) :
    S.supportConflict.IsIndepSet (witness S r A B j x : Set (Fin n)) ∧
    (witness S r A B j x).card = 4 ∧
    (∀ y ∈ witness S r A B j x,
      y ∈ S.active ∧ B * 2 ^ j ≤ A ^ r * S.mass y ∧
        y ∈ ryo.StableTargets.targets S.auxiliary
          (fun z t => (quotient S.H S.active S.bag).Adj z t) r x) := by
  classical
  have h : HasFourTargets S r A B j x :=
    (Finset.mem_filter.mp hx).2.2.2
  simpa [witness, h] using Classical.choose_spec h

/-- The manuscript's exceptional-center loss estimate with its center set
and four witnesses constructed from the actual one-snapshot condition.
Only degree and comparison invariants of that snapshot remain explicit. -/
theorem actual_centers_mass_charge {n : ℕ}
    {G : SimpleGraph (Fin n)} (S : State G)
    {RG : G.RotationScheme} (hplanar : RG.IsPlanarMap)
    (r d D C A B N : ℕ)
    (hA : 1 ≤ A) (hgap : 2 * C * (A ^ r * A ^ r) < B)
    (hdegree : ∀ z, S.auxiliary.degree z ≤ d)
    (hconf : ∀ z, S.supportConflict.degree z ≤ D)
    (hlocal : ∀ z t, S.auxiliary.Adj z t → S.mass z ≤ A * S.mass t)
    (hcompare : ∀ z t, z ∈ S.active → t ∈ S.active →
      ¬Disjoint (S.support z) (S.support t) → S.mass t ≤ C * S.mass z) :
    B * (∑ j ∈ Finset.range N, ∑ x ∈ centers S r A B j, S.mass x) ≤
      4 * ((((d + 1) ^ r) * ((d + 1) ^ r) * (D + 1) + 1) *
        (2 ^ (4 * (D + 1)) * 3)) * A ^ r *
        (∑ y ∈ S.active, S.mass y) := by
  classical
  apply ryo.Planar.ExceptionalLayer.exceptional_mass_charge_of_round_data
    (I := witness S r A B) S hplanar r d D C A B N hA hgap hdegree hconf hlocal
    S.active (centers S r A B)
  · intro y hy
    exact hy
  · intro j hj x hx
    exact (Finset.mem_filter.mp hx).1
  · exact hcompare
  · intro j hj x hx
    have h := (Finset.mem_filter.mp hx).2.2.1
    omega
  · intro j hj x hx
    exact (witness_spec S r A B j x hx).1
  · intro j hj x hx
    exact (witness_spec S r A B j x hx).2.1
  · intro j hj x hx y hy
    exact ⟨((witness_spec S r A B j x hx).2.2 y hy).1,
      ((witness_spec S r A B j x hx).2.2 y hy).2.1⟩
  · intro j hj x hx y hy
    exact ((witness_spec S r A B j x hx).2.2 y hy).2.2

end ryo.Planar.ExceptionalActualCenters
end Unit89
section Unit90
-- ryo.ExceptionalActualDiscard
open SimpleGraph Finset
open scoped Classical BigOperators
namespace ryo.Planar.ExceptionalActualCenters

open ryo.Planar.BagState

/-- Unioning possibly overlapping finite layers cannot cost more than
charging every layer separately when the cost function is natural-valued. -/
theorem sum_biUnion_le {ι κ : Type*} [DecidableEq ι]
    (s : Finset κ) (t : κ → Finset ι) (f : ι → ℕ) :
    ∑ x ∈ s.biUnion t, f x ≤ ∑ j ∈ s, ∑ x ∈ t j, f x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert j s hj ih =>
      rw [Finset.biUnion_insert, Finset.sum_insert hj]
      have h := Finset.sum_union_inter (s₁ := t j) (s₂ := s.biUnion t) (f := f)
      have hle : (∑ x ∈ t j ∪ s.biUnion t, f x) ≤
          (∑ x ∈ t j, f x) + ∑ x ∈ s.biUnion t, f x := by omega
      exact hle.trans (Nat.add_le_add_left ih _)

/-- The actual exceptional discard on a finite range of mass scales.
No list of witnesses is supplied by the caller; every removed center
satisfies the four-target test in the same frozen state. -/
noncomputable def discardExceptional {n : ℕ} {G : SimpleGraph (Fin n)}
    (S : State G) (r A B N : ℕ) : State G :=
  S.discard ((Finset.range N).biUnion (centers S r A B))

theorem actual_exceptional_discard_charge {n : ℕ}
    {G : SimpleGraph (Fin n)} (S : State G)
    {RG : G.RotationScheme} (hplanar : RG.IsPlanarMap)
    (r d D C A B N : ℕ)
    (hA : 1 ≤ A) (hgap : 2 * C * (A ^ r * A ^ r) < B)
    (hdegree : ∀ z, S.auxiliary.degree z ≤ d)
    (hconf : ∀ z, S.supportConflict.degree z ≤ D)
    (hlocal : ∀ z t, S.auxiliary.Adj z t → S.mass z ≤ A * S.mass t)
    (hcompare : ∀ z t, z ∈ S.active → t ∈ S.active →
      ¬Disjoint (S.support z) (S.support t) → S.mass t ≤ C * S.mass z) :
    B * ((S.H.edgeFinset \ (discardExceptional S r A B N).H.edgeFinset).card +
      ((S.active ∩ (Finset.range N).biUnion (centers S r A B)).biUnion S.bag).card) ≤
      4 * ((((d + 1) ^ r) * ((d + 1) ^ r) * (D + 1) + 1) *
        (2 ^ (4 * (D + 1)) * 3)) * A ^ r *
        (∑ y ∈ S.active, S.mass y) := by
  classical
  let R := (Finset.range N).biUnion (centers S r A B)
  have hRsub : R ⊆ S.active := by
    intro x hx
    obtain ⟨j, hj, hxj⟩ := Finset.mem_biUnion.mp hx
    exact (Finset.mem_filter.mp hxj).1
  have hR : S.active ∩ R = R := by
    ext x
    simp only [Finset.mem_inter]
    exact and_iff_right_of_imp (fun hx : x ∈ R => hRsub hx)
  have hcost := S.discard_cost_le_mass R
  rw [hR] at hcost
  have hsum := sum_biUnion_le (Finset.range N) (centers S r A B) S.mass
  have hcharge := actual_centers_mass_charge S hplanar r d D C A B N
    hA hgap hdegree hconf hlocal hcompare
  change B * ((S.H.edgeFinset \ (S.discard R).H.edgeFinset).card +
      ((S.active ∩ R).biUnion S.bag).card) ≤ _
  rw [hR]
  calc
    _ ≤ B * (∑ x ∈ R, S.mass x) := Nat.mul_le_mul_left B hcost
    _ ≤ B * (∑ j ∈ Finset.range N, ∑ x ∈ centers S r A B j, S.mass x) :=
      Nat.mul_le_mul_left B hsum
    _ ≤ _ := hcharge

end ryo.Planar.ExceptionalActualCenters
end Unit90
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
section Unit92
-- ryo.BagPreRoundExceptionalCharge
open SimpleGraph Finset
open scoped Classical BigOperators
namespace ryo.Planar.BagState

/-- Apply the actual exceptional-center discard charge immediately after the
concrete light-cut, ratio-gap, marking, and bin-boundary stages. -/
theorem State.preRound_exceptional_discard_charge {n : ℕ}
    {G : SimpleGraph (Fin n)} (S : State G)
    {RG : G.RotationScheme} (hplanar : RG.IsPlanarMap)
    (τ : ℝ) (hτ : 0 < τ) (k B T : ℕ) (s : Fin T)
    (r D K N : ℕ)
    (hD : ∀ x, S.supportConflict.degree x ≤ D)
    (hcover : (2 ^ k : ℝ) ≤ (K : ℝ) * τ)
    (hcompare : ∀ x y, S.supportConflict.Adj x y →
      S.mass x ≤ S.mass y * 2 ^ k)
    (hgap : 2 * (2 ^ k) * ((2 ^ k) ^ r * (2 ^ k) ^ r) < B) :
    let Q := S.preRound τ k B T s
    B * ((Q.H.edgeFinset \ (ryo.Planar.ExceptionalActualCenters.discardExceptional
      Q r (2 ^ k) B N).H.edgeFinset).card +
      ((Q.active ∩ (Finset.range N).biUnion
        (ryo.Planar.ExceptionalActualCenters.centers Q r (2 ^ k) B)).biUnion Q.bag).card) ≤
      4 * (((((D + K + 1) ^ r) * ((D + K + 1) ^ r) * (D + 1) + 1) *
        (2 ^ (4 * (D + 1)) * 3))) * (2 ^ k) ^ r *
        (∑ y ∈ Q.active, Q.mass y) := by
  classical
  let Q := S.preRound τ k B T s
  have hdegree : ∀ x, Q.auxiliary.degree x ≤ D + K :=
    S.preRound_auxiliary_degree_le τ hτ k B T s D K hD hcover
  have hconf : ∀ x, Q.supportConflict.degree x ≤ D :=
    S.preRound_conflict_degree_le τ k B T s D hD
  have hlocal : ∀ z t, Q.auxiliary.Adj z t →
      Q.mass z ≤ (2 ^ k) * Q.mass t :=
    S.preRound_auxiliary_mass_comparison τ k B T s hcompare
  have hcompare' : ∀ z t, z ∈ Q.active → t ∈ Q.active →
      ¬Disjoint (Q.support z) (Q.support t) →
        Q.mass t ≤ (2 ^ k) * Q.mass z := by
    intro z t hz ht hover
    by_cases hzt : z = t
    · subst t
      simpa only [one_mul] using Nat.mul_le_mul_right (Q.mass z)
        (Nat.one_le_two_pow : 1 ≤ 2 ^ k)
    · have hQ : Q.supportConflict.Adj t z := by
        exact ⟨Ne.symm hzt, ht, hz, by simpa only [disjoint_comm] using hover⟩
      have hOld := S.preRound_conflict_le τ k B T s hQ
      rw [S.preRound_mass τ k B T s t, S.preRound_mass τ k B T s z]
      simpa only [Nat.mul_comm] using hcompare t z hOld
  exact ryo.Planar.ExceptionalActualCenters.actual_exceptional_discard_charge
    Q hplanar r (D + K) D (2 ^ k) (2 ^ k) B N
    Nat.one_le_two_pow hgap hdegree hconf hlocal hcompare'

end ryo.Planar.BagState
end Unit92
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

end ryo.Planar.IndependentWitness
end Unit103
section Unit104
-- ryo.StableScaleCount
namespace ryo.StableScaleCount
open scoped Classical

/-- A growing chain of finite sets can strictly increase no more often
than the size of its final set. -/
theorem strict_growth_count {Y : Type*} [DecidableEq Y]
    (F : ℕ → Finset Y) (hmono : ∀ i, F i ⊆ F (i + 1)) (J : ℕ) :
    ((Finset.range J).filter (fun i => F i ≠ F (i + 1))).card ≤ (F J).card := by
  induction J with
  | zero => simp
  | succ J ih =>
      by_cases heq : F J = F (J + 1)
      · rw [Finset.range_add_one, Finset.filter_insert]
        simp [heq] at *
        exact ih
      · have hlt : (F J).card < (F (J + 1)).card := by
          exact Finset.card_lt_card
            (Finset.ssubset_iff_subset_ne.mpr ⟨hmono J, heq⟩)
        have hcount :
            ((Finset.range (J + 1)).filter
              (fun i => F i ≠ F (i + 1))).card =
              ((Finset.range J).filter (fun i => F i ≠ F (i + 1))).card + 1 := by
          rw [Finset.range_add_one, Finset.filter_insert]
          simp [heq]
        rw [hcount]
        omega

/-- Weighted mass of all unstable centers summed over the sampled scales.
Dividing by the number of scales gives the expected discarded mass. -/
theorem weighted_strict_growth_count {X Y : Type*} [DecidableEq Y]
    (centers : Finset X) (F : X → ℕ → Finset Y)
    (hmono : ∀ x ∈ centers, ∀ i, F x i ⊆ F x (i + 1))
    (mass : X → ℕ) (J Z : ℕ)
    (hZ : ∀ x ∈ centers, (F x J).card ≤ Z) :
    (∑ i ∈ Finset.range J, ∑ x ∈ centers,
      if F x i ≠ F x (i + 1) then mass x else 0) ≤
      Z * ∑ x ∈ centers, mass x := by
  classical
  rw [Finset.sum_comm]
  calc
    (∑ x ∈ centers, ∑ i ∈ Finset.range J,
      if F x i ≠ F x (i + 1) then mass x else 0) ≤
        ∑ x ∈ centers, Z * mass x := by
          apply Finset.sum_le_sum
          intro x hx
          have hcount := (strict_growth_count (F x) (hmono x hx) J).trans (hZ x hx)
          have hsum : (∑ i ∈ Finset.range J,
              if F x i ≠ F x (i + 1) then mass x else 0) =
              ((Finset.range J).filter
                (fun i => F x i ≠ F x (i + 1))).card * mass x := by
            simp [Finset.sum_ite]
          rw [hsum]
          exact Nat.mul_le_mul_right (mass x) hcount
    _ = Z * ∑ x ∈ centers, mass x := by rw [Finset.mul_sum]

open ryo.StableTargets

theorem targetsAt_mono {W Y : Type*} [Fintype Y]
    (A : SimpleGraph W) (T : W → Y → Prop) (r s : ℕ) (x : W)
    (hrs : r ≤ s) : targetsAt A T r x ⊆ targetsAt A T s x := by
  classical
  intro y hy
  simp only [targetsAt, Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
  obtain ⟨z, hxz, hT⟩ := hy
  exact ⟨z, within_mono hxz hrs, hT⟩

/-- The weighted version for all retained centers. One uniformly selected
geometric scale has average unstable mass at most `Z/J` of total mass. -/
theorem weighted_unstable_scales {W Y : Type*} [Fintype Y]
    (A : SimpleGraph W) (T : W → Y → Prop)
    (centers : Finset W) (mass : W → ℕ) (J Z : ℕ)
    (hZ : ∀ x ∈ centers, (targetsAt A T (5 ^ J) x).card ≤ Z) :
    (∑ i ∈ Finset.range J, ∑ x ∈ centers,
      if targetsAt A T (5 ^ i) x ≠
          targetsAt A T (5 ^ (i + 1)) x then mass x else 0) ≤
      Z * ∑ x ∈ centers, mass x := by
  classical
  apply weighted_strict_growth_count centers
    (fun x i => targetsAt A T (5 ^ i) x)
  · intro x hx i
    apply targetsAt_mono
    rw [pow_succ]
    omega
  · exact hZ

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

/-- The actual exceptional discard supplies the target-size premise of the
weighted instability count in the original pre-discard snapshot. -/
theorem survivor_weighted_unstable_scales {n : ℕ}
    {G : SimpleGraph (Fin n)} (Q : State G) (J A B D : ℕ)
    (hA : 1 ≤ A)
    (hD : ∀ x, Q.supportConflict.degree x ≤ D)
    (hlocal : ∀ z t, Q.auxiliary.Adj z t → Q.mass z ≤ A * Q.mass t)
    (hheavy : ∀ z y, upward Q z y → B * Q.mass z ≤ Q.mass y) :
    let P := Q.discard ((Finset.range (scaleCount Q)).biUnion
      (centers Q (5 ^ J) A B))
    (∑ i ∈ Finset.range J, ∑ x ∈ P.active,
      if ryo.StableScaleCount.targetsAt Q.auxiliary (upward Q) (5 ^ i) x ≠
        ryo.StableScaleCount.targetsAt Q.auxiliary (upward Q) (5 ^ (i + 1)) x
      then Q.mass x else 0) ≤
      (3 * (D + 1)) * ∑ x ∈ P.active, Q.mass x := by
  let P := Q.discard ((Finset.range (scaleCount Q)).biUnion
    (centers Q (5 ^ J) A B))
  convert ryo.StableScaleCount.weighted_unstable_scales
    Q.auxiliary (upward Q) P.active Q.mass J (3 * (D + 1))
    (by
      intro x hx
      exact survivor_target_card_le Q J A B D hA hD hlocal hheavy x hx) using 1
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro x hx
  by_cases h : ryo.StableScaleCount.targetsAt Q.auxiliary (upward Q) (5 ^ i) x ≠
    ryo.StableScaleCount.targetsAt Q.auxiliary (upward Q) (5 ^ (i + 1)) x <;> simp [h]

end ryo.Planar.ExceptionalActualCenters
end Unit106
section Unit107
-- ryo.BagUnstableDiscard
open SimpleGraph Finset
open scoped Classical BigOperators
namespace ryo.Planar.ExceptionalActualCenters

open ryo.Planar.BagState

/-- Pay the actual fifth-stage edge-and-isolate losses over all candidate
radii with the same finite unstable-mass count. -/
theorem actual_unstable_discard_sum_le {n : ℕ}
    {G : SimpleGraph (Fin n)} (Q : State G) (J A B D : ℕ)
    (hA : 1 ≤ A)
    (hD : ∀ x, Q.supportConflict.degree x ≤ D)
    (hlocal : ∀ z t, Q.auxiliary.Adj z t → Q.mass z ≤ A * Q.mass t)
    (hheavy : ∀ z y, upward Q z y → B * Q.mass z ≤ Q.mass y) :
    let P := Q.discard ((Finset.range (scaleCount Q)).biUnion
      (centers Q (5 ^ J) A B))
    (∑ i ∈ Finset.range J,
      ((P.H.edgeFinset \ (P.discard (unstableCenters Q P i)).H.edgeFinset).card +
        ((P.active ∩ unstableCenters Q P i).biUnion P.bag).card)) ≤
      (3 * (D + 1)) * ∑ x ∈ P.active, Q.mass x := by
  let P := Q.discard ((Finset.range (scaleCount Q)).biUnion
    (centers Q (5 ^ J) A B))
  have hcost (i : ℕ) :
      (P.H.edgeFinset \ (P.discard (unstableCenters Q P i)).H.edgeFinset).card +
        ((P.active ∩ unstableCenters Q P i).biUnion P.bag).card ≤
      ∑ x ∈ unstableCenters Q P i, Q.mass x := by
    have h := P.discard_cost_le_mass (unstableCenters Q P i)
    have hsub : unstableCenters Q P i ⊆ P.active := Finset.filter_subset _ _
    rw [Finset.inter_eq_right.mpr hsub] at h ⊢
    simpa only [P, State.discard_mass] using h
  have hsum : (∑ i ∈ Finset.range J,
      ((P.H.edgeFinset \ (P.discard (unstableCenters Q P i)).H.edgeFinset).card +
        ((P.active ∩ unstableCenters Q P i).biUnion P.bag).card)) ≤
      ∑ i ∈ Finset.range J, ∑ x ∈ unstableCenters Q P i, Q.mass x := by
    apply Finset.sum_le_sum
    intro i hi
    exact hcost i
  have hweighted := survivor_weighted_unstable_scales
    Q J A B D hA hD hlocal hheavy
  have hmass : (∑ i ∈ Finset.range J,
      ∑ x ∈ unstableCenters Q P i, Q.mass x) ≤
      (3 * (D + 1)) * ∑ x ∈ P.active, Q.mass x := by
    convert hweighted using 1
    · apply Finset.sum_congr rfl
      intro i hi
      simp only [unstableCenters, Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro x hx
      by_cases h : ryo.StableScaleCount.targetsAt Q.auxiliary (upward Q) (5 ^ i) x ≠
        ryo.StableScaleCount.targetsAt Q.auxiliary (upward Q) (5 ^ (i + 1)) x <;> simp [h]
  exact hsum.trans hmass

/-- One uniformly selected geometric radius pays at most one `ρW` budget
for the fifth, actual discard stage. -/
theorem average_actual_unstable_discard_cost {n : ℕ}
    {G : SimpleGraph (Fin n)} (Q : State G) (J A B D : ℕ)
    (hJ : 0 < J) (ρ : ℝ)
    (hJρ : ((3 * (D + 1) : ℕ) : ℝ) ≤ ρ * J)
    (hA : 1 ≤ A)
    (hD : ∀ x, Q.supportConflict.degree x ≤ D)
    (hlocal : ∀ z t, Q.auxiliary.Adj z t → Q.mass z ≤ A * Q.mass t)
    (hheavy : ∀ z y, upward Q z y → B * Q.mass z ≤ Q.mass y) :
    let P := Q.discard ((Finset.range (scaleCount Q)).biUnion
      (centers Q (5 ^ J) A B))
    (∑ i ∈ Finset.range J,
      (((P.H.edgeFinset \ (P.discard (unstableCenters Q P i)).H.edgeFinset).card +
        ((P.active ∩ unstableCenters Q P i).biUnion P.bag).card : ℕ) : ℝ)) / J ≤
      ρ * ∑ x ∈ Q.active, (Q.mass x : ℝ) := by
  let P := Q.discard ((Finset.range (scaleCount Q)).biUnion
    (centers Q (5 ^ J) A B))
  have hcost := actual_unstable_discard_sum_le Q J A B D hA hD hlocal hheavy
  change (∑ i ∈ Finset.range J,
    ((P.H.edgeFinset \ (P.discard (unstableCenters Q P i)).H.edgeFinset).card +
      ((P.active ∩ unstableCenters Q P i).biUnion P.bag).card)) ≤
    (3 * (D + 1)) * ∑ x ∈ P.active, Q.mass x at hcost
  have hcostR : (∑ i ∈ Finset.range J,
      (((P.H.edgeFinset \ (P.discard (unstableCenters Q P i)).H.edgeFinset).card +
        ((P.active ∩ unstableCenters Q P i).biUnion P.bag).card : ℕ) : ℝ)) ≤
      ((3 * (D + 1) : ℕ) : ℝ) *
        ∑ x ∈ P.active, (Q.mass x : ℝ) := by
    exact_mod_cast hcost
  have hmassnonneg : 0 ≤ ∑ x ∈ P.active, (Q.mass x : ℝ) := by positivity
  have hbudget : ((3 * (D + 1) : ℕ) : ℝ) *
      (∑ x ∈ P.active, (Q.mass x : ℝ)) ≤
      (ρ * J) * ∑ x ∈ P.active, (Q.mass x : ℝ) :=
    mul_le_mul_of_nonneg_right hJρ hmassnonneg
  have hJpos : (0 : ℝ) < J := by exact_mod_cast hJ
  have hρ : 0 ≤ ρ := by nlinarith [hJρ]
  have hsub : P.active ⊆ Q.active := Finset.sdiff_subset
  have hW : (∑ x ∈ P.active, (Q.mass x : ℝ)) ≤
      ∑ x ∈ Q.active, (Q.mass x : ℝ) := by
    apply Finset.sum_le_sum_of_subset_of_nonneg hsub
    intro x hx hn
    exact Nat.cast_nonneg _
  have hdiv : (∑ i ∈ Finset.range J,
      (((P.H.edgeFinset \ (P.discard (unstableCenters Q P i)).H.edgeFinset).card +
        ((P.active ∩ unstableCenters Q P i).biUnion P.bag).card : ℕ) : ℝ)) / J ≤
      ρ * ∑ x ∈ P.active, (Q.mass x : ℝ) := by
    apply (div_le_iff₀ hJpos).2
    nlinarith [hcostR, hbudget]
  exact hdiv.trans (mul_le_mul_of_nonneg_left hW hρ)

/-- Instantiate the fifth actual discard charge immediately after a
concrete pre-round and its exceptional discard. -/
theorem preRound_average_unstable_discard_cost {n : ℕ}
    {G : SimpleGraph (Fin n)} (S : State G)
    (τ : ℝ) (k B T : ℕ) (s : Fin T) (D J : ℕ)
    (hJ : 0 < J) (ρ : ℝ)
    (hJρ : ((3 * (D + 1) : ℕ) : ℝ) ≤ ρ * J)
    (hD : ∀ x, S.supportConflict.degree x ≤ D)
    (hcompare : ∀ x y, S.supportConflict.Adj x y →
      S.mass x ≤ S.mass y * 2 ^ k) :
    let Q := S.preRound τ k B T s
    let P := Q.discard ((Finset.range (scaleCount Q)).biUnion
      (centers Q (5 ^ J) (2 ^ k) B))
    (∑ i ∈ Finset.range J,
      (((P.H.edgeFinset \ (P.discard (unstableCenters Q P i)).H.edgeFinset).card +
        ((P.active ∩ unstableCenters Q P i).biUnion P.bag).card : ℕ) : ℝ)) / J ≤
      ρ * ∑ x ∈ S.active, (S.mass x : ℝ) := by
  let Q := S.preRound τ k B T s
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
  have hcost := average_actual_unstable_discard_cost Q J (2 ^ k) B D
    hJ ρ hJρ Nat.one_le_two_pow
    (S.preRound_conflict_degree_le τ k B T s D hD) hlocal hheavy
  have hsub : Q.active ⊆ S.active := by
    intro x hx
    exact (Finset.mem_sdiff.mp hx).1
  have hW : (∑ x ∈ Q.active, (Q.mass x : ℝ)) ≤
      ∑ x ∈ S.active, (S.mass x : ℝ) := by
    rw [show (∑ x ∈ Q.active, (Q.mass x : ℝ)) =
      ∑ x ∈ Q.active, (S.mass x : ℝ) from by
        apply Finset.sum_congr rfl
        intro x hx
        rw [S.preRound_mass]]
    apply Finset.sum_le_sum_of_subset_of_nonneg hsub
    intro x hx hn
    exact Nat.cast_nonneg _
  have hJreal : (0 : ℝ) < J := by exact_mod_cast hJ
  have hZpos : (0 : ℝ) < ((3 * (D + 1) : ℕ) : ℝ) := by positivity
  have hρ : 0 ≤ ρ := by nlinarith [hJρ]
  exact hcost.trans (mul_le_mul_of_nonneg_left hW hρ)

end ryo.Planar.ExceptionalActualCenters
end Unit107
section Unit127
-- ryo.CorridorDiameter
open SimpleGraph
namespace ryo.CorridorDiameter

variable {W V : Type*}

/-- Lift a bounded walk inside one support to a larger induced subgraph. -/
theorem lift_support_route (G : SimpleGraph V) (s C : Set V)
    (hsub : s ⊆ C) (L : ℕ)
    (hdiam : ∀ u v : s, ∃ p : (G.induce s).Walk u v, p.length ≤ L)
    (u v : C) (hu : u.1 ∈ s) (hv : v.1 ∈ s) :
    ∃ p : (G.induce C).Walk u v, p.length ≤ L := by
  obtain ⟨p, hp⟩ := hdiam ⟨u.1, hu⟩ ⟨v.1, hv⟩
  let q := p.map (G.induceHomOfLE hsub).toHom
  have hq : q.length ≤ L := by
    calc q.length = p.length := SimpleGraph.Walk.length_map _ p
      _ ≤ L := hp
  exact ⟨q, hq⟩

/-- Realization of an auxiliary edge as a zero- or one-step connection. -/
theorem realized_connector (A : SimpleGraph W) (G : SimpleGraph V)
    (support : W → Set V) (hreal : ryo.CorridorConnected.EdgeRealized A G support)
    {x z : W} (hxz : A.Adj x z) :
    ∃ a ∈ support x, ∃ b ∈ support z, a = b ∨ G.Adj a b := by
  rcases hreal x z hxz with h | ⟨a, ha, b, hb, hab⟩
  · obtain ⟨a, ha, hb⟩ := h
    exact ⟨a, ha, a, hb, Or.inl rfl⟩
  · exact ⟨a, ha, b, hb, Or.inr hab⟩

/-- A bounded auxiliary walk gives a quantitatively short original walk
inside the union of the supports it visits. -/
theorem walkPatch_route (A : SimpleGraph W) (G : SimpleGraph V)
    (support : W → Set V) (active : W → Prop) (L : ℕ)
    (hdiam : ∀ z, active z → ∀ u v : support z,
      ∃ p : (G.induce (support z)).Walk u v, p.length ≤ L)
    (hclosed : ∀ z z', A.Adj z z' → active z')
    (hreal : ryo.CorridorConnected.EdgeRealized A G support)
    {x y : W} (p : A.Walk x y) (hx : active x)
    (u v : V) (hu : u ∈ support x) (hv : v ∈ support y) :
    ∃ q : (G.induce (ryo.CorridorConnected.walkPatch A support p)).Walk
      ⟨u, ryo.CorridorConnected.support_start_subset A support p hu⟩
      ⟨v, ryo.CorridorConnected.support_end_subset A support p hv⟩,
      q.length ≤ (p.length + 1) * (L + 1) := by
  induction p generalizing u v with
  | nil =>
      obtain ⟨q, hq⟩ := hdiam _ hx ⟨u, hu⟩ ⟨v, hv⟩
      have hbound : q.length ≤ (0 + 1) * (L + 1) := by omega
      exact ⟨q, hbound⟩
  | @cons x z y hxz p ih =>
      obtain ⟨a, ha, b, hb, hab⟩ := realized_connector A G support hreal hxz
      let C := ryo.CorridorConnected.walkPatch A support (.cons hxz p)
      let D := ryo.CorridorConnected.walkPatch A support p
      let up : C := ⟨u, Or.inl hu⟩
      let ap : C := ⟨a, Or.inl ha⟩
      let inc := G.induceHomOfLE (show D ⊆ C from fun w hw => Or.inr hw)
      let bp : C := inc ⟨b, ryo.CorridorConnected.support_start_subset A support p hb⟩
      let vp : C := inc ⟨v, ryo.CorridorConnected.support_end_subset A support p hv⟩
      obtain ⟨q₁, hq₁⟩ := lift_support_route G (support x) C
        (by intro w hw; exact Or.inl hw) L (hdiam x hx) up ap hu ha
      obtain ⟨q₂, hq₂⟩ := ih (hclosed x z hxz) b v hb hv
      let q₂' : (G.induce C).Walk bp vp := q₂.map inc.toHom
      have hq₂' : q₂'.length ≤ (p.length + 1) * (L + 1) := by
        calc q₂'.length = q₂.length := SimpleGraph.Walk.length_map _ q₂
          _ ≤ _ := hq₂
      have hedge : ∃ e : (G.induce C).Walk ap bp, e.length ≤ 1 := by
        rcases hab with heq | hadj
        · subst b
          have he : ap = bp := Subtype.ext rfl
          cases he
          refine ⟨.nil, ?_⟩
          change (0 : ℕ) ≤ 1
          omega
        · have hAdj : (G.induce C).Adj ap bp := by
            change G.Adj a b
            exact hadj
          exact ⟨.cons hAdj .nil, by simp⟩
      obtain ⟨e, he⟩ := hedge
      have hq₂'' : q₂'.length ≤ p.length * (L + 1) + (L + 1) := by
        simpa only [Nat.add_mul, one_mul] using hq₂'
      change ∃ q : (G.induce C).Walk up vp,
        q.length ≤ ((SimpleGraph.Walk.cons hxz p).length + 1) * (L + 1)
      refine ⟨(q₁.append e).append q₂', ?_⟩
      simp only [SimpleGraph.Walk.length_append]
      simp only [SimpleGraph.Walk.length_cons, Nat.add_mul, one_mul]
      omega

/-- A uniform intrinsic diameter bound for the whole auxiliary-ball support
union. The bound is coarse but depends only on the auxiliary radius and the
old intrinsic support diameter, never on the graph order. -/
theorem supportBall_diameter (A : SimpleGraph W) (G : SimpleGraph V)
    (support : W → Set V) (active : W → Prop) (L : ℕ)
    (hdiam : ∀ z, active z → ∀ u v : support z,
      ∃ p : (G.induce (support z)).Walk u v, p.length ≤ L)
    (hclosed : ∀ z z', A.Adj z z' → active z')
    (hreal : ryo.CorridorConnected.EdgeRealized A G support)
    (r : ℕ) (x : W) (hx : active x)
    (hcenter : (support x).Nonempty) :
    ∀ u v : ryo.StableTargets.supportBall A support r x,
      (G.induce (ryo.StableTargets.supportBall A support r x)).dist u v ≤
        2 * ((r + 1) * (L + 1)) := by
  let C := ryo.StableTargets.supportBall A support r x
  obtain ⟨c, hc⟩ := hcenter
  let pivot : C := ⟨c, ⟨x, ryo.StableTargets.within_mono
    (ryo.StableTargets.within_refl A x) (Nat.zero_le r), hc⟩⟩
  have hroute (v : C) :
      ∃ q : (G.induce C).Walk pivot v,
        q.length ≤ (r + 1) * (L + 1) := by
    obtain ⟨z, ⟨p, hp⟩, hvz⟩ := v.2
    obtain ⟨q, hq⟩ := walkPatch_route A G support active L
      hdiam hclosed hreal p hx c v.1 hc hvz
    have hsub : ryo.CorridorConnected.walkPatch A support p ⊆ C := by
      intro w hw
      obtain ⟨z', hwalk, hwz⟩ :=
        ryo.CorridorConnected.walkPatch_subset_supportBall A support p hw
      exact ⟨z', ryo.StableTargets.within_mono hwalk hp, hwz⟩
    let q' := q.map (G.induceHomOfLE hsub).toHom
    have hbound : q'.length ≤ (r + 1) * (L + 1) := by
      calc q'.length = q.length := SimpleGraph.Walk.length_map _ q
        _ ≤ (p.length + 1) * (L + 1) := hq
        _ ≤ (r + 1) * (L + 1) := by
          exact Nat.mul_le_mul_right (L + 1) (by omega)
    exact ⟨q', hbound⟩
  intro u v
  obtain ⟨p, hp⟩ := hroute u
  obtain ⟨q, hq⟩ := hroute v
  let hwalk : (G.induce C).Walk u v := p.reverse.append q
  have hlen : hwalk.length ≤ 2 * ((r + 1) * (L + 1)) := by
    simpa only [hwalk, SimpleGraph.Walk.length_append,
      SimpleGraph.Walk.length_reverse, two_mul] using Nat.add_le_add hp hq
  exact (SimpleGraph.dist_le hwalk).trans hlen

end ryo.CorridorDiameter

namespace ryo.Planar.BagState

/-- In a real bag state, bounded old support diameters give an order-free
intrinsic diameter bound for every active auxiliary corridor. -/
theorem State.auxiliary_corridor_diameter {n : ℕ}
    {G : SimpleGraph (Fin n)} (S : State G) (L r : ℕ)
    (hdiam : ∀ z ∈ S.active, ∀ u v : (S.support z : Set (Fin n)),
      ∃ p : (G.induce (S.support z : Set (Fin n))).Walk u v,
        p.length ≤ L)
    (x : Fin n) (hx : x ∈ S.active) :
    ∀ u v : ((ryo.StableCorridors.corridor S.auxiliary S.support r x :
      Finset (Fin n)) : Set (Fin n)),
      (G.induce ((ryo.StableCorridors.corridor S.auxiliary S.support r x :
        Finset (Fin n)) : Set (Fin n))).dist u v ≤
        2 * ((r + 1) * (L + 1)) := by
  have hset : ((ryo.StableCorridors.corridor S.auxiliary S.support r x :
      Finset (Fin n)) : Set (Fin n)) =
      ryo.StableTargets.supportBall S.auxiliary
        (fun z => (S.support z : Set (Fin n))) r x := by
    ext v
    exact ryo.StableCorridors.mem_corridor_iff _ _ _ _ _
  rw [hset]
  obtain ⟨⟨v, hv⟩⟩ := (S.connected x hx).nonempty
  exact ryo.CorridorDiameter.supportBall_diameter S.auxiliary G
    (fun z => (S.support z : Set (Fin n))) (fun z => z ∈ S.active) L
    (fun z hz => hdiam z hz)
    (fun z z' h => (S.auxiliary_adj_active h).2)
    S.auxiliary_edge_realized r x hx ⟨v, hv⟩

end ryo.Planar.BagState
end Unit127
section Unit156
-- ryo.SupportAbsorption
namespace ryo.Planar.SupportAbsorption

open SimpleGraph
open scoped Classical

variable {I J V : Type*} [Nonempty I] [Nonempty J]

def carrier (S : I → Set V) (T : J → Set V) : Set V :=
  {v | (∃ i, v ∈ S i) ∨ (∃ j, v ∈ T j)}

private theorem source_subset_universe (S : I → Set V) (T : J → Set V) (i : I) :
    S i ⊆ carrier S T := by
  intro v hv
  exact Or.inl ⟨i,hv⟩

private theorem target_subset_universe (S : I → Set V) (T : J → Set V) (j : J) :
    T j ⊆ carrier S T := by
  intro v hv
  exact Or.inr ⟨j,hv⟩

private theorem source_lift (G : SimpleGraph V) (S : I → Set V) (T : J → Set V)
    (a : ℕ)
    (hdiam : ∀ i (x y : S i), ∃ p : (G.induce (S i)).Walk x y, p.length ≤ a)
    (i : I) (x y : carrier S T) (hx : x.1 ∈ S i) (hy : y.1 ∈ S i) :
    ∃ p : (G.induce (carrier S T)).Walk x y, p.length ≤ a := by
  obtain ⟨p, hp⟩ := hdiam i ⟨x.1,hx⟩ ⟨y.1,hy⟩
  let q := p.map (G.induceHomOfLE (source_subset_universe S T i)).toHom
  have hq : q.length ≤ a := by simpa only [q, SimpleGraph.Walk.length_map] using hp
  exact ⟨q,hq⟩

private theorem target_lift (G : SimpleGraph V) (S : I → Set V) (T : J → Set V)
    (b : ℕ)
    (hdiam : ∀ j (x y : T j), ∃ p : (G.induce (T j)).Walk x y, p.length ≤ b)
    (j : J) (x y : carrier S T) (hx : x.1 ∈ T j) (hy : y.1 ∈ T j) :
    ∃ p : (G.induce (carrier S T)).Walk x y, p.length ≤ b := by
  obtain ⟨p, hp⟩ := hdiam j ⟨x.1,hx⟩ ⟨y.1,hy⟩
  let q := p.map (G.induceHomOfLE (target_subset_universe S T j)).toHom
  have hq : q.length ≤ b := by simpa only [q, SimpleGraph.Walk.length_map] using hp
  exact ⟨q,hq⟩

private theorem cross_lift (G : SimpleGraph V) (S : I → Set V) (T : J → Set V)
    (a b : ℕ)
    (hsource : ∀ i (x y : S i), ∃ p : (G.induce (S i)).Walk x y, p.length ≤ a)
    (htarget : ∀ j (x y : T j), ∃ p : (G.induce (T j)).Walk x y, p.length ≤ b)
    (hlink : ∀ i j, ∃ s ∈ S i, ∃ t ∈ T j, G.Adj s t)
    (i : I) (j : J) (x y : carrier S T)
    (hx : x.1 ∈ S i) (hy : y.1 ∈ T j) :
    ∃ p : (G.induce (carrier S T)).Walk x y, p.length ≤ a + b + 1 := by
  obtain ⟨s, hs, t, ht, hst⟩ := hlink i j
  let ss : carrier S T := ⟨s, Or.inl ⟨i, hs⟩⟩
  let tt : carrier S T := ⟨t, Or.inr ⟨j, ht⟩⟩
  obtain ⟨p, hp⟩ := source_lift G S T a hsource i x ss hx hs
  obtain ⟨q, hq⟩ := target_lift G S T b htarget j tt y ht hy
  have hst' : (G.induce (carrier S T)).Adj ss tt := by
    change G.Adj s t
    exact hst
  let edge : (G.induce (carrier S T)).Walk ss tt :=
    .cons hst' .nil
  refine ⟨(p.append edge).append q, ?_⟩
  simp only [SimpleGraph.Walk.length_append, edge, SimpleGraph.Walk.length_cons,
    SimpleGraph.Walk.length_nil]
  omega

/-- Complete source-target incidence forces a uniformly small connected union. -/
theorem simultaneous_absorption_diameter (G : SimpleGraph V)
    (S : I → Set V) (T : J → Set V) (a b : ℕ)
    (hsource : ∀ i (x y : S i), ∃ p : (G.induce (S i)).Walk x y, p.length ≤ a)
    (htarget : ∀ j (x y : T j), ∃ p : (G.induce (T j)).Walk x y, p.length ≤ b)
    (hlink : ∀ i j, ∃ s ∈ S i, ∃ t ∈ T j, G.Adj s t) :
    (G.induce (carrier S T)).Connected ∧
      ∀ x y : carrier S T, (G.induce (carrier S T)).dist x y ≤
        2 * (a + b + 1) := by
  let i₀ : I := Classical.choice inferInstance
  let j₀ : J := Classical.choice inferInstance
  obtain ⟨s₀, hs₀, t₀, ht₀, _⟩ := hlink i₀ j₀
  let sourceHub : carrier S T := ⟨s₀, Or.inl ⟨i₀, hs₀⟩⟩
  let targetHub : carrier S T := ⟨t₀, Or.inr ⟨j₀, ht₀⟩⟩
  have hpath (x y : carrier S T) :
      ∃ p : (G.induce (carrier S T)).Walk x y,
        p.length ≤ 2 * (a + b + 1) := by
    rcases x.2 with ⟨i, hxi⟩ | ⟨j, hxj⟩
    · rcases y.2 with ⟨i', hyi⟩ | ⟨j', hyj⟩
      · obtain ⟨p, hp⟩ := cross_lift G S T a b hsource htarget hlink
          i j₀ x targetHub hxi ht₀
        obtain ⟨q, hq⟩ := cross_lift G S T a b hsource htarget hlink
          i' j₀ y targetHub hyi ht₀
        refine ⟨p.append q.reverse, ?_⟩
        simp only [SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_reverse]
        omega
      · obtain ⟨p, hp⟩ := cross_lift G S T a b hsource htarget hlink
          i j' x y hxi hyj
        exact ⟨p, by omega⟩
    · rcases y.2 with ⟨i', hyi⟩ | ⟨j', hyj⟩
      · obtain ⟨p, hp⟩ := cross_lift G S T a b hsource htarget hlink
          i' j y x hyi hxj
        exact ⟨p.reverse, by simpa only [SimpleGraph.Walk.length_reverse] using
          (le_trans hp (by omega : a + b + 1 ≤ 2 * (a + b + 1)))⟩
      · obtain ⟨p, hp⟩ := cross_lift G S T a b hsource htarget hlink
          i₀ j sourceHub x hs₀ hxj
        obtain ⟨q, hq⟩ := cross_lift G S T a b hsource htarget hlink
          i₀ j' sourceHub y hs₀ hyj
        refine ⟨p.reverse.append q, ?_⟩
        simp only [SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_reverse]
        omega
  constructor
  · letI : Nonempty (carrier S T) := ⟨sourceHub⟩
    constructor
    intro x y
    obtain ⟨p, _⟩ := hpath x y
    exact p.reachable
  · intro x y
    obtain ⟨p, hp⟩ := hpath x y
    exact (SimpleGraph.dist_le p).trans hp

end ryo.Planar.SupportAbsorption
end Unit156
section Unit157
-- ryo.CorridorGroupDiameter
open SimpleGraph
open scoped Classical BigOperators
namespace ryo.Planar.BagState

/-- Complete old quotient reachability of the selected targets gives a
group-support diameter bound independent of the number of source bags.
The bound uses the old support diameter and the fixed auxiliary radius. -/
theorem State.group_corridors_diameter {n : ℕ}
    {G : SimpleGraph (Fin n)} (S : State G) (L r : ℕ)
    (centers targets : Finset (Fin n))
    (hc : centers.Nonempty) (ht : targets.Nonempty)
    (hca : centers ⊆ S.active) (hta : targets ⊆ S.active)
    (hdiam : ∀ z ∈ S.active, ∀ u v : (S.support z : Set (Fin n)),
      ∃ p : (G.induce (S.support z : Set (Fin n))).Walk u v,
        p.length ≤ L)
    (hreach : ∀ x ∈ centers, ∀ y ∈ targets,
      y ∈ ryo.StableTargets.targets S.auxiliary
        (fun z t => (quotient S.H S.active S.bag).Adj z t) r x) :
    ∀ u v : (((centers.biUnion
      (ryo.StableCorridors.corridor S.auxiliary S.support r)) ∪
      targets.biUnion S.support : Finset (Fin n)) : Set (Fin n)),
      (G.induce (((centers.biUnion
        (ryo.StableCorridors.corridor S.auxiliary S.support r)) ∪
        targets.biUnion S.support : Finset (Fin n)) : Set (Fin n))).dist u v ≤
          2 * (2 * ((r + 1) * (L + 1)) + L + 1) := by
  classical
  let C := ryo.StableCorridors.corridor S.auxiliary S.support r
  let T := S.support
  let U := centers.biUnion C ∪ targets.biUnion T
  obtain ⟨x₀, hx₀⟩ := hc
  obtain ⟨y₀, hy₀⟩ := ht
  letI : Nonempty (↑centers) := ⟨⟨x₀, hx₀⟩⟩
  letI : Nonempty (↑targets) := ⟨⟨y₀, hy₀⟩⟩
  have hsource : ∀ i : ↑centers, ∀ u v : (C i.1 : Set (Fin n)),
      ∃ p : (G.induce (C i.1 : Set (Fin n))).Walk u v,
        p.length ≤ 2 * ((r + 1) * (L + 1)) := by
    intro i u v
    have hi := hca i.2
    have hcconn := S.auxiliary_corridor_connected r i.1 hi
    obtain ⟨p, hp⟩ := hcconn.exists_walk_length_eq_dist u v
    exact ⟨p, hp ▸ S.auxiliary_corridor_diameter L r hdiam i.1 hi u v⟩
  have htarget : ∀ j : ↑targets, ∀ u v : (T j.1 : Set (Fin n)),
      ∃ p : (G.induce (T j.1 : Set (Fin n))).Walk u v,
        p.length ≤ L := by
    intro j u v
    exact hdiam j.1 (hta j.2) u v
  have hbridge : ∀ i : ↑centers, ∀ j : ↑targets,
      ∃ u ∈ C i.1, ∃ v ∈ T j.1, G.Adj u v := by
    intro i j
    exact S.corridor_quotient_bridge r i.1 j.1 (hreach i.1 i.2 j.1 j.2)
  have hresult := ryo.Planar.SupportAbsorption.simultaneous_absorption_diameter
    G (fun i : ↑centers => (C i.1 : Set (Fin n)))
      (fun j : ↑targets => (T j.1 : Set (Fin n)))
      (2 * ((r + 1) * (L + 1))) L hsource htarget hbridge
  have hset : ryo.Planar.SupportAbsorption.carrier
      (fun i : ↑centers => (C i.1 : Set (Fin n)))
      (fun j : ↑targets => (T j.1 : Set (Fin n))) =
      (U : Set (Fin n)) := by
    ext v
    simp [ryo.Planar.SupportAbsorption.carrier, U]
  rw [hset] at hresult
  exact hresult.2

end ryo.Planar.BagState
end Unit157
section Unit158
-- ryo.TargetPhysicalDiameter
open Finset SimpleGraph
open scoped Classical
namespace ryo.Planar.TargetChoice

open ryo.Planar.BagState
open ryo.Planar.ChoiceFamily
open ryo.TargetOverlapCount

/-- The exact physical merge equations turn a bound on old support diameter
into an order-independent bound on every new support. -/
theorem sixthPhysicalOutput_support_diameter {n : ℕ}
    {G : SimpleGraph (Fin n)} (old live M : State G)
    (R : Finset (Fin n)) (choice : Fin n → Finset (Fin n))
    (r L : ℕ)
    (hphysical : SixthPhysicalOutput live M R choice
      (fun x => (insert x (others R choice x)).biUnion
        (ryo.StableCorridors.corridor old.auxiliary old.support r)))
    (hsupport : live.support = old.support)
    (hLive : live.active ⊆ old.active)
    (hR : R ⊆ live.active)
    (hNonempty : ∀ x ∈ R, (choice x).Nonempty)
    (hTargetActive : ∀ x ∈ R, ∀ y ∈ choice x, y ∈ old.active)
    (hReach : ∀ x ∈ R, ∀ y ∈ choice x,
      y ∈ ryo.StableTargets.targets old.auxiliary
        (fun z t => (quotient old.H old.active old.bag).Adj z t) r x)
    (hdiam : ∀ z ∈ old.active,
      ∀ u v : (old.support z : Set (Fin n)),
        ∃ p : (G.induce (old.support z : Set (Fin n))).Walk u v,
          p.length ≤ L) :
    ∀ z ∈ M.active, ∀ u v : (M.support z : Set (Fin n)),
      (G.induce (M.support z : Set (Fin n))).dist u v ≤
        max L (2 * (2 * ((r + 1) * (L + 1)) + L + 1)) := by
  classical
  let I := indices R choice
  let U := others R choice
  have hcarrier := (indexed_fibers R choice).2.1
  intro z hz
  have hzpart : z ∈ I ∨ z ∈ live.active \ R := by
    rw [hphysical.1] at hz
    exact Finset.mem_union.mp hz
  rcases hzpart with hzI | hzB
  · have hzR : z ∈ R := ((indexed_fibers R choice).1 z hzI).1
    have hcenters : insert z (U z) ⊆ old.active := by
      intro x hx
      exact hLive (hR (hcarrier z hzI x hx).1)
    have htargets : choice z ⊆ old.active :=
      fun y hy => hTargetActive z hzR y hy
    have hreach : ∀ x ∈ insert z (U z), ∀ y ∈ choice z,
        y ∈ ryo.StableTargets.targets old.auxiliary
          (fun a b => (quotient old.H old.active old.bag).Adj a b) r x := by
      intro x hx y hy
      have hcx := hcarrier z hzI x hx
      exact hReach x hcx.1 y (hcx.2.symm ▸ hy)
    have hd := old.group_corridors_diameter L r (insert z (U z))
      (choice z) ⟨z, Finset.mem_insert_self z (U z)⟩
      (hNonempty z hzR) hcenters htargets hdiam hreach
    have hs : M.support z =
        (insert z (U z)).biUnion
            (ryo.StableCorridors.corridor old.auxiliary old.support r) ∪
          (choice z).biUnion old.support := by
      rw [(hphysical.2.1 z hzI).1]
      simp only [groupSupport]
      rw [hsupport]
    rw [hs]
    intro u v
    exact (hd u v).trans (Nat.le_max_right _ _)
  · have hzOld : z ∈ old.active := hLive (Finset.mem_sdiff.mp hzB).1
    have hs : M.support z = old.support z := by
      rw [(hphysical.2.2.1 z hzB).1, hsupport]
    rw [hs]
    intro u v
    obtain ⟨p, hp⟩ := hdiam z hzOld u v
    exact (SimpleGraph.dist_le p).trans (hp.trans (Nat.le_max_left _ _))

/-- In the actual sixth-stage choice, eligibility and the highest-target rule
supply the reachability and nonemptiness assumptions needed for the physical
support diameter bound. Only the inherited old-support diameter remains an
external geometric hypothesis. -/
theorem sixthPhysicalOutput_actual_support_diameter {n : ℕ}
    {G : SimpleGraph (Fin n)} (Q Z M : State G)
    (r L : ℕ) (bin : Fin n → ℕ) (bit : ℕ → Bool)
    (ρ : ℝ) (F : ℕ)
    (hZQ : Z.active ⊆ Q.active)
    (hsupport : Z.support = Q.support)
    (hphysical :
      let R₀ := eligibleZeroSources Q Z r bin bit
      let choice := highestTargets Q r bin bit
      let small := smallSources Q R₀ choice ρ F
      let live := Z.discard small
      let R := R₀ \ small
      SixthPhysicalOutput live M R choice
        (fun x => (insert x (others R choice x)).biUnion
          (ryo.StableCorridors.corridor Q.auxiliary Q.support r)))
    (hdiam : ∀ z ∈ Q.active,
      ∀ u v : (Q.support z : Set (Fin n)),
        ∃ p : (G.induce (Q.support z : Set (Fin n))).Walk u v,
          p.length ≤ L) :
    ∀ z ∈ M.active, ∀ u v : (M.support z : Set (Fin n)),
      (G.induce (M.support z : Set (Fin n))).dist u v ≤
        max L (2 * (2 * ((r + 1) * (L + 1)) + L + 1)) := by
  classical
  let R₀ := eligibleZeroSources Q Z r bin bit
  let choice := highestTargets Q r bin bit
  let small := smallSources Q R₀ choice ρ F
  let live := Z.discard small
  let R := R₀ \ small
  have hR : R ⊆ live.active := by
    intro x hx
    exact Finset.mem_sdiff.mpr
      ⟨(Finset.mem_filter.mp (Finset.mem_sdiff.mp hx).1).1,
        (Finset.mem_sdiff.mp hx).2⟩
  have hLive : live.active ⊆ Q.active := by
    intro x hx
    exact hZQ (Finset.mem_sdiff.mp hx).1
  have hNonempty : ∀ x ∈ R, (choice x).Nonempty := by
    intro x hx
    exact (highestTargets_spec Q r bin bit x).2
      (Finset.mem_filter.mp (Finset.mem_sdiff.mp hx).1).2.2
  have hTargetActive : ∀ x ∈ R, ∀ y ∈ choice x, y ∈ Q.active := by
    intro x hx y hy
    exact (highestTargets_reachable Q r bin bit x y hy).2.2
  have hReach : ∀ x ∈ R, ∀ y ∈ choice x,
      y ∈ ryo.StableTargets.targets Q.auxiliary
        (fun z t => (quotient Q.H Q.active Q.bag).Adj z t) r x := by
    intro x hx y hy
    exact (highestTargets_reachable Q r bin bit x y hy).1
  exact sixthPhysicalOutput_support_diameter Q live M R choice r L
    hphysical (by change Z.support = Q.support; exact hsupport) hLive hR hNonempty
    hTargetActive hReach hdiam

end ryo.Planar.TargetChoice
end Unit158
section Unit159
-- ryo.TargetSelfSupport
open Finset SimpleGraph
open scoped Classical
namespace ryo.Planar.BagState

theorem SelfSupported.cutLinks {n : ℕ} {G : SimpleGraph (Fin n)}
    {S : State G} (hself : SelfSupported S)
    (K : Set (Sym2 (Fin n))) : SelfSupported (S.cutLinks K) := by
  intro z hz
  exact hself z hz

theorem SelfSupported.discard {n : ℕ} {G : SimpleGraph (Fin n)}
    {S : State G} (hself : SelfSupported S)
    (R : Finset (Fin n)) : SelfSupported (S.discard R) := by
  intro z hz
  exact hself z (Finset.mem_sdiff.mp hz).1

theorem SelfSupported.markComparable {n : ℕ} {G : SimpleGraph (Fin n)}
    {S : State G} (hself : SelfSupported S) (k : ℕ) :
    SelfSupported (S.markComparable k) := by
  intro z hz
  exact hself z hz

theorem SelfSupported.preRound {n : ℕ} {G : SimpleGraph (Fin n)}
    {S : State G} (hself : SelfSupported S)
    (threshold : ℝ) (k B T : ℕ) (shift : Fin T) :
    SelfSupported (S.preRound threshold k B T shift) := by
  unfold State.preRound
  exact (((hself.cutLinks (S.lightPairs threshold)).cutLinks
    (gapPairs (S.cutLinks (S.lightPairs threshold)) (2^k) B)).markComparable k).discard _

end ryo.Planar.BagState

namespace ryo.Planar.TargetChoice
open ryo.Planar.BagState
open ryo.Planar.ChoiceFamily

/-- The physical sixth-output equations preserve self-support when each
    indexed representative's new source support contains its old support. -/
theorem SixthPhysicalOutput.selfSupported
    {n : ℕ} {G : SimpleGraph (Fin n)}
    (live M : State G) (R : Finset (Fin n))
    (choice : Fin n → Finset (Fin n))
    (src : Fin n → Finset (Fin n))
    (hphys : SixthPhysicalOutput live M R choice src)
    (hself : SelfSupported live)
    (hR : R ⊆ live.active)
    (hsrc : ∀ x ∈ indices R choice, live.support x ⊆ src x) :
    SelfSupported M := by
  obtain ⟨hactive, hgroup, hstay, _, _⟩ := hphys
  intro z hz
  rw [hactive] at hz
  rcases Finset.mem_union.mp hz with hzI | hzStay
  · rw [(hgroup z hzI).1]
    exact Finset.mem_union_left _ (hsrc z hzI (hself z (by
      have hrep : z ∈ live.active := by
        obtain ⟨a, haR, heq⟩ := Finset.mem_image.mp hzI
        exact hR (heq ▸ rep_mem R choice haR)
      exact hrep)))
  · rw [(hstay z hzStay).1]
    exact hself z (Finset.mem_sdiff.mp hzStay).1

/-- In the actual sixth-stage source corridor, every representative's old
    support occurs at auxiliary distance zero. Thus the physical merge and
    optional final mark normalization preserve self-support. -/
theorem SixthPhysicalOutput.selfSupported_actual_src
    {n : ℕ} {G : SimpleGraph (Fin n)}
    (Q live M : State G) (R : Finset (Fin n))
    (choice : Fin n → Finset (Fin n)) (r : ℕ)
    (hphys : SixthPhysicalOutput live M R choice
      (fun x => (insert x (others R choice x)).biUnion
        (ryo.StableCorridors.corridor Q.auxiliary Q.support r)))
    (hself : SelfSupported live) (hR : R ⊆ live.active)
    (hsupport : ∀ x, live.support x = Q.support x) :
    SelfSupported M := by
  apply hphys.selfSupported live M R choice _ hself hR
  intro x hx v hv
  rw [hsupport x] at hv
  apply Finset.mem_biUnion.mpr
  refine ⟨x, Finset.mem_insert_self _ _, ?_⟩
  apply (ryo.StableCorridors.mem_corridor_iff Q.auxiliary Q.support r x v).2
  exact ⟨x, ryo.StableTargets.within_mono
    (ryo.StableTargets.within_refl Q.auxiliary x) (Nat.zero_le _), hv⟩

end ryo.Planar.TargetChoice
end Unit159
section Unit204
-- ryo.TargetAmbientBits
open Finset SimpleGraph
open scoped Classical
namespace ryo.Planar.TargetChoice
open ryo.Planar.BagState

/-- Each unused public coordinate doubles the number of masks over any
fixed restriction. This is the finite marginal identity behind the common
bit law. -/
theorem sum_powerset_restrict_of_disjoint {α : Type*} [DecidableEq α]
    (U E : Finset α) (hdis : Disjoint U E) (f : Finset α → ℝ) :
    ∑ b ∈ (U ∪ E).powerset, f (b ∩ U) =
      (2 : ℝ) ^ E.card * ∑ b ∈ U.powerset, f b := by
  induction E using Finset.induction with
  | empty =>
      simp only [Finset.union_empty, Finset.card_empty, pow_zero, one_mul]
      apply Finset.sum_congr rfl
      intro b hb
      exact congrArg f (Finset.inter_eq_left.mpr (Finset.mem_powerset.mp hb))
  | @insert a E ha ih =>
      have haU : a ∉ U := by
        intro h
        exact (Finset.disjoint_left.mp hdis) h (Finset.mem_insert_self _ _)
      have hdis' : Disjoint U E := hdis.mono_right (Finset.subset_insert a E)
      have haUE : a ∉ U ∪ E := by simp [haU, ha]
      have hset : U ∪ insert a E = insert a (U ∪ E) := by ext x; simp
      rw [hset, Finset.sum_powerset_insert haUE]
      have hjoin (b : Finset α) : insert a b ∩ U = b ∩ U := by
        ext x
        simp [haU]
      simp_rw [hjoin]
      rw [← two_mul, Finset.card_insert_of_notMem ha, pow_succ]
      rw [ih hdis']
      ring

/-- Present a mask on subtype coordinates as an ordinary subset of `U`. -/
def maskToNat (U : Finset ℕ) (bits : Finset {b : ℕ // b ∈ U}) : Finset ℕ :=
  bits.image Subtype.val

/-- Read an ordinary set as a mask on the available coordinates. -/
noncomputable def maskOfNat (U bits : Finset ℕ) :
    Finset {b : ℕ // b ∈ U} :=
  Finset.univ.filter (fun b => b.val ∈ bits)

theorem mem_maskToNat (U : Finset ℕ) (bits : Finset {b : ℕ // b ∈ U})
    (b : ℕ) : b ∈ maskToNat U bits ↔
      ∃ h : b ∈ U, (⟨b, h⟩ : {z : ℕ // z ∈ U}) ∈ bits := by
  classical
  simp only [maskToNat, Finset.mem_image]
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact ⟨z.property, hz⟩
  · rintro ⟨hb, hbBits⟩
    exact ⟨⟨b, hb⟩, hbBits, rfl⟩

theorem mem_maskOfNat (U bits : Finset ℕ) (b : {z : ℕ // z ∈ U}) :
    b ∈ maskOfNat U bits ↔ b.val ∈ bits := by
  classical
  simp [maskOfNat]

theorem maskOfNat_maskToNat (U : Finset ℕ)
    (bits : Finset {b : ℕ // b ∈ U}) :
    maskOfNat U (maskToNat U bits) = bits := by
  classical
  ext b
  rw [mem_maskOfNat, mem_maskToNat]
  constructor
  · rintro ⟨hb, h⟩
    simpa using h
  · intro hb
    exact ⟨b.property, hb⟩

theorem maskToNat_maskOfNat (U bits : Finset ℕ) :
    maskToNat U (maskOfNat U bits) = bits ∩ U := by
  classical
  ext b
  rw [mem_maskToNat]
  constructor
  · rintro ⟨hbU, hb⟩
    exact Finset.mem_inter.mpr ⟨(mem_maskOfNat U bits _).mp hb, hbU⟩
  · intro hb
    obtain ⟨hbBits, hbU⟩ := Finset.mem_inter.mp hb
    exact ⟨hbU, (mem_maskOfNat U bits _).mpr hbBits⟩

/-- The subtype representation and the ordinary powerset have the same
unnormalized sum for every statistic of the mask. -/
theorem sum_masks_eq_sum_powerset (U : Finset ℕ)
    (f : Finset {b : ℕ // b ∈ U} → ℝ) :
    ∑ bits : Finset {b : ℕ // b ∈ U}, f bits =
      ∑ b ∈ U.powerset, f (maskOfNat U b) := by
  classical
  apply Finset.sum_bij' (fun bits _ => maskToNat U bits)
    (fun b _ => maskOfNat U b)
  · intro bits _
    apply Finset.mem_powerset.mpr
    intro b hb
    exact (mem_maskToNat U bits b).mp hb |>.choose
  · intro b _
    exact Finset.mem_univ _
  · intro bits _
    exact maskOfNat_maskToNat U bits
  · intro b hb
    rw [maskToNat_maskOfNat]
    exact Finset.inter_eq_left.mpr (Finset.mem_powerset.mp hb)
  · intro bits _
    rw [maskOfNat_maskToNat]

theorem restrictBinMask_eq_maskOfNat {U V : Finset ℕ} (hUV : U ⊆ V)
    (bits : Finset {b : ℕ // b ∈ V}) :
    restrictBinMask U V hUV bits = maskOfNat U (maskToNat V bits) := by
  classical
  ext b
  simp [restrictBinMask, mem_maskOfNat, mem_maskToNat]
  constructor
  · intro hb
    exact ⟨hUV b.property, hb⟩
  · rintro ⟨_, hb⟩
    exact hb

/-- Uniform public masks on any larger finite coordinate set have precisely
the same average statistics on the coordinates queried in `U`. -/
theorem uniform_ambient_mask_marginal {U V : Finset ℕ} (hUV : U ⊆ V)
    (f : Finset {b : ℕ // b ∈ U} → ℝ) :
    (∑ bits : Finset {b : ℕ // b ∈ V},
      f (restrictBinMask U V hUV bits)) /
      (Fintype.card (Finset {b : ℕ // b ∈ V}) : ℝ) =
    (∑ bits : Finset {b : ℕ // b ∈ U}, f bits) /
      (Fintype.card (Finset {b : ℕ // b ∈ U}) : ℝ) := by
  classical
  let E := V \ U
  have hdis : Disjoint U E := Finset.disjoint_sdiff
  have hV : U ∪ E = V := Finset.union_sdiff_of_subset hUV
  have hsumV :
      (∑ bits : Finset {b : ℕ // b ∈ V},
        f (restrictBinMask U V hUV bits)) =
      ∑ b ∈ V.powerset, f (maskOfNat U (b ∩ U)) := by
    rw [sum_masks_eq_sum_powerset V
      (fun bits => f (restrictBinMask U V hUV bits))]
    apply Finset.sum_congr rfl
    intro b hb
    rw [restrictBinMask_eq_maskOfNat, maskToNat_maskOfNat]
    have hbV : b ∩ V = b := Finset.inter_eq_left.mpr
      (Finset.mem_powerset.mp hb)
    rw [hbV]
    apply congrArg f
    ext z
    simp [maskOfNat]
  have hsumU :
      (∑ bits : Finset {b : ℕ // b ∈ U}, f bits) =
      ∑ b ∈ U.powerset, f (maskOfNat U b) := sum_masks_eq_sum_powerset U f
  have hsum :
      (∑ bits : Finset {b : ℕ // b ∈ V},
        f (restrictBinMask U V hUV bits)) =
      (2 : ℝ) ^ E.card *
        (∑ bits : Finset {b : ℕ // b ∈ U}, f bits) := by
    rw [hsumV, hsumU, ← hV]
    exact sum_powerset_restrict_of_disjoint U E hdis
      (fun b => f (maskOfNat U b))
  have hcard : V.card = U.card + E.card := by
    rw [← hV]
    exact Finset.card_union_of_disjoint hdis
  have hcardU : Fintype.card (Finset {b : ℕ // b ∈ U}) = 2 ^ U.card := by simp
  have hcardV : Fintype.card (Finset {b : ℕ // b ∈ V}) = 2 ^ V.card := by simp
  rw [hsum, hcardU, hcardV, hcard, pow_add]
  have hUpos : (0 : ℝ) < 2 ^ U.card := by positivity
  have hEpos : (0 : ℝ) < 2 ^ E.card := by positivity
  push_cast
  field_simp

end ryo.Planar.TargetChoice
end Unit204
section Unit205
-- ryo.TargetJointSeed
open Finset
open scoped Classical BigOperators

namespace ryo.Planar.TargetChoice

theorem jointSeedWeight_pos {N J m : ℕ} {T : Fin N → ℕ}
    (hN : 0 < N) (hJ : 0 < J) (hT : ∀ i, 0 < T i)
    (u : JointSeed N J m T) : 0 < jointSeedWeight u := by
  unfold jointSeedWeight
  have hn : (0 : ℝ) < N := by exact_mod_cast hN
  have hj : (0 : ℝ) < J := by exact_mod_cast hJ
  have ht : (0 : ℝ) < T u.1 := by exact_mod_cast hT u.1
  positivity

theorem jointSeedWeight_sum_one {N J m : ℕ} {T : Fin N → ℕ}
    (hN : 0 < N) (hJ : 0 < J) (hT : ∀ i, 0 < T i) :
    (∑ u : JointSeed N J m T, jointSeedWeight u) = 1 := by
  simp only [JointSeed, Fintype.sum_sigma, jointSeedWeight,
    Fintype.sum_prod_type]
  have hn : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  have hj : (J : ℝ) ≠ 0 := by exact_mod_cast hJ.ne'
  have hb : (2 : ℝ) ^ m ≠ 0 := by positivity
  have hinner (i : Fin N) :
      (T i : ℝ) * ((J : ℝ) * ((2 : ℝ) ^ m *
        ((N : ℝ)⁻¹ / (T i : ℝ) / (J : ℝ) / (2 : ℝ) ^ m))) =
        (N : ℝ)⁻¹ := by
    have ht : (T i : ℝ) ≠ 0 := by exact_mod_cast (hT i).ne'
    field_simp
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  simp only [Fintype.card_fin, Fintype.card_finset, Nat.cast_pow,
    Nat.cast_ofNat]
  simp only [one_div, hinner]
  simp [hn]

/-- A bound on the mean over ambient bits at each fixed window, shift and
radius passes to the common joint law. -/
theorem jointSeed_expectation_le_of_bit_means
    {N J m : ℕ} {T : Fin N → ℕ}
    (hN : 0 < N) (hJ : 0 < J) (hT : ∀ i, 0 < T i)
    (F : JointSeed N J m T → ℝ) (A : ℝ)
    (hbit : ∀ (i : Fin N) (s : Fin (T i)) (j : Fin J),
      (∑ bits : Finset (Fin m), F ⟨i, s, j, bits⟩) ≤
        (Fintype.card (Finset (Fin m)) : ℝ) * A) :
    (∑ u : JointSeed N J m T, jointSeedWeight u * F u) ≤ A := by
  have hpoint (i : Fin N) (s : Fin (T i)) (j : Fin J) :
      (∑ bits : Finset (Fin m),
        jointSeedWeight (⟨i, s, j, bits⟩ : JointSeed N J m T) *
          F ⟨i, s, j, bits⟩) ≤
      ∑ bits : Finset (Fin m),
        jointSeedWeight (⟨i, s, j, bits⟩ : JointSeed N J m T) * A := by
    let w : ℝ := 1 / N / T i / J /
      (Fintype.card (Finset (Fin m)) : ℝ)
    have hw : 0 ≤ w := le_of_lt (jointSeedWeight_pos hN hJ hT
      (⟨i, s, j, ∅⟩ : JointSeed N J m T))
    have hmul := mul_le_mul_of_nonneg_left (hbit i s j) hw
    calc
      _ = w * (∑ bits : Finset (Fin m), F ⟨i, s, j, bits⟩) := by
        simp [jointSeedWeight, w, Finset.mul_sum]
      _ ≤ w * ((Fintype.card (Finset (Fin m)) : ℝ) * A) := hmul
      _ = ∑ bits : Finset (Fin m),
          jointSeedWeight (⟨i, s, j, bits⟩ : JointSeed N J m T) * A := by
        simp [jointSeedWeight, w, Finset.sum_const, nsmul_eq_mul]
        ring
  have hle : (∑ u : JointSeed N J m T, jointSeedWeight u * F u) ≤
      ∑ u : JointSeed N J m T, jointSeedWeight u * A := by
    simp only [JointSeed, Fintype.sum_sigma, Fintype.sum_prod_type]
    apply Finset.sum_le_sum
    intro i _
    apply Finset.sum_le_sum
    intro s _
    apply Finset.sum_le_sum
    intro j _
    exact hpoint i s j
  calc
    _ ≤ ∑ u : JointSeed N J m T, jointSeedWeight u * A := hle
    _ = A := by rw [← Finset.sum_mul, jointSeedWeight_sum_one hN hJ hT, one_mul]

/-- A statistic independent of the bit mask has the expected marginal
law on windows, shifts and radii. -/
theorem jointSeed_parameter_marginal
    {N J m : ℕ} {T : Fin N → ℕ}
    (C : (i : Fin N) → Fin (T i) → Fin J → ℝ) :
    (∑ u : JointSeed N J m T,
      jointSeedWeight u * C u.1 u.2.1 u.2.2.1) =
    ∑ i : Fin N, ∑ s : Fin (T i), ∑ j : Fin J,
      ((1 : ℝ) / N / T i / J) * C i s j := by
  simp only [JointSeed, Fintype.sum_sigma, Fintype.sum_prod_type,
    jointSeedWeight]
  congr 1
  funext i
  congr 1
  funext s
  congr 1
  funext j
  simp [Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv,
    mul_assoc, mul_left_comm, mul_comm]

theorem jointSeed_parameter_marginal_nested
    {N J m : ℕ} {T : Fin N → ℕ}
    (C : (i : Fin N) → Fin (T i) → Fin J → ℝ) :
    (∑ u : JointSeed N J m T,
      jointSeedWeight u * C u.1 u.2.1 u.2.2.1) =
    (∑ i : Fin N,
      (∑ s : Fin (T i),
        (∑ j : Fin J, C i s j) / J) / T i) / N := by
  rw [jointSeed_parameter_marginal]
  simp [div_eq_mul_inv, Finset.sum_mul, Finset.mul_sum,
    mul_assoc, mul_left_comm, mul_comm]

/-- The first four charges depend only on window and shift, while the fifth
also depends on the radius. -/
theorem jointSeed_five_charges_eq_nested
    {N J m : ℕ} {T : Fin N → ℕ} (hJ : 0 < J)
    (C : (i : Fin N) → Fin (T i) → ℝ)
    (F : (i : Fin N) → Fin (T i) → Fin J → ℝ) :
    (∑ u : JointSeed N J m T,
      jointSeedWeight u * (C u.1 u.2.1 + F u.1 u.2.1 u.2.2.1)) =
    (∑ i : Fin N,
      (∑ s : Fin (T i),
        (C i s + (∑ j : Fin J, F i s j) / (J : ℝ))) / (T i : ℝ)) /
        (N : ℝ) := by
  calc
    _ = (∑ i : Fin N,
      (∑ s : Fin (T i),
        (∑ j : Fin J, (C i s + F i s j)) / (J : ℝ)) / (T i : ℝ)) /
          (N : ℝ) :=
      jointSeed_parameter_marginal_nested
        (fun i s j => C i s + F i s j)
    _ = _ := by
      have hJ' : (J : ℝ) ≠ 0 := by exact_mod_cast hJ.ne'
      have hinner (i : Fin N) (s : Fin (T i)) :
          (∑ j : Fin J, (C i s + F i s j)) / (J : ℝ) =
            C i s + (∑ j : Fin J, F i s j) / (J : ℝ) := by
        simp [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
          hJ', add_div]
      simp_rw [hinner]

end ryo.Planar.TargetChoice
end Unit205
section Unit243
-- ryo.TargetJointSixthBits
open Finset
open scoped Classical BigOperators
namespace ryo.Planar.TargetChoice

theorem sum_finRange_mask (m : ℕ)
    (f : Finset {b : ℕ // b ∈ Finset.range m} → ℝ) :
    (∑ bits : Finset (Fin m), f (finRangeMaskEquiv m bits)) =
      ∑ bits : Finset {b : ℕ // b ∈ Finset.range m}, f bits := by
  exact (finRangeMaskEquiv m).sum_comp f

theorem card_finRange_mask (m : ℕ) :
    Fintype.card (Finset (Fin m)) =
      Fintype.card (Finset {b : ℕ // b ∈ Finset.range m}) := by
  exact Fintype.card_congr (finRangeMaskEquiv m)

/-- Convert the ambient-coordinate law of the actual sixth-stage theorem
to the `Fin m` mask used by the joint public seed. -/
theorem ambient_mean_le_fin_mask_mean
    (m : ℕ) {U : Finset ℕ} (hU : U ⊆ Finset.range m)
    (f : Finset {b : ℕ // b ∈ U} → ℝ) (B : ℝ)
    (h : (∑ bits : Finset {b : ℕ // b ∈ Finset.range m},
      f (restrictBinMask U (Finset.range m) hU bits)) /
      (Fintype.card (Finset {b : ℕ // b ∈ Finset.range m}) : ℝ) ≤ B) :
    (∑ bits : Finset (Fin m),
      f (restrictBinMask U (Finset.range m) hU
        (finRangeMaskEquiv m bits))) /
      (Fintype.card (Finset (Fin m)) : ℝ) ≤ B := by
  rw [sum_finRange_mask m (fun bits =>
    f (restrictBinMask U (Finset.range m) hU bits)), card_finRange_mask]
  exact h

end ryo.Planar.TargetChoice
end Unit243
section Unit247
-- ryo.TargetPhysicalAmbient
open Finset SimpleGraph
open scoped Classical BigOperators
namespace ryo.Planar.TargetChoice
open ryo.Planar.BagState
open ryo.Planar.ExceptionalActualCenters
open ryo.Planar.ChoiceFamily

/-- Extend the sixth-stage distribution to any finite public bit universe
containing every bin that this input may query. -/
theorem exists_weight_uniform_normalized_sixth_ambient_distribution_physical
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
      ∀ (V : Finset ℕ) (hUV : U ⊆ V),
        (Finset.univ.sum (fun (bits : Finset {b : ℕ // b ∈ V}) =>
          let mask := restrictBinMask U V hUV bits
          cost mask + Finset.univ.sum (fun (e : Fin n × Fin n) =>
            if (N mask).UnmarkedCrossEdge e.1 e.2 then weight e else 0))) /
          (Fintype.card (Finset {b : ℕ // b ∈ V}) : ℝ) ≤
            ρ * ∑ x ∈ Q.active, (Q.mass x : ℝ) +
            (15 / 16 : ℝ) * ∑ e : Fin n × Fin n, weight e := by
  classical
  obtain ⟨N, hround, hcover, hphysical, hmarks, havg⟩ :=
    ryo4376.Sixth g hg hp S τ hτ k B T s hT hk
      J i D K hi hD hcompare hmarkCompare hK hstrong ρ hρ t ht
      k' hOld hTarget hGroup hConflict
  refine ⟨N, hround, hcover, hphysical, hmarks, ?_⟩
  intro weight hw V hUV
  let U := Finset.univ.image (fun z : Fin n =>
    (Nat.log2 (S.mass z) + s.val) / T)
  let f : Finset {b : ℕ // b ∈ U} → ℝ := fun bits =>
    let Q := S.preRound τ k B T s
    let P := Q.discard ((Finset.range (scaleCount Q)).biUnion
      (centers Q (5 ^ J) (2 ^ k) B))
    let Z := P.discard (unstableCenters Q P i)
    let bin : Fin n → ℕ := fun z => (Nat.log2 (S.mass z) + s.val) / T
    let bit := finiteBinBits U bits
    let R₀ := eligibleZeroSources Q Z (5 ^ i) bin bit
    let choice := highestTargets Q (5 ^ i) bin bit
    let a := 3 * 2 ^ (2 * (D + 1)) * (3 * (D + 1))
    let F := 2 ^ (2 * a + (3 * (D + 1)) * (D + 1))
    let small := smallSources Q R₀ choice ρ F
    (((Z.H.edgeFinset \ (Z.discard small).H.edgeFinset).card +
      ((Z.active ∩ small).biUnion Z.bag).card : ℕ) : ℝ) +
    (∑ e : Fin n × Fin n,
      if (N bits).UnmarkedCrossEdge e.1 e.2 then weight e else 0)
  have hmarg := uniform_ambient_mask_marginal hUV f
  convert hmarg.trans_le (havg weight hw) using 1

end ryo.Planar.TargetChoice
end Unit247
section Unit250
-- ryo.TargetPhysicalJointMask
open Finset SimpleGraph
open scoped Classical BigOperators
namespace ryo.Planar.TargetChoice
open ryo.Planar.BagState
open ryo.Planar.ExceptionalActualCenters
open ryo.Planar.ChoiceFamily

/-- Actual sixth-stage output indexed by the common public mask type. -/
theorem exists_weight_uniform_normalized_sixth_jointmask_distribution_physical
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
      H ≤ 2 ^ k')
    (m : ℕ)
    (hU : Finset.univ.image (fun z : Fin n =>
      (Nat.log2 (S.mass z) + s.val) / T) ⊆ Finset.range m) :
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
    let mask : Finset (Fin m) → Finset W := fun bits =>
      restrictBinMask U (Finset.range m) hU (finRangeMaskEquiv m bits)
    ∃ M : Finset (Fin m) → State (ryo.PlaneDrawingBridge.graph g),
      (∀ bits : Finset (Fin m),
        (M bits).H = (Z.discard (smallSources Q
          (eligibleZeroSources Q Z (5 ^ i) bin (finiteBinBits U (mask bits)))
          (highestTargets Q (5 ^ i) bin (finiteBinBits U (mask bits))) ρ
          (2 ^ (2 * (3 * 2 ^ (2 * (D + 1)) * (3 * (D + 1))) +
            (3 * (D + 1)) * (D + 1))))).H ∧
        (∀ x, (M bits).supportConflict.degree x ≤ D') ∧
        (∀ x y, (M bits).supportConflict.Adj x y →
          (M bits).mass x ≤ (M bits).mass y * 2 ^ k') ∧
        (∀ x y, (M bits).marked.Adj x y →
          (M bits).mass x ≤ (M bits).mass y * 2 ^ k') ∧
        (∀ u v, (M bits).UnmarkedCrossEdge u v →
          Z.UnmarkedCrossEdge u v ∧ S.UnmarkedCrossEdge u v)) ∧
      (∀ bits : Finset (Fin m),
        CoversActiveBags (Z.discard (smallSources Q
          (eligibleZeroSources Q Z (5 ^ i) bin (finiteBinBits U (mask bits)))
          (highestTargets Q (5 ^ i) bin (finiteBinBits U (mask bits))) ρ
          (2 ^ (2 * (3 * 2 ^ (2 * (D + 1)) * (3 * (D + 1))) +
            (3 * (D + 1)) * (D + 1))))) (M bits)) ∧
      (∀ bits : Finset (Fin m),
        let bit := finiteBinBits U (mask bits)
        let R₀ := eligibleZeroSources Q Z (5 ^ i) bin bit
        let choice := highestTargets Q (5 ^ i) bin bit
        let F := 2 ^ (2 * (3 * 2 ^ (2 * (D + 1)) * (3 * (D + 1))) +
          (3 * (D + 1)) * (D + 1))
        let small := smallSources Q R₀ choice ρ F
        let R := R₀ \ small
        let live := Z.discard small
        let src := fun x => (insert x (others R choice x)).biUnion
          (ryo.StableCorridors.corridor Q.auxiliary Q.support (5 ^ i))
        SixthPhysicalOutput live (M bits) R choice src) ∧
      (∀ bits : Finset (Fin m), ∀ x y,
        (M bits).marked.Adj x y ↔
          (quotient (M bits).H (M bits).active (M bits).bag).Adj x y ∧
            (M bits).mass x ≤ (M bits).mass y * 2 ^ k' ∧
            (M bits).mass y ≤ (M bits).mass x * 2 ^ k') ∧
      ∀ (weight : Fin n × Fin n → ℝ), (∀ e, 0 ≤ weight e) →
      (Finset.univ.sum (fun bits : Finset (Fin m) =>
        cost (mask bits) + ∑ e : Fin n × Fin n,
          if (M bits).UnmarkedCrossEdge e.1 e.2 then weight e else 0)) /
        (Fintype.card (Finset (Fin m)) : ℝ) ≤
          ρ * ∑ x ∈ Q.active, (Q.mass x : ℝ) +
          (15 / 16 : ℝ) * ∑ e : Fin n × Fin n, weight e := by
  classical
  obtain ⟨N, hpoint, hcover, hphysical, hmarks, hmean⟩ :=
    exists_weight_uniform_normalized_sixth_ambient_distribution_physical g hg hp S τ hτ
      k B T s hT hk J i D K hi hD hcompare hmarkCompare hK hstrong
      ρ hρ t ht k' hOld hTarget hGroup hConflict
  let Q := S.preRound τ k B T s
  let P := Q.discard ((Finset.range (scaleCount Q)).biUnion
    (centers Q (5 ^ J) (2 ^ k) B))
  let Z := P.discard (unstableCenters Q P i)
  let bin : Fin n → ℕ := fun z => (Nat.log2 (S.mass z) + s.val) / T
  let U := Finset.univ.image bin
  let W := {b : ℕ // b ∈ U}
  let cost : Finset W → ℝ := fun bits =>
    let bit := finiteBinBits U bits
    let R₀ := eligibleZeroSources Q Z (5 ^ i) bin bit
    let choice := highestTargets Q (5 ^ i) bin bit
    let a := 3 * 2 ^ (2 * (D + 1)) * (3 * (D + 1))
    let F := 2 ^ (2 * a + (3 * (D + 1)) * (D + 1))
    let small := smallSources Q R₀ choice ρ F
    (((Z.H.edgeFinset \ (Z.discard small).H.edgeFinset).card +
      ((Z.active ∩ small).biUnion Z.bag).card : ℕ) : ℝ)
  let mask : Finset (Fin m) → Finset W := fun bits =>
    restrictBinMask U (Finset.range m) hU (finRangeMaskEquiv m bits)
  let M : Finset (Fin m) → State (ryo.PlaneDrawingBridge.graph g) :=
    fun bits => N (mask bits)
  refine ⟨M, ?_, ?_, ?_, ?_, ?_⟩
  · intro bits
    exact hpoint (mask bits)
  · intro bits
    exact hcover (mask bits)
  · intro bits
    exact hphysical (mask bits)
  · intro bits x y
    exact hmarks (mask bits) x y
  · intro weight hw
    let f : Finset W → ℝ := fun bits => cost bits +
      ∑ e : Fin n × Fin n,
        if (N bits).UnmarkedCrossEdge e.1 e.2 then weight e else 0
    change (∑ bits : Finset (Fin m), f (mask bits)) /
      (Fintype.card (Finset (Fin m)) : ℝ) ≤ _
    exact ambient_mean_le_fin_mask_mean m hU f _ (hmean weight hw (Finset.range m) hU)

end ryo.Planar.TargetChoice
end Unit250
section Unit252
-- ryo.ExceptionalBudget
open SimpleGraph Finset
open scoped Classical BigOperators
namespace ryo.Planar.ExceptionalActualCenters

/-- A natural-number charge `B·loss ≤ C·mass` becomes a real `ρ·mass`
charge whenever the gap upper endpoint exceeds `N·C` and `ρN≥1`. -/
theorem charge_le_budget (B C L W N : ℕ) (ρ : ℝ)
    (hB : 0 < B) (hBC : N * C ≤ B)
    (hNrho : (1 : ℝ) ≤ ρ * N)
    (hcost : B * L ≤ C * W) :
    (L : ℝ) ≤ ρ * W := by
  have hρ : 0 ≤ ρ := by
    by_cases hN : N = 0
    · norm_num [hN] at hNrho
    · have hn : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero hN
      nlinarith [hNrho]
  have hCρB : (C : ℝ) ≤ ρ * B := by
    have hNC : ((N * C : ℕ) : ℝ) ≤ B := by exact_mod_cast hBC
    calc
      (C : ℝ) = (1 : ℝ) * C := by ring
      _ ≤ (ρ * N) * C := mul_le_mul_of_nonneg_right hNrho (Nat.cast_nonneg _)
      _ = ρ * (N * C : ℕ) := by push_cast; ring
      _ ≤ ρ * B := mul_le_mul_of_nonneg_left hNC hρ
  have hcostR : (B : ℝ) * L ≤ (C : ℝ) * W := by exact_mod_cast hcost
  have hbound : (B : ℝ) * L ≤ (ρ * B) * W :=
    hcostR.trans (mul_le_mul_of_nonneg_right hCρB (Nat.cast_nonneg _))
  have hBpos : (0 : ℝ) < B := by exact_mod_cast hB
  have hprod : (B : ℝ) * L ≤ (B : ℝ) * (ρ * W) := by nlinarith [hbound]
  exact le_of_mul_le_mul_left hprod hBpos

/-- Under a sufficiently large selected gap, the concrete exceptional
discard immediately after the pre-round consumes at most one `ρW` charge.
The integer `J` is the number of candidate ratio windows. -/
theorem preRound_exceptional_budget {n : ℕ}
    {G : SimpleGraph (Fin n)} (S : ryo.Planar.BagState.State G)
    {RG : G.RotationScheme} (hplanar : RG.IsPlanarMap)
    (τ : ℝ) (hτ : 0 < τ) (k B T : ℕ) (s : Fin T)
    (r D K J : ℕ) (ρ : ℝ)
    (hD : ∀ x, S.supportConflict.degree x ≤ D)
    (hcover : (2 ^ k : ℝ) ≤ (K : ℝ) * τ)
    (hcompare : ∀ x y, S.supportConflict.Adj x y →
      S.mass x ≤ S.mass y * 2 ^ k)
    (hgap : 2 * (2 ^ k) * ((2 ^ k) ^ r * (2 ^ k) ^ r) < B)
    (hJρ : (1 : ℝ) ≤ ρ * J)
    (hlarge : J * (4 * ((((D + K + 1) ^ r) * ((D + K + 1) ^ r) *
      (D + 1) + 1) * (2 ^ (4 * (D + 1)) * 3)) * (2 ^ k) ^ r) ≤ B) :
    let Q := S.preRound τ k B T s
    let R := (Finset.range (scaleCount Q)).biUnion (centers Q r (2 ^ k) B)
    (((Q.H.edgeFinset \ (Q.discard R).H.edgeFinset).card +
      ((Q.active ∩ R).biUnion Q.bag).card : ℕ) : ℝ) ≤
      ρ * ∑ y ∈ Q.active, (Q.mass y : ℝ) := by
  classical
  let Q := S.preRound τ k B T s
  let R := (Finset.range (scaleCount Q)).biUnion (centers Q r (2 ^ k) B)
  let Cstar : ℕ := 4 * ((((D + K + 1) ^ r) * ((D + K + 1) ^ r) *
    (D + 1) + 1) * (2 ^ (4 * (D + 1)) * 3)) * (2 ^ k) ^ r
  let L : ℕ := (Q.H.edgeFinset \ (Q.discard R).H.edgeFinset).card +
    ((Q.active ∩ R).biUnion Q.bag).card
  let W : ℕ := ∑ y ∈ Q.active, Q.mass y
  have hcost := S.preRound_exceptional_discard_charge hplanar τ hτ
    k B T s r D K (scaleCount Q) hD hcover hcompare hgap
  change B * L ≤ Cstar * W at hcost
  change J * Cstar ≤ B at hlarge
  simpa only [L, W, Nat.cast_sum] using
    (charge_le_budget B Cstar L W J ρ (by omega) hlarge hJρ hcost)

end ryo.Planar.ExceptionalActualCenters
end Unit252
section Unit253
-- ryo.BagRoundParameterChoice
open SimpleGraph Finset
open scoped Classical BigOperators
namespace ryo.Planar.BagRoundParameterChoice

theorem selected_specs (τ : ℝ) (hτ : 0 < τ)
    (D J r base : ℕ) (i : ℕ) :
    let req := required τ hτ D J r
    let k := ryo.Planar.GapWindowChoice.exponent base req i
    let A := 2 ^ k
    let B := ryo.Planar.GapWindowChoice.upper base req i
    let K := coverCount τ hτ A
    let T := J * (2 * k + 1)
    (A : ℝ) ≤ (K : ℝ) * τ ∧
      2 * A * (A ^ r * A ^ r) < B ∧
      J * exceptionalCoefficient D K A r < B ∧
      2 ^ T < B := by
  let req := required τ hτ D J r
  let k := ryo.Planar.GapWindowChoice.exponent base req i
  let A := 2 ^ k
  let B := ryo.Planar.GapWindowChoice.upper base req i
  let K := coverCount τ hτ A
  let T := J * (2 * k + 1)
  have hreq : req A < B := by
    simpa only [req, A, k, B, ryo.Planar.GapWindowChoice.lower] using
      (ryo.Planar.GapWindowChoice.required_lt_upper base req i)
  have hgap : 2 * A * (A ^ r * A ^ r) < B :=
    (le_max_left _ _).trans_lt hreq
  have hbudget : J * exceptionalCoefficient D K A r < B := by
    have hle : J * exceptionalCoefficient D K A r ≤ req A := by
      exact (le_max_left _ _).trans (le_max_right (2 * A * (A ^ r * A ^ r)) _)
    exact hle.trans_lt hreq
  have hstrong : 2 ^ T * A ^ r < B := by
    have hle : 2 ^ T * A ^ r ≤ req A := by
      simpa only [req, required, A, T, k, Nat.log2_two_pow] using
        (le_max_right (J * exceptionalCoefficient D K A r)
          (2 ^ (J * (2 * Nat.log2 A + 1)) * A ^ r)).trans
          (le_max_right (2 * A * (A ^ r * A ^ r)) _)
    exact hle.trans_lt hreq
  have hbin : 2 ^ T < B := by
    have hApos : 0 < A ^ r := pow_pos (by positivity) _
    have hle : 2 ^ T ≤ 2 ^ T * A ^ r := by
      have hpow : 0 < 2 ^ T := by positivity
      nlinarith
    exact hle.trans_lt hstrong
  exact ⟨coverCount_spec τ hτ A, hgap, hbudget, hbin⟩

/-- The selected upper endpoint also beats a full auxiliary-ball mass
variation multiplied by one shifted-bin width. -/
theorem selected_strong_bin_gap (τ : ℝ) (hτ : 0 < τ)
    (D J r base : ℕ) (i : ℕ) :
    let req := required τ hτ D J r
    let k := ryo.Planar.GapWindowChoice.exponent base req i
    let A := 2 ^ k
    let B := ryo.Planar.GapWindowChoice.upper base req i
    let T := J * (2 * k + 1)
    2 ^ T * A ^ r < B := by
  dsimp only
  let req := required τ hτ D J r
  let k := ryo.Planar.GapWindowChoice.exponent base req i
  let A := 2 ^ k
  let B := ryo.Planar.GapWindowChoice.upper base req i
  let T := J * (2 * k + 1)
  have hreq : req A < B := by
    simpa only [req, A, k, B, ryo.Planar.GapWindowChoice.lower] using
      (ryo.Planar.GapWindowChoice.required_lt_upper base req i)
  have hle : 2 ^ T * A ^ r ≤ req A := by
    simpa only [req, required, A, T, k, Nat.log2_two_pow] using
      (le_max_right (J * exceptionalCoefficient D (coverCount τ hτ A) A r)
        (2 ^ (J * (2 * Nat.log2 A + 1)) * A ^ r)).trans
        (le_max_right (2 * A * (A ^ r * A ^ r)) _)
  exact hle.trans_lt hreq

/-- Every selected lower exponent is at least the starting exponent. -/
theorem exponent_ge_base (base : ℕ) (req : ℕ → ℕ) (i : ℕ) :
    base ≤ ryo.Planar.GapWindowChoice.exponent base req i := by
  induction i with
  | zero => simp [ryo.Planar.GapWindowChoice.exponent]
  | succ i ih =>
      have hpow : ryo.Planar.GapWindowChoice.exponent base req i <
          2 ^ ryo.Planar.GapWindowChoice.exponent base req i :=
        Nat.lt_pow_self (a := 2) (by decide)
      simp only [ryo.Planar.GapWindowChoice.exponent]
      omega

/-- Every selected ratio window and every boundary shift pays the concrete
exceptional discard within one `ρW` budget, provided the initial state has
the round's conflict-degree and mass-comparison invariants. -/
theorem selected_exceptional_budget {n : ℕ}
    {G : SimpleGraph (Fin n)} (S : ryo.Planar.BagState.State G)
    {RG : G.RotationScheme} (hplanar : RG.IsPlanarMap)
    (τ : ℝ) (hτ : 0 < τ) (ρ : ℝ) (D J r base : ℕ)
    (hJρ : (1 : ℝ) ≤ ρ * J)
    (hD : ∀ x, S.supportConflict.degree x ≤ D)
    (i : Fin J)
    (hcompare : ∀ x y, S.supportConflict.Adj x y →
      S.mass x ≤ S.mass y * 2 ^
        ryo.Planar.GapWindowChoice.exponent base (required τ hτ D J r) i)
    (s : Fin (J * (2 * ryo.Planar.GapWindowChoice.exponent base
      (required τ hτ D J r) i + 1))) :
    let req := required τ hτ D J r
    let k := ryo.Planar.GapWindowChoice.exponent base req i
    let B := ryo.Planar.GapWindowChoice.upper base req i
    let T := J * (2 * k + 1)
    let Q := S.preRound τ k B T s
    let R := (Finset.range (ryo.Planar.ExceptionalActualCenters.scaleCount Q)).biUnion
      (ryo.Planar.ExceptionalActualCenters.centers Q r (2 ^ k) B)
    (((Q.H.edgeFinset \ (Q.discard R).H.edgeFinset).card +
      ((Q.active ∩ R).biUnion Q.bag).card : ℕ) : ℝ) ≤
      ρ * ∑ y ∈ Q.active, (Q.mass y : ℝ) := by
  classical
  let req := required τ hτ D J r
  let k := ryo.Planar.GapWindowChoice.exponent base req i
  let B := ryo.Planar.GapWindowChoice.upper base req i
  let K := coverCount τ hτ (2 ^ k)
  let T := J * (2 * k + 1)
  have hspec := selected_specs τ hτ D J r base i
  dsimp only at hspec
  change ((2 ^ k : ℕ) : ℝ) ≤ (K : ℝ) * τ ∧
    2 * (2 ^ k) * ((2 ^ k) ^ r * (2 ^ k) ^ r) < B ∧
    J * exceptionalCoefficient D K (2 ^ k) r < B ∧
    2 ^ T < B at hspec
  rcases hspec with ⟨hcover, hgap, hlarge, _⟩
  have hcoverR : (2 ^ k : ℝ) ≤ (K : ℝ) * τ := by
    simpa only [Nat.cast_pow, Nat.cast_ofNat] using hcover
  have hbudget :=
    ryo.Planar.ExceptionalActualCenters.preRound_exceptional_budget
      S hplanar τ hτ k B T s r D K J ρ hD hcoverR hcompare hgap
      hJρ (by simpa only [exceptionalCoefficient] using hlarge.le)
  simpa only [req, k, B, T] using hbudget

end ryo.Planar.BagRoundParameterChoice
end Unit253
section Unit255
-- ryo.BagPreRoundMassTotal
open Finset
open scoped Classical BigOperators
namespace ryo.Planar.BagState

theorem State.preRound_active_subset {n : ℕ} {G : SimpleGraph (Fin n)}
    (S : State G) (τ : ℝ) (k B T : ℕ) (s : Fin T) :
    (S.preRound τ k B T s).active ⊆ S.active := by
  intro x hx
  simpa [State.preRound, State.discard_active, State.markComparable,
    State.cutGap, State.cutLinks] using (Finset.mem_sdiff.mp hx).1

theorem State.preRound_total_mass_le {n : ℕ} {G : SimpleGraph (Fin n)}
    (S : State G) (τ : ℝ) (k B T : ℕ) (s : Fin T) :
    (∑ x ∈ (S.preRound τ k B T s).active,
      ((S.preRound τ k B T s).mass x : ℝ)) ≤
      ∑ x ∈ S.active, (S.mass x : ℝ) := by
  simp_rw [S.preRound_mass τ k B T s]
  exact Finset.sum_le_sum_of_subset_of_nonneg
    (S.preRound_active_subset τ k B T s)
    (fun _ _ _ => Nat.cast_nonneg _)

end ryo.Planar.BagState
end Unit255
section Unit256
-- ryo.BagRoundFourAverage
open SimpleGraph Finset
open scoped Classical BigOperators
namespace ryo.Planar.BagState

variable {n : ℕ} {G : SimpleGraph (Fin n)}

/-- The actual pre-round has no new active labels and preserves stored mass. -/
theorem State.preRound_mass_sum_le (S : State G)
    (τ : ℝ) (k B T : ℕ) (s : Fin T) :
    (∑ x ∈ (S.preRound τ k B T s).active,
      ((S.preRound τ k B T s).mass x : ℝ)) ≤
      ∑ x ∈ S.active, (S.mass x : ℝ) := by
  have hsub : (S.preRound τ k B T s).active ⊆ S.active := by
    intro x hx
    exact (Finset.mem_sdiff.mp hx).1
  calc
    _ = ∑ x ∈ (S.preRound τ k B T s).active, (S.mass x : ℝ) := by
      apply Finset.sum_congr rfl
      intro x hx
      rw [S.preRound_mass]
    _ ≤ ∑ x ∈ S.active, (S.mass x : ℝ) := by
      apply Finset.sum_le_sum_of_subset_of_nonneg hsub
      intro x hx hnot
      exact Nat.cast_nonneg _

/-- A pointwise fourth charge adds one mass budget to the nested average.
The cost is the sum of the two actual, sequential edge-and-isolate costs. -/
theorem average_nested_four_charges {N : ℕ} (hN : 0 < N)
    (T : Fin N → ℕ) (hT : ∀ i, 0 < T i) (C E : (i : Fin N) → Fin (T i) → ℕ)
    (ρ W : ℝ)
    (hthree : (∑ i : Fin N,
      (∑ s : Fin (T i), (C i s : ℝ)) / (T i : ℝ)) / N ≤ 3 * ρ * W)
    (hfour : ∀ i s, (E i s : ℝ) ≤ ρ * W) :
    (∑ i : Fin N,
      (∑ s : Fin (T i), (((C i s) + (E i s) : ℕ) : ℝ)) /
        (T i : ℝ)) / N ≤ 4 * ρ * W := by
  have hE : ∀ i,
      (∑ s : Fin (T i), (E i s : ℝ)) / (T i : ℝ) ≤ ρ * W := by
    intro i
    have hTi := hT i
    have hsum : (∑ s : Fin (T i), (E i s : ℝ)) ≤
        ∑ s : Fin (T i), ρ * W := by
      apply Finset.sum_le_sum
      intro s hs
      exact hfour i s
    have hTreal : (0 : ℝ) < T i := by exact_mod_cast hTi
    calc
      _ ≤ (∑ s : Fin (T i), ρ * W) / T i :=
        div_le_div_of_nonneg_right hsum hTreal.le
      _ = ρ * W := by simp [Finset.sum_const, nsmul_eq_mul, hTreal.ne']
  have hNreal : (0 : ℝ) < N := by exact_mod_cast hN
  have hsumE : (∑ i : Fin N,
      (∑ s : Fin (T i), (E i s : ℝ)) / (T i : ℝ)) / N ≤ ρ * W := by
    have hsum : (∑ i : Fin N,
        (∑ s : Fin (T i), (E i s : ℝ)) / (T i : ℝ)) ≤
        ∑ i : Fin N, ρ * W := by
      apply Finset.sum_le_sum
      intro i hi
      exact hE i
    calc
      _ ≤ (∑ i : Fin N, ρ * W) / N := div_le_div_of_nonneg_right hsum hNreal.le
      _ = ρ * W := by simp [Finset.sum_const, nsmul_eq_mul, hNreal.ne']
  have heq : (∑ i : Fin N,
      (∑ s : Fin (T i), (((C i s) + (E i s) : ℕ) : ℝ)) / (T i : ℝ)) / N =
      (∑ i : Fin N,
        (∑ s : Fin (T i), (C i s : ℝ)) / (T i : ℝ)) / N +
      (∑ i : Fin N,
        (∑ s : Fin (T i), (E i s : ℝ)) / (T i : ℝ)) / N := by
    simp only [Nat.cast_add, Finset.sum_add_distrib, add_div]
  rw [heq]
  linarith

/-- The selected exceptional discard and the first three actual charges
share one nested window/shift average. The initial conflict-edge mass
comparison is explicit, rather than being smuggled into the parameter choice. -/
theorem State.average_preRound_four_charges (S : State G)
    {RG : G.RotationScheme} (hplanar : RG.IsPlanarMap)
    (τ : ℝ) (hτ : 0 < τ) (ρ : ℝ)
    (D N r base : ℕ) (hN : 0 < N) (hNrho : (1 : ℝ) ≤ ρ * N)
    (hD : ∀ x, S.supportConflict.degree x ≤ D)
    (hcompare : ∀ i : Fin N, ∀ x y, S.supportConflict.Adj x y →
      S.mass x ≤ S.mass y * 2 ^
        ryo.Planar.GapWindowChoice.exponent base
          (ryo.Planar.BagRoundParameterChoice.required τ hτ D N r) i)
    (hfirst : (((S.H.edgeFinset \ (S.cutLinks (S.lightPairs τ)).H.edgeFinset).card : ℕ) : ℝ) ≤
      ρ * ∑ x ∈ S.active, (S.mass x : ℝ)) :
    let req := ryo.Planar.BagRoundParameterChoice.required τ hτ D N r
    let k := fun i : Fin N => ryo.Planar.GapWindowChoice.exponent base req i
    let B := fun i : Fin N => ryo.Planar.GapWindowChoice.upper base req i
    let T := fun i : Fin N => N * (2 * k i + 1)
    let Q := fun (i : Fin N) (s : Fin (T i)) => S.preRound τ (k i) (B i) (T i) s
    let R := fun (i : Fin N) (s : Fin (T i)) =>
      (Finset.range (ryo.Planar.ExceptionalActualCenters.scaleCount (Q i s))).biUnion
        (ryo.Planar.ExceptionalActualCenters.centers (Q i s) r (2 ^ k i) (B i))
    let C := fun (i : Fin N) (s : Fin (T i)) =>
      (S.H.edgeFinset \ (Q i s).H.edgeFinset).card +
        (((((S.cutLinks (S.lightPairs τ)).cutGap (k i) (B i)).markComparable (k i)).active ∩
          ryo.Planar.BinBoundary.logBoundaryBags
            (((S.cutLinks (S.lightPairs τ)).cutGap (k i) (B i)).markComparable (k i))
            (T i) (k i) s).biUnion
          (((S.cutLinks (S.lightPairs τ)).cutGap (k i) (B i)).markComparable (k i)).bag).card
    let E := fun (i : Fin N) (s : Fin (T i)) =>
      ((Q i s).H.edgeFinset \ ((Q i s).discard (R i s)).H.edgeFinset).card +
        (((Q i s).active ∩ R i s).biUnion (Q i s).bag).card
    (∑ i : Fin N,
      (∑ s : Fin (T i), (((C i s) + (E i s) : ℕ) : ℝ)) / (T i : ℝ)) / N ≤
        4 * ρ * ∑ x ∈ S.active, (S.mass x : ℝ) := by
  classical
  let req := ryo.Planar.BagRoundParameterChoice.required τ hτ D N r
  let k : Fin N → ℕ := fun i => ryo.Planar.GapWindowChoice.exponent base req i
  let B : Fin N → ℕ := fun i => ryo.Planar.GapWindowChoice.upper base req i
  let T : Fin N → ℕ := fun i => N * (2 * k i + 1)
  let Q : (i : Fin N) → Fin (T i) → State G :=
    fun i s => S.preRound τ (k i) (B i) (T i) s
  let R : (i : Fin N) → Fin (T i) → Finset (Fin n) := fun i s =>
    (Finset.range (ryo.Planar.ExceptionalActualCenters.scaleCount (Q i s))).biUnion
      (ryo.Planar.ExceptionalActualCenters.centers (Q i s) r (2 ^ k i) (B i))
  let Z : Fin N → State G :=
    fun i => (((S.cutLinks (S.lightPairs τ)).cutGap (k i) (B i)).markComparable (k i))
  let C : (i : Fin N) → Fin (T i) → ℕ := fun i s =>
    (S.H.edgeFinset \ (Q i s).H.edgeFinset).card +
      (((Z i).active ∩ ryo.Planar.BinBoundary.logBoundaryBags (Z i) (T i) (k i) s).biUnion
        (Z i).bag).card
  let E : (i : Fin N) → Fin (T i) → ℕ := fun i s =>
    ((Q i s).H.edgeFinset \ ((Q i s).discard (R i s)).H.edgeFinset).card +
      (((Q i s).active ∩ R i s).biUnion (Q i s).bag).card
  have hT : ∀ i, 0 < T i := by
    intro i
    exact Nat.mul_pos hN (by dsimp [k]; omega)
  have hq : ∀ i : Fin N, ((2 * k i + 1 : ℕ) : ℝ) ≤ ρ * T i := by
    intro i
    have h := mul_le_mul_of_nonneg_right hNrho
      (Nat.cast_nonneg (2 * k i + 1))
    change (1 : ℝ) * ((2 * k i + 1 : ℕ) : ℝ) ≤
      (ρ * (N : ℝ)) * ((2 * k i + 1 : ℕ) : ℝ) at h
    simpa only [T, Nat.cast_mul, mul_assoc, one_mul] using h
  have hthree : (∑ i : Fin N,
      (∑ s : Fin (T i), (C i s : ℝ)) / (T i : ℝ)) / N ≤
        3 * ρ * ∑ x ∈ S.active, (S.mass x : ℝ) := by
    convert S.average_preRound_three_charges τ ρ base N req hN hNrho
        T hT hq hfirst using 1
    dsimp only [C, Z, Q, T, k, B, req, State.preRound]
    rfl
  have hfour : ∀ i s, (E i s : ℝ) ≤
      ρ * ∑ x ∈ S.active, (S.mass x : ℝ) := by
    intro i s
    have hlocal := ryo.Planar.BagRoundParameterChoice.selected_exceptional_budget
      S hplanar τ hτ ρ D N r base hNrho hD i (hcompare i) s
    change (E i s : ℝ) ≤ ρ * ∑ x ∈ (Q i s).active, ((Q i s).mass x : ℝ) at hlocal
    have hρ : 0 ≤ ρ := by nlinarith [hNrho]
    exact hlocal.trans (mul_le_mul_of_nonneg_left
      (S.preRound_mass_sum_le τ (k i) (B i) (T i) s) hρ)
  simpa only [req, k, B, T, Q, R, C, E, Z] using
    average_nested_four_charges hN T hT C E ρ
      (∑ x ∈ S.active, (S.mass x : ℝ)) hthree hfour

end ryo.Planar.BagState
end Unit256
section Unit257
-- ryo.BagRoundFiveAverage
open SimpleGraph Finset
open scoped Classical BigOperators
namespace ryo.Planar.BagState

/-- The fifth charge is averaged conditionally after the window and boundary
shift, so it adds exactly one mass budget to their four-charge average. -/
theorem average_nested_five_charges {N : ℕ} (hN : 0 < N)
    (T : Fin N → ℕ) (hT : ∀ i, 0 < T i) (J : ℕ)
    (C : (i : Fin N) → Fin (T i) → ℕ)
    (F : (i : Fin N) → Fin (T i) → ℕ → ℕ)
    (ρ W : ℝ)
    (hfour : (∑ i : Fin N,
      (∑ s : Fin (T i), (C i s : ℝ)) / (T i : ℝ)) / N ≤ 4 * ρ * W)
    (hfifth : ∀ (i : Fin N) (s : Fin (T i)), (∑ j ∈ Finset.range J, (F i s j : ℝ)) / J ≤ ρ * W) :
    (∑ i : Fin N,
      (∑ s : Fin (T i),
        ((C i s : ℝ) + (∑ j ∈ Finset.range J, (F i s j : ℝ)) / J)) /
        (T i : ℝ)) / N ≤ 5 * ρ * W := by
  have hinner : ∀ i : Fin N,
      (∑ s : Fin (T i),
        (∑ j ∈ Finset.range J, (F i s j : ℝ)) / J) / (T i : ℝ) ≤ ρ * W := by
    intro i
    have hsum : (∑ s : Fin (T i),
        (∑ j ∈ Finset.range J, (F i s j : ℝ)) / J) ≤
        ∑ s : Fin (T i), ρ * W := by
      apply Finset.sum_le_sum
      intro s hs
      exact hfifth i s
    have hTreal : (0 : ℝ) < T i := by exact_mod_cast hT i
    calc
      _ ≤ (∑ s : Fin (T i), ρ * W) / T i :=
        div_le_div_of_nonneg_right hsum hTreal.le
      _ = ρ * W := by simp [Finset.sum_const, nsmul_eq_mul, hTreal.ne']
  have houter : (∑ i : Fin N,
      (∑ s : Fin (T i),
        (∑ j ∈ Finset.range J, (F i s j : ℝ)) / J) / (T i : ℝ)) / N ≤ ρ * W := by
    have hsum : (∑ i : Fin N,
        (∑ s : Fin (T i),
          (∑ j ∈ Finset.range J, (F i s j : ℝ)) / J) / (T i : ℝ)) ≤
        ∑ i : Fin N, ρ * W := by
      apply Finset.sum_le_sum
      intro i hi
      exact hinner i
    have hNreal : (0 : ℝ) < N := by exact_mod_cast hN
    calc
      _ ≤ (∑ i : Fin N, ρ * W) / N :=
        div_le_div_of_nonneg_right hsum hNreal.le
      _ = ρ * W := by simp [Finset.sum_const, nsmul_eq_mul, hNreal.ne']
  have heq : (∑ i : Fin N,
      (∑ s : Fin (T i),
        ((C i s : ℝ) + (∑ j ∈ Finset.range J, (F i s j : ℝ)) / J)) /
          (T i : ℝ)) / N =
      (∑ i : Fin N,
        (∑ s : Fin (T i), (C i s : ℝ)) / (T i : ℝ)) / N +
      (∑ i : Fin N,
        (∑ s : Fin (T i),
          (∑ j ∈ Finset.range J, (F i s j : ℝ)) / J) / (T i : ℝ)) / N := by
    simp only [Finset.sum_add_distrib, add_div]
  rw [heq]
  linarith

/-- The first five actual sequential charges share a single window,
boundary shift, and conditional geometric radius. -/
theorem State.average_preRound_five_charges {n : ℕ}
    {G : SimpleGraph (Fin n)} (S : State G)
    {RG : G.RotationScheme} (hplanar : RG.IsPlanarMap)
    (τ : ℝ) (hτ : 0 < τ) (ρ : ℝ)
    (D N J base : ℕ) (hN : 0 < N) (hJ : 0 < J)
    (hNrho : (1 : ℝ) ≤ ρ * N)
    (hJrho : ((3 * (D + 1) : ℕ) : ℝ) ≤ ρ * J)
    (hD : ∀ x, S.supportConflict.degree x ≤ D)
    (hcompare : ∀ i : Fin N, ∀ x y, S.supportConflict.Adj x y →
      S.mass x ≤ S.mass y * 2 ^
        ryo.Planar.GapWindowChoice.exponent base
          (ryo.Planar.BagRoundParameterChoice.required τ hτ D N (5 ^ J)) i)
    (hfirst : (((S.H.edgeFinset \ (S.cutLinks (S.lightPairs τ)).H.edgeFinset).card : ℕ) : ℝ) ≤
      ρ * ∑ x ∈ S.active, (S.mass x : ℝ)) :
    let req := ryo.Planar.BagRoundParameterChoice.required τ hτ D N (5 ^ J)
    let k := fun i : Fin N => ryo.Planar.GapWindowChoice.exponent base req i
    let B := fun i : Fin N => ryo.Planar.GapWindowChoice.upper base req i
    let T := fun i : Fin N => N * (2 * k i + 1)
    let Q := fun (i : Fin N) (s : Fin (T i)) => S.preRound τ (k i) (B i) (T i) s
    let R := fun (i : Fin N) (s : Fin (T i)) =>
      (Finset.range (ryo.Planar.ExceptionalActualCenters.scaleCount (Q i s))).biUnion
        (ryo.Planar.ExceptionalActualCenters.centers (Q i s) (5 ^ J) (2 ^ k i) (B i))
    let P := fun (i : Fin N) (s : Fin (T i)) => (Q i s).discard (R i s)
    let Z := fun i : Fin N =>
      (((S.cutLinks (S.lightPairs τ)).cutGap (k i) (B i)).markComparable (k i))
    let C := fun (i : Fin N) (s : Fin (T i)) =>
      (S.H.edgeFinset \ (Q i s).H.edgeFinset).card +
        (((Z i).active ∩ ryo.Planar.BinBoundary.logBoundaryBags (Z i) (T i) (k i) s).biUnion
          (Z i).bag).card +
      ((Q i s).H.edgeFinset \ (P i s).H.edgeFinset).card +
        (((Q i s).active ∩ R i s).biUnion (Q i s).bag).card
    let F := fun (i : Fin N) (s : Fin (T i)) (j : ℕ) =>
      ((P i s).H.edgeFinset \ ((P i s).discard
        (ryo.Planar.ExceptionalActualCenters.unstableCenters (Q i s) (P i s) j)).H.edgeFinset).card +
        (((P i s).active ∩ ryo.Planar.ExceptionalActualCenters.unstableCenters
          (Q i s) (P i s) j).biUnion (P i s).bag).card
    (∑ i : Fin N,
      (∑ s : Fin (T i),
        ((C i s : ℝ) + (∑ j ∈ Finset.range J, (F i s j : ℝ)) / J)) /
        (T i : ℝ)) / N ≤ 5 * ρ * ∑ x ∈ S.active, (S.mass x : ℝ) := by
  classical
  let req := ryo.Planar.BagRoundParameterChoice.required τ hτ D N (5 ^ J)
  let k : Fin N → ℕ := fun i => ryo.Planar.GapWindowChoice.exponent base req i
  let B : Fin N → ℕ := fun i => ryo.Planar.GapWindowChoice.upper base req i
  let T : Fin N → ℕ := fun i => N * (2 * k i + 1)
  let Q : (i : Fin N) → Fin (T i) → State G :=
    fun i s => S.preRound τ (k i) (B i) (T i) s
  let R : (i : Fin N) → Fin (T i) → Finset (Fin n) := fun i s =>
    (Finset.range (ryo.Planar.ExceptionalActualCenters.scaleCount (Q i s))).biUnion
      (ryo.Planar.ExceptionalActualCenters.centers (Q i s) (5 ^ J) (2 ^ k i) (B i))
  let P : (i : Fin N) → Fin (T i) → State G := fun i s => (Q i s).discard (R i s)
  let Z : Fin N → State G := fun i =>
    (((S.cutLinks (S.lightPairs τ)).cutGap (k i) (B i)).markComparable (k i))
  let C : (i : Fin N) → Fin (T i) → ℕ := fun i s =>
    (S.H.edgeFinset \ (Q i s).H.edgeFinset).card +
      (((Z i).active ∩ ryo.Planar.BinBoundary.logBoundaryBags (Z i) (T i) (k i) s).biUnion
        (Z i).bag).card +
    ((Q i s).H.edgeFinset \ (P i s).H.edgeFinset).card +
      (((Q i s).active ∩ R i s).biUnion (Q i s).bag).card
  let F : (i : Fin N) → Fin (T i) → ℕ → ℕ := fun i s j =>
    ((P i s).H.edgeFinset \ ((P i s).discard
      (ryo.Planar.ExceptionalActualCenters.unstableCenters (Q i s) (P i s) j)).H.edgeFinset).card +
      (((P i s).active ∩ ryo.Planar.ExceptionalActualCenters.unstableCenters
        (Q i s) (P i s) j).biUnion (P i s).bag).card
  have hT : ∀ i, 0 < T i := by
    intro i
    exact Nat.mul_pos hN (by dsimp [k]; omega)
  have hfour : (∑ i : Fin N,
      (∑ s : Fin (T i), (C i s : ℝ)) / (T i : ℝ)) / N ≤
      4 * ρ * ∑ x ∈ S.active, (S.mass x : ℝ) := by
    convert S.average_preRound_four_charges hplanar τ hτ ρ D N (5 ^ J) base
      hN hNrho hD hcompare hfirst using 1
    dsimp only [C, Z, Q, P, R, T, k, B, req, State.preRound]
    simp only [Nat.add_assoc]
  have hfifth : ∀ (i : Fin N) (s : Fin (T i)),
      (∑ j ∈ Finset.range J, (F i s j : ℝ)) / J ≤
        ρ * ∑ x ∈ S.active, (S.mass x : ℝ) := by
    intro i s
    convert ryo.Planar.ExceptionalActualCenters.preRound_average_unstable_discard_cost
      S τ (k i) (B i) (T i) s D J hJ ρ hJrho hD (hcompare i) using 1
  exact average_nested_five_charges hN T hT J C F ρ
    (∑ x ∈ S.active, (S.mass x : ℝ)) hfour hfifth

end ryo.Planar.BagState
end Unit257
section Unit258
-- ryo.TargetJointFiveCharges
open Finset SimpleGraph
open scoped Classical BigOperators
namespace ryo.Planar.TargetChoice
open ryo.Planar.BagState

/-- The actual first-five-stage charges obey their mean bound under the
common finite seed, not just after graph-dependent parameter selection. -/
theorem first_five_charges_under_joint_seed
    {n : ℕ} {G : SimpleGraph (Fin n)}
    (S : State G) {RG : G.RotationScheme} (hplanar : RG.IsPlanarMap)
    (τ : ℝ) (hτ : 0 < τ) (ρ : ℝ)
    (D N J base m : ℕ) (hN : 0 < N) (hJ : 0 < J)
    (hNrho : (1 : ℝ) ≤ ρ * N)
    (hJrho : ((3 * (D + 1) : ℕ) : ℝ) ≤ ρ * J)
    (hD : ∀ x, S.supportConflict.degree x ≤ D)
    (hcompare : ∀ i : Fin N, ∀ x y, S.supportConflict.Adj x y →
      S.mass x ≤ S.mass y * 2 ^
        ryo.Planar.GapWindowChoice.exponent base
          (ryo.Planar.BagRoundParameterChoice.required τ hτ D N (5 ^ J)) i)
    (hfirst : (((S.H.edgeFinset \ (S.cutLinks (S.lightPairs τ)).H.edgeFinset).card : ℕ) : ℝ) ≤
      ρ * ∑ x ∈ S.active, (S.mass x : ℝ)) :
    let req := ryo.Planar.BagRoundParameterChoice.required τ hτ D N (5 ^ J)
    let k := fun i : Fin N => ryo.Planar.GapWindowChoice.exponent base req i
    let B := fun i : Fin N => ryo.Planar.GapWindowChoice.upper base req i
    let T := fun i : Fin N => N * (2 * k i + 1)
    let Q := fun (i : Fin N) (s : Fin (T i)) => S.preRound τ (k i) (B i) (T i) s
    let R := fun (i : Fin N) (s : Fin (T i)) =>
      (Finset.range (ryo.Planar.ExceptionalActualCenters.scaleCount (Q i s))).biUnion
        (ryo.Planar.ExceptionalActualCenters.centers (Q i s) (5 ^ J) (2 ^ k i) (B i))
    let P := fun (i : Fin N) (s : Fin (T i)) => (Q i s).discard (R i s)
    let Z := fun i : Fin N =>
      (((S.cutLinks (S.lightPairs τ)).cutGap (k i) (B i)).markComparable (k i))
    let C := fun (i : Fin N) (s : Fin (T i)) =>
      (S.H.edgeFinset \ (Q i s).H.edgeFinset).card +
        (((Z i).active ∩ ryo.Planar.BinBoundary.logBoundaryBags
          (Z i) (T i) (k i) s).biUnion (Z i).bag).card +
      ((Q i s).H.edgeFinset \ (P i s).H.edgeFinset).card +
        (((Q i s).active ∩ R i s).biUnion (Q i s).bag).card
    let F := fun (i : Fin N) (s : Fin (T i)) (j : ℕ) =>
      ((P i s).H.edgeFinset \ ((P i s).discard
        (ryo.Planar.ExceptionalActualCenters.unstableCenters
          (Q i s) (P i s) j)).H.edgeFinset).card +
        (((P i s).active ∩ ryo.Planar.ExceptionalActualCenters.unstableCenters
          (Q i s) (P i s) j).biUnion (P i s).bag).card
    (∑ u : JointSeed N J m T,
      jointSeedWeight u * ((C u.1 u.2.1 : ℝ) + (F u.1 u.2.1 u.2.2.1 : ℝ))) ≤
      5 * ρ * ∑ x ∈ S.active, (S.mass x : ℝ) := by
  classical
  let req := ryo.Planar.BagRoundParameterChoice.required τ hτ D N (5 ^ J)
  let k := fun i : Fin N => ryo.Planar.GapWindowChoice.exponent base req i
  let B := fun i : Fin N => ryo.Planar.GapWindowChoice.upper base req i
  let T := fun i : Fin N => N * (2 * k i + 1)
  let Q := fun (i : Fin N) (s : Fin (T i)) => S.preRound τ (k i) (B i) (T i) s
  let R := fun (i : Fin N) (s : Fin (T i)) =>
    (Finset.range (ryo.Planar.ExceptionalActualCenters.scaleCount (Q i s))).biUnion
      (ryo.Planar.ExceptionalActualCenters.centers (Q i s) (5 ^ J) (2 ^ k i) (B i))
  let P := fun (i : Fin N) (s : Fin (T i)) => (Q i s).discard (R i s)
  let Z := fun i : Fin N =>
    (((S.cutLinks (S.lightPairs τ)).cutGap (k i) (B i)).markComparable (k i))
  let C : (i : Fin N) → Fin (T i) → ℕ := fun i s =>
    (S.H.edgeFinset \ (Q i s).H.edgeFinset).card +
      (((Z i).active ∩ ryo.Planar.BinBoundary.logBoundaryBags
        (Z i) (T i) (k i) s).biUnion (Z i).bag).card +
    ((Q i s).H.edgeFinset \ (P i s).H.edgeFinset).card +
      (((Q i s).active ∩ R i s).biUnion (Q i s).bag).card
  let F : (i : Fin N) → Fin (T i) → ℕ → ℕ := fun i s j =>
    ((P i s).H.edgeFinset \ ((P i s).discard
      (ryo.Planar.ExceptionalActualCenters.unstableCenters
        (Q i s) (P i s) j)).H.edgeFinset).card +
      (((P i s).active ∩ ryo.Planar.ExceptionalActualCenters.unstableCenters
        (Q i s) (P i s) j).biUnion (P i s).bag).card
  have hraw := S.average_preRound_five_charges hplanar τ hτ ρ D N J base
    hN hJ hNrho hJrho hD hcompare hfirst
  change (∑ u : JointSeed N J m T,
    jointSeedWeight u * ((C u.1 u.2.1 : ℝ) +
      (F u.1 u.2.1 u.2.2.1 : ℝ))) ≤
    5 * ρ * ∑ x ∈ S.active, (S.mass x : ℝ)
  change (∑ i : Fin N,
    (∑ s : Fin (T i),
      ((C i s : ℝ) + (∑ j ∈ Finset.range J, (F i s j : ℝ)) / J)) /
        (T i : ℝ)) / N ≤
    5 * ρ * ∑ x ∈ S.active, (S.mass x : ℝ) at hraw
  have hEq := jointSeed_five_charges_eq_nested (T := T) (m := m) hJ
    (fun i s => (C i s : ℝ)) (fun i s j => (F i s j : ℝ))
  rw [hEq]
  convert hraw using 1
  have hlocal (i : Fin N) (s : Fin (T i)) :
      (∑ j : Fin J, (F i s j : ℝ)) =
      ∑ j ∈ Finset.range J, (F i s j : ℝ) := by
    exact Fin.sum_univ_eq_sum_range (fun j => (F i s j : ℝ)) J
  simp_rw [hlocal]
end TargetChoice
end Planar
end ryo
end Unit258
section Unit259
-- ryo.TargetJointSixthAll
open Finset SimpleGraph
open scoped Classical BigOperators
namespace ryo.Planar.TargetChoice
open ryo.Planar.BagState
open ryo.Planar.ExceptionalActualCenters

/-- The actual sixth discard charge for a common public mask. -/
noncomputable def jointSixthCost
    {n N J m : ℕ} (g : AtlasA.Graph n)
    (S : State (ryo.PlaneDrawingBridge.graph g))
    (τ ρ : ℝ) (D : ℕ) (k B T : Fin N → ℕ)
    (hU : ∀ (i : Fin N) (s : Fin (T i)),
      Finset.univ.image (fun z : Fin n =>
        (Nat.log2 (S.mass z) + s.val) / T i) ⊆ Finset.range m)
    (i : Fin N) (s : Fin (T i)) (j : Fin J)
    (bits : Finset (Fin m)) : ℝ := by
  let Q := S.preRound τ (k i) (B i) (T i) s
  let P := Q.discard ((Finset.range (scaleCount Q)).biUnion
    (centers Q (5 ^ J) (2 ^ k i) (B i)))
  let Z := P.discard (unstableCenters Q P j.val)
  let bin : Fin n → ℕ := fun z => (Nat.log2 (S.mass z) + s.val) / T i
  let U := Finset.univ.image bin
  let mask := restrictBinMask U (Finset.range m) (hU i s)
    (finRangeMaskEquiv m bits)
  let bit := finiteBinBits U mask
  let R₀ := eligibleZeroSources Q Z (5 ^ j.val) bin bit
  let choice := highestTargets Q (5 ^ j.val) bin bit
  let a := 3 * 2 ^ (2 * (D + 1)) * (3 * (D + 1))
  let F := 2 ^ (2 * a + (3 * (D + 1)) * (D + 1))
  let small := smallSources Q R₀ choice ρ F
  exact (((Z.H.edgeFinset \ (Z.discard small).H.edgeFinset).card +
    ((Z.active ∩ small).biUnion Z.bag).card : ℕ) : ℝ)

/-- Actual first-five charge as a function of the common seed. -/
noncomputable def jointFiveCost
    {n N J m : ℕ} (g : AtlasA.Graph n)
    (S : State (ryo.PlaneDrawingBridge.graph g))
    (τ : ℝ) (k B T : Fin N → ℕ)
    (u : JointSeed N J m T) : ℝ := by
  let i := u.1
  let s := u.2.1
  let j := u.2.2.1
  let Q := S.preRound τ (k i) (B i) (T i) s
  let R := (Finset.range (scaleCount Q)).biUnion
    (centers Q (5 ^ J) (2 ^ k i) (B i))
  let P := Q.discard R
  let Z := (((S.cutLinks (S.lightPairs τ)).cutGap (k i) (B i)).markComparable (k i))
  let C := (S.H.edgeFinset \ Q.H.edgeFinset).card +
    (((Z.active ∩ ryo.Planar.BinBoundary.logBoundaryBags
      Z (T i) (k i) s).biUnion Z.bag).card) +
    (Q.H.edgeFinset \ P.H.edgeFinset).card +
    (((Q.active ∩ R).biUnion Q.bag).card)
  let F := (P.H.edgeFinset \ (P.discard (unstableCenters Q P j.val)).H.edgeFinset).card +
    (((P.active ∩ unstableCenters Q P j.val).biUnion P.bag).card)
  exact (C : ℝ) + (F : ℝ)

end ryo.Planar.TargetChoice
end Unit259
section Unit260
-- ryo.TargetPhysicalJointAll
open Finset SimpleGraph
open scoped Classical BigOperators
namespace ryo.Planar.TargetChoice
open ryo.Planar.BagState
open ryo.Planar.ExceptionalActualCenters
open ryo.Planar.ChoiceFamily

/-- One actual sixth-stage output family works for all nonnegative residual weights. -/
theorem exists_weight_uniform_joint_sixth_all_parameters_physical
    {n N J m : ℕ} (g : AtlasA.Graph n) (hg : AtlasA.simple g)
    (hp : AtlasA.plane g)
    (S : State (ryo.PlaneDrawingBridge.graph g))
    (τ ρ : ℝ) (hτ : 0 < τ) (hρ : 0 < ρ)
    (D : ℕ) (k B T : Fin N → ℕ)
    (hN : 0 < N) (hJ : 0 < J)
    (hT : ∀ i, 0 < T i) (hk : ∀ i, k i < T i)
    (hstrong : ∀ (i : Fin N) (j : Fin J),
      2 ^ T i * (2 ^ k i) ^ (5 ^ j.val) < B i)
    (hD : ∀ x, S.supportConflict.degree x ≤ D)
    (hcompare : ∀ (i : Fin N) x y, S.supportConflict.Adj x y →
      S.mass x ≤ S.mass y * 2 ^ k i)
    (hmarkCompare : ∀ (i : Fin N) x y, S.marked.Adj x y →
      S.mass x ≤ S.mass y * 2 ^ k i)
    (K t kp : (i : Fin N) → Fin J → ℕ)
    (hK : ∀ i j, (2 ^ k i : ℝ) ≤ (K i j : ℝ) * τ)
    (ht : ∀ i j,
      let a := 3 * 2 ^ (2 * (D + 1)) * (3 * (D + 1))
      let F := 2 ^ (2 * a + (3 * (D + 1)) * (D + 1))
      ((2 ^ T i * F : ℕ) : ℝ) ≤ ρ * (t i j : ℝ))
    (hOld : ∀ i j, 2 ^ k i ≤ 2 ^ kp i j)
    (hTarget : ∀ i j, t i j ≤ 2 ^ kp i j)
    (hGroup : ∀ i j, (2 ^ k i) ^ (5 ^ j.val) * K i j *
      ryo.TargetCapacity.ballCapacity (D + K i j) (5 ^ j.val) ≤ 2 ^ kp i j)
    (hConflict : ∀ i j,
      let C := (2 ^ k i) ^ (5 ^ j.val) * K i j *
        ryo.TargetCapacity.ballCapacity (D + K i j) (5 ^ j.val)
      let H := max (C * (2 ^ k i) * t i j)
        (max (C * (2 ^ k i)) (max ((2 ^ k i) * t i j) (2 ^ k i)))
      H ≤ 2 ^ kp i j)
    (hU : ∀ (i : Fin N) (s : Fin (T i)),
      Finset.univ.image (fun z : Fin n =>
        (Nat.log2 (S.mass z) + s.val) / T i) ⊆ Finset.range m)
    : ∃ M : (i : Fin N) → Fin (T i) → Fin J → Finset (Fin m) →
        State (ryo.PlaneDrawingBridge.graph g),
      (∀ i s j bits, jointSixthPhysicalInvariant g S τ ρ D k B T hU K t kp
        i s j bits (M i s j bits)) ∧
      ∀ (weight : Fin n × Fin n → ℝ), (∀ e, 0 ≤ weight e) →
      (∑ u : JointSeed N J m T, jointSeedWeight u *
        (jointSixthCost g S τ ρ D k B T hU u.1 u.2.1 u.2.2.1 u.2.2.2 +
          ∑ e : Fin n × Fin n,
            if (M u.1 u.2.1 u.2.2.1 u.2.2.2).UnmarkedCrossEdge e.1 e.2
              then weight e else 0)) ≤
        ρ * ∑ x ∈ S.active, (S.mass x : ℝ) +
          (15 / 16 : ℝ) * ∑ e : Fin n × Fin n, weight e := by
  classical
  let A : (Fin n × Fin n → ℝ) → ℝ := fun weight =>
    ρ * ∑ x ∈ S.active, (S.mass x : ℝ) +
      (15 / 16 : ℝ) * ∑ e : Fin n × Fin n, weight e
  have hlocal : ∀ (i : Fin N) (s : Fin (T i)) (j : Fin J),
      ∃ M : Finset (Fin m) → State (ryo.PlaneDrawingBridge.graph g),
        (∀ bits, jointSixthPhysicalInvariant g S τ ρ D k B T hU K t kp
          i s j bits (M bits)) ∧
        ∀ (weight : Fin n × Fin n → ℝ), (∀ e, 0 ≤ weight e) →
        (∑ bits : Finset (Fin m),
          (jointSixthCost g S τ ρ D k B T hU i s j bits +
            ∑ e : Fin n × Fin n,
              if (M bits).UnmarkedCrossEdge e.1 e.2 then weight e else 0)) ≤
          (Fintype.card (Finset (Fin m)) : ℝ) * A weight := by
    intro i s j
    obtain ⟨M, hpoint, hcover, hphysical, hmarks, hmean⟩ :=
      exists_weight_uniform_normalized_sixth_jointmask_distribution_physical g hg hp S τ hτ
        (k i) (B i) (T i) s (hT i) (hk i) J j.val D (K i j) j.isLt
        hD (hcompare i) (hmarkCompare i) (hK i j) (hstrong i j)
        ρ hρ (t i j) (ht i j) (kp i j) (hOld i j) (hTarget i j)
        (hGroup i j) (hConflict i j) m (hU i s)
    refine ⟨M, ?_, ?_⟩
    · intro bits
      rcases hpoint bits with ⟨hH, hD, hC, hM, hR⟩
      exact ⟨⟨hH, hD, hC, hM, hR, hcover bits⟩, hphysical bits, hmarks bits⟩
    · intro weight hw
      have hmass := S.preRound_total_mass_le τ (k i) (B i) (T i) s
      have hρmass : ρ * ∑ x ∈ (S.preRound τ (k i) (B i) (T i) s).active,
          (((S.preRound τ (k i) (B i) (T i) s).mass x : ℝ)) ≤
          ρ * ∑ x ∈ S.active, (S.mass x : ℝ) :=
        mul_le_mul_of_nonneg_left hmass hρ.le
      have hbound :
          (∑ bits : Finset (Fin m),
            (jointSixthCost g S τ ρ D k B T hU i s j bits +
              ∑ e : Fin n × Fin n,
                if (M bits).UnmarkedCrossEdge e.1 e.2 then weight e else 0)) /
            (Fintype.card (Finset (Fin m)) : ℝ) ≤ A weight := by
        dsimp [A, jointSixthCost] at *
        exact (hmean weight hw).trans (by
          simpa only [add_comm] using
            (add_le_add_right hρmass ((15 / 16 : ℝ) *
              ∑ e : Fin n × Fin n, weight e)))
      have hc : (0 : ℝ) < (Fintype.card (Finset (Fin m)) : ℝ) := by positivity
      simpa only [mul_comm] using (div_le_iff₀ hc).mp hbound
  choose M hpoint hmean using hlocal
  refine ⟨M, ?_, ?_⟩
  · intro i s j bits
    exact hpoint i s j bits
  · intro weight hw
    exact jointSeed_expectation_le_of_bit_means hN hJ hT
      (fun u => jointSixthCost g S τ ρ D k B T hU u.1 u.2.1 u.2.2.1 u.2.2.2 +
        ∑ e : Fin n × Fin n,
          if (M u.1 u.2.1 u.2.2.1 u.2.2.2).UnmarkedCrossEdge e.1 e.2
            then weight e else 0) (A weight) (fun i s j => hmean i s j weight hw)

end ryo.Planar.TargetChoice
end Unit260
section Unit263
-- ryo.TargetRoundEdgeCharge
open Finset SimpleGraph
open scoped Classical BigOperators
namespace ryo.Planar.TargetChoice

/-- Edge losses across successive snapshots are subadditive even without
assuming the snapshots are nested. -/
theorem card_sdiff_triangle {α : Type*} [DecidableEq α]
    (A B C : Finset α) :
    (A \ C).card ≤ (A \ B).card + (B \ C).card := by
  have hsub : A \ C ⊆ (A \ B) ∪ (B \ C) := by
    intro x hx
    obtain ⟨hA, hC⟩ := Finset.mem_sdiff.mp hx
    by_cases hB : x ∈ B
    · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hB, hC⟩)
    · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hA, hB⟩)
  exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)

/-- The four edge-deletion pieces in an actual six-stage round dominate
its total edge loss, independently of any mass or planar estimate. -/
theorem round_edge_loss_le_four_charges {n : ℕ}
    {G : SimpleGraph (Fin n)}
    (S Q P Z M : ryo.Planar.BagState.State G)
    (small : Finset (Fin n))
    (hM : M.H = (Z.discard small).H) :
    (S.H.edgeFinset \ M.H.edgeFinset).card ≤
      (S.H.edgeFinset \ Q.H.edgeFinset).card +
      (Q.H.edgeFinset \ P.H.edgeFinset).card +
      (P.H.edgeFinset \ Z.H.edgeFinset).card +
      (Z.H.edgeFinset \ (Z.discard small).H.edgeFinset).card := by
  classical
  have h₁ := card_sdiff_triangle S.H.edgeFinset Q.H.edgeFinset M.H.edgeFinset
  have h₂ := card_sdiff_triangle Q.H.edgeFinset P.H.edgeFinset M.H.edgeFinset
  have h₃ := card_sdiff_triangle P.H.edgeFinset Z.H.edgeFinset M.H.edgeFinset
  rw [hM] at h₁ h₂ h₃ ⊢
  omega

/-- The four discard stages also account for every original vertex that
leaves the active bags, even when the final state merges surviving bags. -/
theorem round_vertex_loss_le_four_charges {n : ℕ}
    {G : SimpleGraph (Fin n)}
    (S Z₀ Q P Z M : ryo.Planar.BagState.State G)
    (boundary R unstable small : Finset (Fin n))
    (hstart : S.active.biUnion S.bag = Z₀.active.biUnion Z₀.bag)
    (hQ : Q = Z₀.discard boundary)
    (hP : P = Q.discard R)
    (hZ : Z = P.discard unstable)
    (hcover : (Z.discard small).active.biUnion (Z.discard small).bag ⊆
      M.active.biUnion M.bag) :
    ((S.active.biUnion S.bag) \ (M.active.biUnion M.bag)).card ≤
      ((Z₀.active ∩ boundary).biUnion Z₀.bag).card +
      ((Q.active ∩ R).biUnion Q.bag).card +
      ((P.active ∩ unstable).biUnion P.bag).card +
      ((Z.active ∩ small).biUnion Z.bag).card := by
  classical
  have h₁ := card_sdiff_triangle (S.active.biUnion S.bag)
    (Q.active.biUnion Q.bag) (M.active.biUnion M.bag)
  have h₂ := card_sdiff_triangle (Q.active.biUnion Q.bag)
    (P.active.biUnion P.bag) (M.active.biUnion M.bag)
  have h₃ := card_sdiff_triangle (P.active.biUnion P.bag)
    (Z.active.biUnion Z.bag) (M.active.biUnion M.bag)
  have hlast : ((Z.active.biUnion Z.bag) \ (M.active.biUnion M.bag)).card ≤
      ((Z.active.biUnion Z.bag) \
        ((Z.discard small).active.biUnion (Z.discard small).bag)).card := by
    apply Finset.card_le_card
    intro x hx
    obtain ⟨hxZ, hxM⟩ := Finset.mem_sdiff.mp hx
    exact Finset.mem_sdiff.mpr ⟨hxZ, fun hy => hxM (hcover hy)⟩
  have hq_loss : ((S.active.biUnion S.bag) \
      (Q.active.biUnion Q.bag)).card =
      ((Z₀.active ∩ boundary).biUnion Z₀.bag).card := by
    rw [hstart, hQ, Z₀.discard_covered_sdiff]
  have hp_loss : ((Q.active.biUnion Q.bag) \
      (P.active.biUnion P.bag)).card =
      ((Q.active ∩ R).biUnion Q.bag).card := by
    rw [hP, Q.discard_covered_sdiff]
  have hz_loss : ((P.active.biUnion P.bag) \
      (Z.active.biUnion Z.bag)).card =
      ((P.active ∩ unstable).biUnion P.bag).card := by
    rw [hZ, P.discard_covered_sdiff]
  rw [hq_loss] at h₁
  rw [hp_loss] at h₂
  rw [hz_loss] at h₃
  rw [Z.discard_covered_sdiff] at hlast
  omega

end ryo.Planar.TargetChoice
end Unit263
section Unit264
-- ryo.TargetJointEdgeLoss
open Finset SimpleGraph
open scoped Classical BigOperators
namespace ryo.Planar.TargetChoice
open ryo.Planar.BagState
open ryo.Planar.ExceptionalActualCenters

/-- The same six charges pay for both deleted original edges and original
vertices removed from active bags. The two costs use disjoint charge terms. -/
theorem jointSixth_total_edge_vertex_loss_le_charges
    {n N J m : ℕ} (g : AtlasA.Graph n)
    (S : State (ryo.PlaneDrawingBridge.graph g))
    (τ ρ : ℝ) (D : ℕ) (k B T : Fin N → ℕ)
    (hU : ∀ (i : Fin N) (s : Fin (T i)),
      Finset.univ.image (fun z : Fin n =>
        (Nat.log2 (S.mass z) + s.val) / T i) ⊆ Finset.range m)
    (K t kp : (i : Fin N) → Fin J → ℕ)
    (i : Fin N) (s : Fin (T i)) (j : Fin J) (bits : Finset (Fin m))
    (M : State (ryo.PlaneDrawingBridge.graph g))
    (hInv : jointSixthInvariant g S τ ρ D k B T hU K t kp i s j bits M) :
    (((S.H.edgeFinset \ M.H.edgeFinset).card +
      ((S.active.biUnion S.bag) \ (M.active.biUnion M.bag)).card : ℕ) : ℝ) ≤
      jointFiveCost g S τ k B T ⟨i, s, j, bits⟩ +
        jointSixthCost g S τ ρ D k B T hU i s j bits := by
  classical
  let Z₀ := (((S.cutLinks (S.lightPairs τ)).cutGap (k i) (B i)).markComparable (k i))
  let boundary := ryo.Planar.BinBoundary.logBoundaryBags Z₀ (T i) (k i) s
  let Q := S.preRound τ (k i) (B i) (T i) s
  let R := (Finset.range (scaleCount Q)).biUnion
    (centers Q (5 ^ J) (2 ^ k i) (B i))
  let P := Q.discard R
  let unstable := unstableCenters Q P j.val
  let Z := P.discard unstable
  let bin : Fin n → ℕ := fun z => (Nat.log2 (S.mass z) + s.val) / T i
  let U := Finset.univ.image bin
  let mask := restrictBinMask U (Finset.range m) (hU i s)
    (finRangeMaskEquiv m bits)
  let small := smallSources Q
    (eligibleZeroSources Q Z (5 ^ j.val) bin (finiteBinBits U mask))
    (highestTargets Q (5 ^ j.val) bin (finiteBinBits U mask)) ρ
    (2 ^ (2 * (3 * 2 ^ (2 * (D + 1)) * (3 * (D + 1))) +
      (3 * (D + 1)) * (D + 1)))
  have hM : M.H = (Z.discard small).H := hInv.1
  have hCover : CoversActiveBags (Z.discard small) M := hInv.2.2.2.2.2
  have hStart : S.active.biUnion S.bag = Z₀.active.biUnion Z₀.bag := rfl
  have hEdge := round_edge_loss_le_four_charges S Q P Z M small hM
  have hVertex := round_vertex_loss_le_four_charges S Z₀ Q P Z M
    boundary R unstable small hStart rfl rfl rfl hCover
  let a : ℕ := (S.H.edgeFinset \ Q.H.edgeFinset).card +
    (((Z₀.active ∩ boundary).biUnion Z₀.bag).card) +
    (Q.H.edgeFinset \ P.H.edgeFinset).card +
    (((Q.active ∩ R).biUnion Q.bag).card)
  let b : ℕ := (P.H.edgeFinset \ Z.H.edgeFinset).card +
    (((P.active ∩ unstable).biUnion P.bag).card)
  let c : ℕ := (Z.H.edgeFinset \ (Z.discard small).H.edgeFinset).card +
    (((Z.active ∩ small).biUnion Z.bag).card)
  change (((S.H.edgeFinset \ M.H.edgeFinset).card +
    ((S.active.biUnion S.bag) \ (M.active.biUnion M.bag)).card : ℕ) : ℝ) ≤
    (a : ℝ) + (b : ℝ) + (c : ℝ)
  have hnat : (S.H.edgeFinset \ M.H.edgeFinset).card +
      ((S.active.biUnion S.bag) \ (M.active.biUnion M.bag)).card ≤ a + b + c := by
    dsimp only [a, b, c]
    omega
  exact_mod_cast hnat

/-- The joint six-charge bound pays for edge deletion, vertex set-aside and
the remaining weighted unmarked links simultaneously. -/
theorem joint_expected_edge_vertex_loss_le_of_six_charges
    {n N J m : ℕ} (g : AtlasA.Graph n)
    (S : State (ryo.PlaneDrawingBridge.graph g))
    (τ ρ : ℝ) (D : ℕ) (k B T : Fin N → ℕ)
    (hU : ∀ (i : Fin N) (s : Fin (T i)),
      Finset.univ.image (fun z : Fin n =>
        (Nat.log2 (S.mass z) + s.val) / T i) ⊆ Finset.range m)
    (K t kp : (i : Fin N) → Fin J → ℕ)
    (hN : 0 < N) (hJ : 0 < J) (hT : ∀ i, 0 < T i)
    (M : (i : Fin N) → Fin (T i) → Fin J → Finset (Fin m) →
      State (ryo.PlaneDrawingBridge.graph g))
    (hInv : ∀ i s j bits,
      jointSixthInvariant g S τ ρ D k B T hU K t kp i s j bits (M i s j bits))
    (weight : Fin n × Fin n → ℝ) (A : ℝ)
    (hcharges :
      (∑ u : JointSeed N J m T, jointSeedWeight u *
        (jointFiveCost g S τ k B T u +
          jointSixthCost g S τ ρ D k B T hU u.1 u.2.1 u.2.2.1 u.2.2.2 +
          ∑ e : Fin n × Fin n,
            if (M u.1 u.2.1 u.2.2.1 u.2.2.2).UnmarkedCrossEdge e.1 e.2
              then weight e else 0)) ≤ A) :
    (∑ u : JointSeed N J m T, jointSeedWeight u *
      (((((S.H.edgeFinset \ (M u.1 u.2.1 u.2.2.1 u.2.2.2).H.edgeFinset).card +
        ((S.active.biUnion S.bag) \
          ((M u.1 u.2.1 u.2.2.1 u.2.2.2).active.biUnion
            (M u.1 u.2.1 u.2.2.1 u.2.2.2).bag)).card : ℕ) : ℝ) +
        ∑ e : Fin n × Fin n,
          if (M u.1 u.2.1 u.2.2.1 u.2.2.2).UnmarkedCrossEdge e.1 e.2
            then weight e else 0))) ≤ A := by
  apply le_trans (Finset.sum_le_sum ?_) hcharges
  intro u _
  apply mul_le_mul_of_nonneg_left _ (jointSeedWeight_pos hN hJ hT u).le
  have hpoint := jointSixth_total_edge_vertex_loss_le_charges g S τ ρ D k B T hU
    K t kp u.1 u.2.1 u.2.2.1 u.2.2.2
    (M u.1 u.2.1 u.2.2.1 u.2.2.2)
    (hInv u.1 u.2.1 u.2.2.1 u.2.2.2)
  linarith

end ryo.Planar.TargetChoice
end Unit264
section Unit266
-- ryo.TargetPhysicalFullyUniform
open Finset SimpleGraph
open scoped Classical BigOperators
namespace ryo.Planar.TargetChoice
open ryo.Planar.BagState
open ryo.Planar.ExceptionalActualCenters

/-- The six-charge law with numerical parameters fixed independently of the input graph. -/
theorem fixed_weight_uniform_joint_actual_six_charge_bound_physical
    {n N J : ℕ} (g : AtlasA.Graph n) (hg : AtlasA.simple g)
    (hp : AtlasA.plane g)
    (S : State (ryo.PlaneDrawingBridge.graph g))
    {RG : (ryo.PlaneDrawingBridge.graph g).RotationScheme}
    (hplanar : RG.IsPlanarMap)
    (τ ρ : ℝ) (hτ : 0 < τ) (hρ : 0 < ρ)
    (D base : ℕ) (hN : 0 < N) (hJ : 0 < J)
    (hNrho : (1 : ℝ) ≤ ρ * N)
    (hJrho : ((3 * (D + 1) : ℕ) : ℝ) ≤ ρ * J)
    (hD : ∀ x, S.supportConflict.degree x ≤ D)
    (hcompare₀ : ∀ x y, S.supportConflict.Adj x y →
      S.mass x ≤ S.mass y * 2 ^ base)
    (hmarkCompare₀ : ∀ x y, S.marked.Adj x y →
      S.mass x ≤ S.mass y * 2 ^ base)
    (hfirst : (((S.H.edgeFinset \ (S.cutLinks (S.lightPairs τ)).H.edgeFinset).card : ℕ) : ℝ) ≤
      ρ * ∑ x ∈ S.active, (S.mass x : ℝ))
    (K t kp : (i : Fin N) → Fin J → ℕ) :
    let req := ryo.Planar.BagRoundParameterChoice.required τ hτ D N (5 ^ J)
    let k := fun i : Fin N => ryo.Planar.GapWindowChoice.exponent base req i
    let B := fun i : Fin N => ryo.Planar.GapWindowChoice.upper base req i
    let T := fun i : Fin N => N * (2 * k i + 1)
    ∀ (hK : ∀ i j, (2 ^ k i : ℝ) ≤ (K i j : ℝ) * τ)
    (ht : ∀ i j,
      let a := 3 * 2 ^ (2 * (D + 1)) * (3 * (D + 1))
      let F := 2 ^ (2 * a + (3 * (D + 1)) * (D + 1))
      ((2 ^ T i * F : ℕ) : ℝ) ≤ ρ * (t i j : ℝ))
    (hOld : ∀ i j, 2 ^ k i ≤ 2 ^ kp i j)
    (hTarget : ∀ i j, t i j ≤ 2 ^ kp i j)
    (hGroup : ∀ i j, (2 ^ k i) ^ (5 ^ j.val) * K i j *
      ryo.TargetCapacity.ballCapacity (D + K i j) (5 ^ j.val) ≤ 2 ^ kp i j)
    (hConflict : ∀ i j,
      let C := (2 ^ k i) ^ (5 ^ j.val) * K i j *
        ryo.TargetCapacity.ballCapacity (D + K i j) (5 ^ j.val)
      let H := max (C * (2 ^ k i) * t i j)
        (max (C * (2 ^ k i)) (max ((2 ^ k i) * t i j) (2 ^ k i)))
      H ≤ 2 ^ kp i j),
    let m := n * (n + 1) + Finset.univ.sup T + 1
    let hU : ∀ (i : Fin N) (s : Fin (T i)),
      Finset.univ.image (fun z : Fin n =>
        (Nat.log2 (S.mass z) + s.val) / T i) ⊆ Finset.range m :=
      all_shifted_bins_subset_joint_ambient S T
    ∃ M : (i : Fin N) → Fin (T i) → Fin J → Finset (Fin m) →
        State (ryo.PlaneDrawingBridge.graph g),
      (∀ i s j bits, jointSixthPhysicalInvariant g S τ ρ D k B T hU K t kp
        i s j bits (M i s j bits)) ∧
      ∀ (weight : Fin n × Fin n → ℝ), (∀ e, 0 ≤ weight e) →
      (∑ u : JointSeed N J m T, jointSeedWeight u *
        (jointFiveCost g S τ k B T u +
          jointSixthCost g S τ ρ D k B T hU u.1 u.2.1 u.2.2.1 u.2.2.2 +
          ∑ e : Fin n × Fin n,
            if (M u.1 u.2.1 u.2.2.1 u.2.2.2).UnmarkedCrossEdge e.1 e.2
              then weight e else 0)) ≤
        6 * ρ * ∑ x ∈ S.active, (S.mass x : ℝ) +
          (15 / 16 : ℝ) * ∑ e : Fin n × Fin n, weight e := by
  classical
  let req := ryo.Planar.BagRoundParameterChoice.required τ hτ D N (5 ^ J)
  let k : Fin N → ℕ := fun i => ryo.Planar.GapWindowChoice.exponent base req i
  let B : Fin N → ℕ := fun i => ryo.Planar.GapWindowChoice.upper base req i
  let T : Fin N → ℕ := fun i => N * (2 * k i + 1)
  dsimp only
  intro hK ht hOld hTarget hGroup hConflict
  let m := n * (n + 1) + Finset.univ.sup T + 1
  let hU : ∀ (i : Fin N) (s : Fin (T i)),
      Finset.univ.image (fun z : Fin n =>
        (Nat.log2 (S.mass z) + s.val) / T i) ⊆ Finset.range m :=
    all_shifted_bins_subset_joint_ambient S T
  have hwindow (i : Fin N) : 2 ^ base ≤ 2 ^ k i :=
    pow_le_pow_right₀ (by omega)
      (ryo.Planar.BagRoundParameterChoice.exponent_ge_base base req i)
  have hcompare : ∀ i : Fin N, ∀ x y, S.supportConflict.Adj x y →
      S.mass x ≤ S.mass y * 2 ^ k i := by
    intro i x y hxy
    exact (hcompare₀ x y hxy).trans
      (Nat.mul_le_mul_left (S.mass y) (hwindow i))
  have hmarkCompare : ∀ i : Fin N, ∀ x y, S.marked.Adj x y →
      S.mass x ≤ S.mass y * 2 ^ k i := by
    intro i x y hxy
    exact (hmarkCompare₀ x y hxy).trans
      (Nat.mul_le_mul_left (S.mass y) (hwindow i))
  have hT : ∀ i : Fin N, 0 < T i := fun _ => Nat.mul_pos hN (by omega)
  have hk : ∀ i : Fin N, k i < T i := by
    intro i
    have hle : 2 * k i + 1 ≤ T i :=
      Nat.le_mul_of_pos_left (2 * k i + 1) hN
    omega
  have hstrong : ∀ (i : Fin N) (j : Fin J),
      2 ^ T i * (2 ^ k i) ^ (5 ^ j.val) < B i := by
    intro i j
    have hbase := ryo.Planar.BagRoundParameterChoice.selected_strong_bin_gap
      τ hτ D N (5 ^ J) base i
    have hjle : 5 ^ j.val ≤ 5 ^ J := pow_le_pow_right₀ (by omega) j.isLt.le
    have hpow : (2 ^ k i) ^ (5 ^ j.val) ≤ (2 ^ k i) ^ (5 ^ J) :=
      pow_le_pow_right₀ (Nat.one_le_two_pow) hjle
    exact (Nat.mul_le_mul_left _ hpow).trans_lt hbase
  obtain ⟨M, hpoint, hsixth⟩ :=
    exists_weight_uniform_joint_sixth_all_parameters_physical g hg hp S τ ρ hτ hρ D k B T
      hN hJ hT hk hstrong hD hcompare hmarkCompare K t kp
      hK ht hOld hTarget hGroup hConflict hU
  have hfive := first_five_charges_under_joint_seed S hplanar τ hτ ρ
    D N J base m hN hJ hNrho hJrho hD hcompare hfirst
  change (∑ u : JointSeed N J m T, jointSeedWeight u *
    jointFiveCost g S τ k B T u) ≤
      5 * ρ * ∑ x ∈ S.active, (S.mass x : ℝ) at hfive
  refine ⟨M, hpoint, ?_⟩
  intro weight hw
  have hsum :
      (∑ u : JointSeed N J m T, jointSeedWeight u *
        (jointFiveCost g S τ k B T u +
          jointSixthCost g S τ ρ D k B T hU u.1 u.2.1 u.2.2.1 u.2.2.2 +
          ∑ e : Fin n × Fin n,
            if (M u.1 u.2.1 u.2.2.1 u.2.2.2).UnmarkedCrossEdge e.1 e.2
              then weight e else 0)) =
        (∑ u : JointSeed N J m T, jointSeedWeight u *
          jointFiveCost g S τ k B T u) +
        (∑ u : JointSeed N J m T, jointSeedWeight u *
          (jointSixthCost g S τ ρ D k B T hU u.1 u.2.1 u.2.2.1 u.2.2.2 +
            ∑ e : Fin n × Fin n,
              if (M u.1 u.2.1 u.2.2.1 u.2.2.2).UnmarkedCrossEdge e.1 e.2
                then weight e else 0)) := by
    simp_rw [add_assoc, mul_add, Finset.sum_add_distrib]
  rw [hsum]
  linarith [hsixth weight hw]

end ryo.Planar.TargetChoice
end Unit266
section Unit267
-- ryo.TargetPhysicalReachability
open Finset SimpleGraph
open scoped Classical BigOperators
namespace ryo.Planar.TargetChoice
open ryo.Planar.BagState
open ryo.Planar.ExceptionalActualCenters
open ryo.Planar.ChoiceFamily

/-- The same normalized sixth output has a self-supported active set and
an order-independent intrinsic support-diameter bound. -/
theorem jointSixthPhysicalInvariant_reachable
    {n N J m : ℕ} (g : AtlasA.Graph n)
    (S : State (ryo.PlaneDrawingBridge.graph g))
    (τ ρ : ℝ) (D : ℕ) (k B T : Fin N → ℕ)
    (hU : ∀ (i : Fin N) (s : Fin (T i)),
      Finset.univ.image (fun z : Fin n =>
        (Nat.log2 (S.mass z) + s.val) / T i) ⊆ Finset.range m)
    (K t kp : (i : Fin N) → Fin J → ℕ)
    (i : Fin N) (s : Fin (T i)) (j : Fin J) (bits : Finset (Fin m))
    (M : State (ryo.PlaneDrawingBridge.graph g))
    (hInv : jointSixthPhysicalInvariant g S τ ρ D k B T hU K t kp i s j bits M)
    (hself : SelfSupported S) (L : ℕ)
    (hdiam : ∀ z ∈ S.active,
      ∀ u v : (S.support z : Set (Fin n)),
        ∃ p : ((ryo.PlaneDrawingBridge.graph g).induce
          (S.support z : Set (Fin n))).Walk u v, p.length ≤ L) :
    SelfSupported M ∧
    (∀ z ∈ M.active, ∀ u v : (M.support z : Set (Fin n)),
      ((ryo.PlaneDrawingBridge.graph g).induce
        (M.support z : Set (Fin n))).dist u v ≤
          max L (2 * (2 * ((5 ^ j.val + 1) * (L + 1)) + L + 1))) := by
  classical
  let Q := S.preRound τ (k i) (B i) (T i) s
  let P := Q.discard ((Finset.range (scaleCount Q)).biUnion
    (centers Q (5 ^ J) (2 ^ k i) (B i)))
  let Z := P.discard (unstableCenters Q P j.val)
  let bin : Fin n → ℕ := fun z => (Nat.log2 (S.mass z) + s.val) / T i
  let U := Finset.univ.image bin
  let bit := finiteBinBits U
    (restrictBinMask U (Finset.range m) (hU i s) (finRangeMaskEquiv m bits))
  let R₀ := eligibleZeroSources Q Z (5 ^ j.val) bin bit
  let choice := highestTargets Q (5 ^ j.val) bin bit
  let F := 2 ^ (2 * (3 * 2 ^ (2 * (D + 1)) * (3 * (D + 1))) +
    (3 * (D + 1)) * (D + 1))
  let small := smallSources Q R₀ choice ρ F
  let R := R₀ \ small
  let live := Z.discard small
  let src := fun x => (insert x (others R choice x)).biUnion
    (ryo.StableCorridors.corridor Q.auxiliary Q.support (5 ^ j.val))
  have hphys : SixthPhysicalOutput live M R choice src := hInv.2.1
  have hselfQ : SelfSupported Q := hself.preRound τ (k i) (B i) (T i) s
  have hselfP : SelfSupported P := hselfQ.discard _
  have hselfZ : SelfSupported Z := hselfP.discard _
  have hselfLive : SelfSupported live := hselfZ.discard small
  have hR : R ⊆ live.active := by
    intro x hx
    exact Finset.mem_sdiff.mpr
      ⟨(Finset.mem_filter.mp (Finset.mem_sdiff.mp hx).1).1,
        (Finset.mem_sdiff.mp hx).2⟩
  have hsupport : Z.support = Q.support := rfl
  have hZQ : Z.active ⊆ Q.active := by
    intro x hx
    exact (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hx).1).1
  have hdiamQ : ∀ z ∈ Q.active,
      ∀ u v : (Q.support z : Set (Fin n)),
      ∃ p : ((ryo.PlaneDrawingBridge.graph g).induce
        (Q.support z : Set (Fin n))).Walk u v, p.length ≤ L := by
    intro z hz u v
    exact hdiam z (S.preRound_active_subset τ (k i) (B i) (T i) s hz) u v
  constructor
  · exact hphys.selfSupported_actual_src Q live M R choice (5 ^ j.val)
      hselfLive hR (fun _ => rfl)
  · exact sixthPhysicalOutput_actual_support_diameter Q Z M (5 ^ j.val) L
      bin bit ρ F hZQ hsupport hphys hdiamQ

/-- The per-seed recurrence requires only the intrinsic diameter bound on
active old supports; connectedness supplies the corresponding walks. -/
theorem jointSixthPhysicalInvariant_reachable_uniform
    {n N J m : ℕ} (g : AtlasA.Graph n)
    (S : State (ryo.PlaneDrawingBridge.graph g))
    (τ ρ : ℝ) (D : ℕ) (k B T : Fin N → ℕ)
    (hU : ∀ (i : Fin N) (s : Fin (T i)),
      Finset.univ.image (fun z : Fin n =>
        (Nat.log2 (S.mass z) + s.val) / T i) ⊆ Finset.range m)
    (K t kp : (i : Fin N) → Fin J → ℕ)
    (i : Fin N) (s : Fin (T i)) (j : Fin J) (bits : Finset (Fin m))
    (M : State (ryo.PlaneDrawingBridge.graph g))
    (hInv : jointSixthPhysicalInvariant g S τ ρ D k B T hU K t kp i s j bits M)
    (hself : SelfSupported S) (L : ℕ)
    (hdiam : ∀ z ∈ S.active,
      ∀ u v : (S.support z : Set (Fin n)),
      ((ryo.PlaneDrawingBridge.graph g).induce
        (S.support z : Set (Fin n))).dist u v ≤ L) :
    SelfSupported M ∧
    (∀ z ∈ M.active, ∀ u v : (M.support z : Set (Fin n)),
      ((ryo.PlaneDrawingBridge.graph g).induce
        (M.support z : Set (Fin n))).dist u v ≤ nextJointSupportDiameter L J) ∧
    (∀ z ∈ M.active, ∀ u v : (M.support z : Set (Fin n)),
      ∃ p : ((ryo.PlaneDrawingBridge.graph g).induce
        (M.support z : Set (Fin n))).Walk u v,
          p.length ≤ nextJointSupportDiameter L J) := by
  have hwalk : ∀ z ∈ S.active,
      ∀ u v : (S.support z : Set (Fin n)),
      ∃ p : ((ryo.PlaneDrawingBridge.graph g).induce
        (S.support z : Set (Fin n))).Walk u v, p.length ≤ L := by
    intro z hz u v
    obtain ⟨p, hp⟩ := (S.connected z hz).exists_walk_length_eq_dist u v
    exact ⟨p, hp ▸ hdiam z hz u v⟩
  obtain ⟨hselfM, hdiamM⟩ :=
    jointSixthPhysicalInvariant_reachable g S τ ρ D k B T hU K t kp
      i s j bits M hInv hself L hwalk
  have hdiamUniform : ∀ z ∈ M.active,
      ∀ u v : (M.support z : Set (Fin n)),
      ((ryo.PlaneDrawingBridge.graph g).induce
        (M.support z : Set (Fin n))).dist u v ≤ nextJointSupportDiameter L J := by
    intro z hz u v
    have hj : 5 ^ j.val ≤ 5 ^ J :=
      pow_le_pow_right₀ (by omega) j.isLt.le
    have hnext :
        max L (2 * (2 * ((5 ^ j.val + 1) * (L + 1)) + L + 1)) ≤
          nextJointSupportDiameter L J := by
      unfold nextJointSupportDiameter
      gcongr
    exact (hdiamM z hz u v).trans hnext
  refine ⟨hselfM, hdiamUniform, ?_⟩
  intro z hz u v
  obtain ⟨p, hp⟩ := (M.connected z hz).exists_walk_length_eq_dist u v
  exact ⟨p, hp ▸ hdiamUniform z hz u v⟩

end ryo.Planar.TargetChoice
end Unit267
section Unit272
-- ryo.TargetPhysicalReachableRound
open Finset SimpleGraph
open scoped Classical BigOperators
namespace ryo.Planar.TargetChoice
open ryo.Planar.BagState
open ryo.Planar.ExceptionalActualCenters

/-- Uniform public seed and numerical parameters across planar inputs,
with both actual edge and vertex set-aside costs. -/
theorem uniform_weight_uniform_joint_actual_edge_vertex_loss_bound_reachable
    {n N J : ℕ} (τ ρ : ℝ) (hτ : 0 < τ) (hρ : 0 < ρ)
    (D base : ℕ) (hN : 0 < N) (hJ : 0 < J)
    (hNrho : (1 : ℝ) ≤ ρ * N)
    (hJrho : ((3 * (D + 1) : ℕ) : ℝ) ≤ ρ * J) :
    let req := ryo.Planar.BagRoundParameterChoice.required τ hτ D N (5 ^ J)
    let k := fun i : Fin N => ryo.Planar.GapWindowChoice.exponent base req i
    let B := fun i : Fin N => ryo.Planar.GapWindowChoice.upper base req i
    let T := fun i : Fin N => N * (2 * k i + 1)
    let P := orderFreeRoundParameters τ ρ hτ hρ D base N J
    let K := P.K
    let t := P.t
    let kp := P.kp
    ∀ (g : AtlasA.Graph n) (hg : AtlasA.simple g) (hp : AtlasA.plane g)
      (S : State (ryo.PlaneDrawingBridge.graph g))
      {RG : (ryo.PlaneDrawingBridge.graph g).RotationScheme}
      (hplanar : RG.IsPlanarMap)
      (hD : ∀ x, S.supportConflict.degree x ≤ D)
      (hcompare₀ : ∀ x y, S.supportConflict.Adj x y →
        S.mass x ≤ S.mass y * 2 ^ base)
      (hmarkCompare₀ : ∀ x y, S.marked.Adj x y →
        S.mass x ≤ S.mass y * 2 ^ base)
      (hfirst : (((S.H.edgeFinset \ (S.cutLinks (S.lightPairs τ)).H.edgeFinset).card : ℕ) : ℝ) ≤
        ρ * ∑ x ∈ S.active, (S.mass x : ℝ))
      (hself : SelfSupported S) (L : ℕ)
      (hdiam : ∀ z ∈ S.active,
        ∀ u v : (S.support z : Set (Fin n)),
        ((ryo.PlaneDrawingBridge.graph g).induce
          (S.support z : Set (Fin n))).dist u v ≤ L),
    let req := ryo.Planar.BagRoundParameterChoice.required τ hτ D N (5 ^ J)
    let k := fun i : Fin N => ryo.Planar.GapWindowChoice.exponent base req i
    let B := fun i : Fin N => ryo.Planar.GapWindowChoice.upper base req i
    let T := fun i : Fin N => N * (2 * k i + 1)
    let m := n * (n + 1) + Finset.univ.sup T + 1
    let hU : ∀ (i : Fin N) (s : Fin (T i)),
      Finset.univ.image (fun z : Fin n =>
        (Nat.log2 (S.mass z) + s.val) / T i) ⊆ Finset.range m :=
      all_shifted_bins_subset_joint_ambient S T
    ∃ M : (i : Fin N) → Fin (T i) → Fin J → Finset (Fin m) →
        State (ryo.PlaneDrawingBridge.graph g),
      (∀ i s j bits, jointSixthPhysicalInvariant g S τ ρ D k B T hU K t kp
        i s j bits (M i s j bits)) ∧
      (∀ i s j bits,
        SelfSupported (M i s j bits) ∧
        (∀ z ∈ (M i s j bits).active,
          ∀ u v : ((M i s j bits).support z : Set (Fin n)),
          ((ryo.PlaneDrawingBridge.graph g).induce
            ((M i s j bits).support z : Set (Fin n))).dist u v ≤
              nextJointSupportDiameter L J) ∧
        (∀ z ∈ (M i s j bits).active,
          ∀ u v : ((M i s j bits).support z : Set (Fin n)),
          ∃ p : ((ryo.PlaneDrawingBridge.graph g).induce
            ((M i s j bits).support z : Set (Fin n))).Walk u v,
            p.length ≤ nextJointSupportDiameter L J)) ∧
      ∀ (weight : Fin n × Fin n → ℝ), (∀ e, 0 ≤ weight e) →
      (∑ u : JointSeed N J m T, jointSeedWeight u *
        (((((S.H.edgeFinset \ (M u.1 u.2.1 u.2.2.1 u.2.2.2).H.edgeFinset).card +
          ((S.active.biUnion S.bag) \ ((M u.1 u.2.1 u.2.2.1 u.2.2.2).active.biUnion
            (M u.1 u.2.1 u.2.2.1 u.2.2.2).bag)).card : ℕ) : ℝ) +
          ∑ e : Fin n × Fin n,
            if (M u.1 u.2.1 u.2.2.1 u.2.2.2).UnmarkedCrossEdge e.1 e.2
              then weight e else 0))) ≤
        6 * ρ * ∑ x ∈ S.active, (S.mass x : ℝ) +
          (15 / 16 : ℝ) * ∑ e : Fin n × Fin n, weight e := by
  classical
  let req := ryo.Planar.BagRoundParameterChoice.required τ hτ D N (5 ^ J)
  let k : Fin N → ℕ := fun i => ryo.Planar.GapWindowChoice.exponent base req i
  let B : Fin N → ℕ := fun i => ryo.Planar.GapWindowChoice.upper base req i
  let T : Fin N → ℕ := fun i => N * (2 * k i + 1)
  let P := orderFreeRoundParameters τ ρ hτ hρ D base N J
  let K := P.K
  let t := P.t
  let kp := P.kp
  dsimp only
  intro g hg hp S RG hplanar hD hcompare₀ hmarkCompare₀ hfirst hself L hdiam
  let m := n * (n + 1) + Finset.univ.sup T + 1
  let hU : ∀ (i : Fin N) (s : Fin (T i)),
      Finset.univ.image (fun z : Fin n =>
        (Nat.log2 (S.mass z) + s.val) / T i) ⊆ Finset.range m :=
    all_shifted_bins_subset_joint_ambient S T
  obtain ⟨M, hInv, hcharges⟩ :=
    fixed_weight_uniform_joint_actual_six_charge_bound_physical g hg hp S hplanar τ ρ hτ hρ
      D base hN hJ hNrho hJrho hD hcompare₀ hmarkCompare₀ hfirst
      K t kp P.hK P.ht P.hOld P.hTarget P.hGroup P.hConflict
  refine ⟨M, hInv, ?_, ?_⟩
  · intro i s j bits
    exact jointSixthPhysicalInvariant_reachable_uniform g S τ ρ D k B T hU
      K t kp i s j bits (M i s j bits) (hInv i s j bits) hself L hdiam
  intro weight hw
  exact joint_expected_edge_vertex_loss_le_of_six_charges g S τ ρ D k B T hU
    K t kp hN hJ (fun _ => Nat.mul_pos hN (by omega)) M (fun i s j bits => (hInv i s j bits).1) weight _ (hcharges weight hw)

end ryo.Planar.TargetChoice
end Unit272
section Unit282
-- ryo.TargetPublicPhysicalEnvelope
/-! Every public outcome of one physical round fits into the same
graph-independent degree and mass-comparison envelope. This is the
state-space closure needed before iterating public seed histories. -/

open Finset SimpleGraph
open scoped Classical BigOperators
namespace ryo.Planar.TargetChoice
open ryo.Planar.BagState
open ryo.Planar.ExceptionalActualCenters

variable {N J : ℕ}

/-- Uniform bounds hold simultaneously for all public shifts and masks,
including outcomes with large cost. No outcome is selected using the graph. -/
theorem physical_public_seed_roundData
    {n N J m : ℕ} (g : AtlasA.Graph n)
    (S : State (ryo.PlaneDrawingBridge.graph g))
    (τ ρ : ℝ) (D : ℕ) (k B T : Fin N → ℕ)
    (hU : ∀ (i : Fin N) (s : Fin (T i)),
      Finset.univ.image (fun z : Fin n =>
        (Nat.log2 (S.mass z) + s.val) / T i) ⊆ Finset.range m)
    (K t kp : Fin N → Fin J → ℕ)
    (M : (i : Fin N) → Fin (T i) → Fin J → Finset (Fin m) →
      State (ryo.PlaneDrawingBridge.graph g))
    (hInv : ∀ i s j bits,
      jointSixthPhysicalInvariant g S τ ρ D k B T hU K t kp
        i s j bits (M i s j bits)) :
    ∃ R : JointSeed N J m T → RoundData g,
      (∀ u, (R u).state = M u.1 u.2.1 u.2.2.1 u.2.2.2) ∧
      (∀ u, (R u).degreeBound = publicDegreeEnvelope D k K t) ∧
      (∀ u, (R u).massExponent = publicMassEnvelope kp) := by
  classical
  let D' := publicDegreeEnvelope D k K t
  let b' := publicMassEnvelope kp
  have hD' (i : Fin N) (j : Fin J) : outputDegree D k K t i j ≤ D' := by
    simpa only [D', publicDegreeEnvelope] using
      (Finset.le_sup
        (f := fun ij : Fin N × Fin J => outputDegree D k K t ij.1 ij.2)
        (Finset.mem_univ (i, j)) :
        outputDegree D k K t i j ≤
          Finset.univ.sup (fun ij : Fin N × Fin J =>
            outputDegree D k K t ij.1 ij.2))
  have hb' (i : Fin N) (j : Fin J) : kp i j ≤ b' := by
    simpa only [b', publicMassEnvelope] using
      (Finset.le_sup (f := fun ij : Fin N × Fin J => kp ij.1 ij.2)
        (Finset.mem_univ (i, j)) :
        kp i j ≤ Finset.univ.sup (fun ij : Fin N × Fin J => kp ij.1 ij.2))
  let R : JointSeed N J m T → RoundData g := fun u => {
    state := M u.1 u.2.1 u.2.2.1 u.2.2.2
    degreeBound := D'
    massExponent := b'
    degree_le := by
      intro x
      exact ((hInv u.1 u.2.1 u.2.2.1 u.2.2.2).1.2.1 x).trans
        (hD' u.1 u.2.2.1)
    conflict_mass_le := by
      intro x y hxy
      have h := (hInv u.1 u.2.1 u.2.2.1 u.2.2.2).1.2.2.1 x y hxy
      exact h.trans (Nat.mul_le_mul_left _
        (pow_le_pow_right₀ (by omega) (hb' u.1 u.2.2.1)))
    mark_mass_le := by
      intro x y hxy
      have h := (hInv u.1 u.2.1 u.2.2.1 u.2.2.2).1.2.2.2.1 x y hxy
      exact h.trans (Nat.mul_le_mul_left _
        (pow_le_pow_right₀ (by omega) (hb' u.1 u.2.2.1)))
  }
  exact ⟨R, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩

/-- The concrete public physical family has uniform next-round bounds and
the actual expected edge, vertex, and residual estimate. Every seed,
including a costly one, remains available to the next round. -/
theorem exists_public_physical_roundData_family
    {n N J : ℕ} (τ ρ : ℝ) (hτ : 0 < τ) (hρ : 0 < ρ)
    (D base : ℕ) (hN : 0 < N) (hJ : 0 < J)
    (hNrho : (1 : ℝ) ≤ ρ * N)
    (hJrho : ((3 * (D + 1) : ℕ) : ℝ) ≤ ρ * J)
    (hτρ : 2 * τ * ((3 * 2 ^ (2 * (D + 1)) + D : ℕ) : ℝ) ≤ ρ) :
    let req := ryo.Planar.BagRoundParameterChoice.required τ hτ D N (5 ^ J)
    let k := fun i : Fin N => ryo.Planar.GapWindowChoice.exponent base req i
    let B := fun i : Fin N => ryo.Planar.GapWindowChoice.upper base req i
    let T := fun i : Fin N => N * (2 * k i + 1)
    let P := orderFreeRoundParameters τ ρ hτ hρ D base N J
    let K := P.K
    let t := P.t
    let kp := P.kp
    ∀ (g : AtlasA.Graph n) (hg : AtlasA.simple g) (hp : AtlasA.plane g)
      (S : State (ryo.PlaneDrawingBridge.graph g))
      {RG : (ryo.PlaneDrawingBridge.graph g).RotationScheme}
      (hplanar : RG.IsPlanarMap)
      (hD : ∀ x, S.supportConflict.degree x ≤ D)
      (hcompare : ∀ x y, S.supportConflict.Adj x y →
        S.mass x ≤ S.mass y * 2 ^ base)
      (hmark : ∀ x y, S.marked.Adj x y →
        S.mass x ≤ S.mass y * 2 ^ base)
      (hself : SelfSupported S) (L : ℕ)
      (hdiam : ∀ z ∈ S.active,
        ∀ u v : (S.support z : Set (Fin n)),
        ((ryo.PlaneDrawingBridge.graph g).induce
          (S.support z : Set (Fin n))).dist u v ≤ L),
    let req := ryo.Planar.BagRoundParameterChoice.required τ hτ D N (5 ^ J)
    let k := fun i : Fin N => ryo.Planar.GapWindowChoice.exponent base req i
    let B := fun i : Fin N => ryo.Planar.GapWindowChoice.upper base req i
    let T := fun i : Fin N => N * (2 * k i + 1)
    let m := n * (n + 1) + Finset.univ.sup T + 1
    ∃ R : JointSeed N J m T → RoundData g,
      (∀ u, (R u).degreeBound = publicDegreeEnvelope D k K t) ∧
      (∀ u, (R u).massExponent = publicMassEnvelope kp) ∧
      (∀ u, jointSixthPhysicalInvariant g S τ ρ D k B T
        (all_shifted_bins_subset_joint_ambient S T) K t kp
        u.1 u.2.1 u.2.2.1 u.2.2.2 (R u).state) ∧
      (∀ u, SelfSupported (R u).state) ∧
      (∀ u, ∀ z ∈ (R u).state.active,
        ∀ v w : ((R u).state.support z : Set (Fin n)),
        ((ryo.PlaneDrawingBridge.graph g).induce
          ((R u).state.support z : Set (Fin n))).dist v w ≤
            nextJointSupportDiameter L J) ∧
      (∀ u, ∀ z ∈ (R u).state.active,
        ∀ v w : ((R u).state.support z : Set (Fin n)),
        ∃ p : ((ryo.PlaneDrawingBridge.graph g).induce
          ((R u).state.support z : Set (Fin n))).Walk v w,
          p.length ≤ nextJointSupportDiameter L J) ∧
      ∀ (weight : Fin n × Fin n → ℝ), (∀ e, 0 ≤ weight e) →
        (∑ u : JointSeed N J m T, jointSeedWeight u *
          (publicPhysicalCost S (R u).state +
            publicPhysicalResidual weight (R u).state)) ≤
          6 * ρ * ∑ x ∈ S.active, (S.mass x : ℝ) +
            (15 / 16 : ℝ) * ∑ e : Fin n × Fin n, weight e := by
  classical
  let P := orderFreeRoundParameters τ ρ hτ hρ D base N J
  let K := P.K
  let t := P.t
  let kp := P.kp
  dsimp only
  intro g hg hp S RG hplanar hD hcompare hmark hself L hdiam
  have hfirst :
      (((S.H.edgeFinset \ (S.cutLinks (S.lightPairs τ)).H.edgeFinset).card : ℕ) : ℝ) ≤
        ρ * ∑ x ∈ S.active, (S.mass x : ℝ) := by
    have hlight := S.official_light_cut_cost_le_of_conflict_degree
      g hg hp D hD τ hτ.le
    have hmass : 0 ≤ ∑ x ∈ S.active, (S.mass x : ℝ) :=
      Finset.sum_nonneg (fun _ _ => Nat.cast_nonneg _)
    exact hlight.trans (mul_le_mul_of_nonneg_right hτρ hmass)
  obtain ⟨M, hInv, hReach, hCost⟩ :=
    uniform_weight_uniform_joint_actual_edge_vertex_loss_bound_reachable
      τ ρ hτ hρ D base hN hJ hNrho hJrho
      g hg hp S hplanar hD hcompare hmark hfirst hself L hdiam
  let req := ryo.Planar.BagRoundParameterChoice.required τ hτ D N (5 ^ J)
  let k := fun i : Fin N => ryo.Planar.GapWindowChoice.exponent base req i
  let B := fun i : Fin N => ryo.Planar.GapWindowChoice.upper base req i
  let T := fun i : Fin N => N * (2 * k i + 1)
  let m := n * (n + 1) + Finset.univ.sup T + 1
  let hU : ∀ (i : Fin N) (s : Fin (T i)),
      Finset.univ.image (fun z : Fin n =>
        (Nat.log2 (S.mass z) + s.val) / T i) ⊆ Finset.range m :=
    all_shifted_bins_subset_joint_ambient S T
  obtain ⟨R, hState, hDegree, hMass⟩ :=
    physical_public_seed_roundData g S τ ρ D k B T hU K t kp M hInv
  refine ⟨R, hDegree, hMass, ?_, ?_, ?_, ?_, ?_⟩
  · intro u
    rw [hState u]
    exact hInv u.1 u.2.1 u.2.2.1 u.2.2.2
  · intro u
    rw [hState u]
    exact (hReach u.1 u.2.1 u.2.2.1 u.2.2.2).1
  · intro u
    let P : State (ryo.PlaneDrawingBridge.graph g) → Prop := fun A =>
      ∀ z ∈ A.active,
        ∀ v w : (A.support z : Set (Fin n)),
        ((ryo.PlaneDrawingBridge.graph g).induce
          (A.support z : Set (Fin n))).dist v w ≤
            nextJointSupportDiameter L J
    change P (R u).state
    exact (congrArg P (hState u)).symm.mp
      (hReach u.1 u.2.1 u.2.2.1 u.2.2.2).2.1
  · intro u
    let P : State (ryo.PlaneDrawingBridge.graph g) → Prop := fun A =>
      ∀ z ∈ A.active,
        ∀ v w : (A.support z : Set (Fin n)),
        ∃ p : ((ryo.PlaneDrawingBridge.graph g).induce
          (A.support z : Set (Fin n))).Walk v w,
          p.length ≤ nextJointSupportDiameter L J
    change P (R u).state
    exact (congrArg P (hState u)).symm.mp
      (hReach u.1 u.2.1 u.2.2.1 u.2.2.2).2.2
  · intro weight hw
    have hc (u : JointSeed N J m T) :
        publicPhysicalCost S (R u).state +
          publicPhysicalResidual weight (R u).state =
        publicPhysicalCost S (M u.1 u.2.1 u.2.2.1 u.2.2.2) +
          publicPhysicalResidual weight (M u.1 u.2.1 u.2.2.1 u.2.2.2) := by
      rw [hState u]
    simp_rw [hc]
    simpa only [publicPhysicalCost, publicPhysicalResidual] using
      hCost weight hw

end ryo.Planar.TargetChoice
end Unit282
open scoped Classical BigOperators
open Finset SimpleGraph ryo.Planar ryo.Planar.BagState ryo.Planar.TargetChoice
theorem solution
    {n N J : ℕ} (τ ρ : ℝ) (hτ : 0 < τ) (hρ : 0 < ρ)
    (D base : ℕ) (hN : 0 < N) (hJ : 0 < J)
    (hNrho : (1 : ℝ) ≤ ρ * N)
    (hJrho : ((3 * (D + 1) : ℕ) : ℝ) ≤ ρ * J)
    (hτρ : 2 * τ * ((3 * 2 ^ (2 * (D + 1)) + D : ℕ) : ℝ) ≤ ρ) :
    let req := ryo.Planar.BagRoundParameterChoice.required τ hτ D N (5 ^ J)
    let k := fun i : Fin N => ryo.Planar.GapWindowChoice.exponent base req i
    let B := fun i : Fin N => ryo.Planar.GapWindowChoice.upper base req i
    let T := fun i : Fin N => N * (2 * k i + 1)
    let P := orderFreeRoundParameters τ ρ hτ hρ D base N J
    let K := P.K
    let t := P.t
    let kp := P.kp
    ∀ (g : AtlasA.Graph n) (hg : AtlasA.simple g) (hp : AtlasA.plane g)
      (S : State (ryo.PlaneDrawingBridge.graph g))
      {RG : (ryo.PlaneDrawingBridge.graph g).RotationScheme}
      (hplanar : RG.IsPlanarMap)
      (hD : ∀ x, S.supportConflict.degree x ≤ D)
      (hcompare : ∀ x y, S.supportConflict.Adj x y →
        S.mass x ≤ S.mass y * 2 ^ base)
      (hmark : ∀ x y, S.marked.Adj x y →
        S.mass x ≤ S.mass y * 2 ^ base)
      (hself : SelfSupported S) (L : ℕ)
      (hdiam : ∀ z ∈ S.active,
        ∀ u v : (S.support z : Set (Fin n)),
        ((ryo.PlaneDrawingBridge.graph g).induce
          (S.support z : Set (Fin n))).dist u v ≤ L),
    let req := ryo.Planar.BagRoundParameterChoice.required τ hτ D N (5 ^ J)
    let k := fun i : Fin N => ryo.Planar.GapWindowChoice.exponent base req i
    let B := fun i : Fin N => ryo.Planar.GapWindowChoice.upper base req i
    let T := fun i : Fin N => N * (2 * k i + 1)
    let m := n * (n + 1) + Finset.univ.sup T + 1
    ∃ R : JointSeed N J m T → RoundData g,
      (∀ u, (R u).degreeBound = publicDegreeEnvelope D k K t) ∧
      (∀ u, (R u).massExponent = publicMassEnvelope kp) ∧
      (∀ u, jointSixthPhysicalInvariant g S τ ρ D k B T
        (all_shifted_bins_subset_joint_ambient S T) K t kp
        u.1 u.2.1 u.2.2.1 u.2.2.2 (R u).state) ∧
      (∀ u, SelfSupported (R u).state) ∧
      (∀ u, ∀ z ∈ (R u).state.active,
        ∀ v w : ((R u).state.support z : Set (Fin n)),
        ((ryo.PlaneDrawingBridge.graph g).induce
          ((R u).state.support z : Set (Fin n))).dist v w ≤
            nextJointSupportDiameter L J) ∧
      (∀ u, ∀ z ∈ (R u).state.active,
        ∀ v w : ((R u).state.support z : Set (Fin n)),
        ∃ p : ((ryo.PlaneDrawingBridge.graph g).induce
          ((R u).state.support z : Set (Fin n))).Walk v w,
          p.length ≤ nextJointSupportDiameter L J) ∧
      ∀ (weight : Fin n × Fin n → ℝ), (∀ e, 0 ≤ weight e) →
        (∑ u : JointSeed N J m T, jointSeedWeight u *
          (publicPhysicalCost S (R u).state +
            publicPhysicalResidual weight (R u).state)) ≤
          6 * ρ * ∑ x ∈ S.active, (S.mass x : ℝ) +
            (15 / 16 : ℝ) * ∑ e : Fin n × Fin n, weight e :=
  @ryo.Planar.TargetChoice.exists_public_physical_roundData_family n N J τ ρ hτ hρ D base hN hJ hNrho hJrho hτρ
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