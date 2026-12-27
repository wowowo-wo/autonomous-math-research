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
section Unit16
-- ryo.TargetWinnerZone433
namespace ryo.Planar.TargetHistogram
open scoped Classical
open SimpleGraph ryo.StableTargets
noncomputable section

variable {V U : Type*} [Fintype V]

@[simp] theorem region_mem {G : SimpleGraph V} {x z : V} : z ∈ region G x ↔ G.Reachable x z :=
  by simp [region]

theorem region_eq {G : SimpleGraph V} {x y : V} (h : G.Reachable x y) :
    region G x = region G y := by
  ext z
  exact region_mem.trans (Iff.trans ⟨fun hx => h.symm.trans hx,fun hy => h.trans hy⟩ region_mem.symm)

end
end ryo.Planar.TargetHistogram
end Unit16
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

end ryo.Planar.BinBoundary
end Unit69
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

end ryo.Planar.ExceptionalActualCenters
end Unit91
section Unit278
-- ryo.BagTotalMass
open Finset SimpleGraph
open scoped Classical BigOperators
namespace ryo.Planar.BagState

/-- In every intermediate state, active bag mass is bounded by the mass of
all original vertices, independently of merging and previous discards. -/
theorem State.total_active_mass_le_original {n : ℕ}
    {G : SimpleGraph (Fin n)} (S : State G) :
    (∑ x ∈ S.active, (S.mass x : ℝ)) ≤
      ∑ u : Fin n, ((1 + G.degree u : ℕ) : ℝ) := by
  classical
  have hpair : (↑S.active : Set (Fin n)).PairwiseDisjoint S.bag := by
    intro x hx y hy hxy
    exact S.disjoint x hx y hy hxy
  calc
    (∑ x ∈ S.active, (S.mass x : ℝ)) =
        ∑ u ∈ S.active.biUnion S.bag, ((1 + G.degree u : ℕ) : ℝ) := by
      rw [Finset.sum_biUnion hpair]
      simp only [State.mass, Nat.cast_sum]
    _ ≤ ∑ u : Fin n, ((1 + G.degree u : ℕ) : ℝ) :=
      Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.subset_univ _) (fun _ _ _ => Nat.cast_nonneg _)

end ryo.Planar.BagState
end Unit278
section Unit281
-- ryo.TargetRoundIteration
open Finset SimpleGraph
open scoped Classical BigOperators
namespace ryo.Planar.TargetChoice
open ryo.Planar.BagState

noncomputable def originalMass {n : ℕ} (g : AtlasA.Graph n) : ℝ :=
  ∑ u : Fin n, ((1 + (ryo.PlaneDrawingBridge.graph g).degree u : ℕ) : ℝ)

end ryo.Planar.TargetChoice
end Unit281
section Unit292
-- ryo.EligibleMass
/-! The deterministic mass accounting in the first paragraph of the
bounded-degree partition lemma for TCS500 #172. No random partition is
constructed here. -/

namespace ryo.Planar.EligibleMass

open scoped BigOperators Classical

variable {C E : Type*} [Fintype C] [DecidableEq C] [Fintype E]

/-- Each edge is listed once. Its boundary charge appears at each of its
two component endpoints if they are different. -/
def boundary (src dst : E → C) (w : E → ℝ) (c : C) : ℝ :=
  ∑ e, if src e ≠ dst e then
    (if src e = c then w e else 0) + (if dst e = c then w e else 0)
  else 0

def crossingCost (src dst : E → C) (w : E → ℝ) : ℝ :=
  ∑ e, if src e ≠ dst e then w e else 0

theorem sum_boundary (src dst : E → C) (w : E → ℝ) :
    (∑ c, boundary src dst w c) = 2 * crossingCost src dst w := by
  unfold boundary crossingCost
  rw [Finset.sum_comm, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro e he
  by_cases h : src e = dst e
  · simp [h]
  · simp [h, Finset.sum_add_distrib]
    ring

omit [Fintype C] in
theorem boundary_nonneg (src dst : E → C) (w : E → ℝ)
    (hw : ∀ e, 0 ≤ w e) (c : C) : 0 ≤ boundary src dst w c := by
  unfold boundary
  apply Finset.sum_nonneg
  intro e he
  split_ifs <;> simp [hw e]

/-- A cut budget b/8 of total mass gives at least half the mass in
components whose boundary charge is at most b/2 times their mass. -/
theorem good_mass_half (src dst : E → C) (w : E → ℝ) (mass : C → ℝ)
    (hw : ∀ e, 0 ≤ w e) (b : ℝ) (hb : 0 < b)
    (hbudget : crossingCost src dst w ≤ (b / 8) * ∑ c, mass c) :
    (∑ c, if boundary src dst w c ≤ (b / 2) * mass c then mass c else 0) ≥
      (∑ c, mass c) / 2 := by
  let q := boundary src dst w
  let good := fun c : C => q c ≤ (b / 2) * mass c
  have hsum : (∑ c, q c) ≤ (b / 4) * ∑ c, mass c := by
    rw [sum_boundary]
    nlinarith [hbudget]
  have hsplit :
      (∑ c, if good c then mass c else 0) +
      (∑ c, if good c then 0 else mass c) = ∑ c, mass c := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro c hc
    by_cases h : good c <;> simp [h]
  have hbad : (b / 2) * (∑ c, if good c then 0 else mass c) ≤
      ∑ c, if good c then 0 else q c := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro c hc
    by_cases h : good c
    · simp [h]
    · simp only [if_neg h]
      exact le_of_lt (lt_of_not_ge h)
  have hpart : (∑ c, if good c then 0 else q c) ≤ ∑ c, q c := by
    apply Finset.sum_le_sum
    intro c hc
    by_cases h : good c
    · simpa [h] using boundary_nonneg src dst w hw c
    · simp [h]
  have hbpos : 0 < b / 2 := by linarith
  have hbadmass : (∑ c, if good c then 0 else mass c) ≤
      (∑ c, mass c) / 2 := by
    by_contra hnot
    have hmul : 0 < (b / 2) *
        ((∑ c, if good c then 0 else mass c) - (∑ c, mass c) / 2) :=
      mul_pos hbpos (sub_pos.mpr (lt_of_not_ge hnot))
    nlinarith [hbad, hpart, hsum, hmul]
  change (∑ c, if good c then mass c else 0) ≥ _
  linarith [hsplit]

end ryo.Planar.EligibleMass
end Unit292
section Unit293
-- ryo.BoundedPartition
/-! A finite round of the bounded-degree partition argument. The small-cut,
candidate coverage, and conflict bounds are explicit hypotheses. -/
namespace ryo.Planar.BoundedPartition
open scoped Classical BigOperators
open ryo.Planar.EligibleMass ryo.Planar.PriorityWin

variable {C E A : Type*} [Fintype C] [DecidableEq C]
  [Fintype E] [Fintype A] [DecidableEq A] [LinearOrder A]

/-- All eligible sets intersecting a proposed part, including the part itself
when it is eligible. -/
noncomputable def conflicts {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (boundarySet massSet : Finset V → ℝ)
    (b : ℝ) (k : ℕ) (P : Finset V) : Finset (Finset V) :=
  (eligibleSets G boundarySet massSet b k).filter fun Q => (P ∩ Q).Nonempty

end ryo.Planar.BoundedPartition
end Unit293
section Unit294
-- ryo.BoundedConflict
/-! Finite counting for overlap conflicts of bounded connected candidates.
The induced-graph path argument localizes every conflicting candidate,
yielding a bound independent of graph order. -/
namespace ryo.Planar.BoundedConflict
open scoped Classical
open ryo.Planar.BoundedPartition
open ryo.Planar.EligibleMass ryo.Planar.PriorityWin

variable {V : Type*} [Fintype V] [DecidableEq V]

noncomputable def closedNbr (G : SimpleGraph V) (S : Finset V) : Finset V :=
  S ∪ S.biUnion fun v => Finset.univ.filter (G.Adj v)

noncomputable def iterNbr (G : SimpleGraph V) : ℕ → Finset V → Finset V
  | 0, S => S
  | n + 1, S => closedNbr G (iterNbr G n S)

theorem mem_iterNbr_succ_of_adj (G : SimpleGraph V)
    {S : Finset V} {n : ℕ} {u v : V}
    (hu : u ∈ iterNbr G n S) (h : G.Adj u v) :
    v ∈ iterNbr G (n + 1) S := by
  change v ∈ closedNbr G (iterNbr G n S)
  apply Finset.mem_union_right
  apply Finset.mem_biUnion.mpr
  exact ⟨u, hu, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩⟩

theorem iterNbr_subset_succ (G : SimpleGraph V) (n : ℕ) (S : Finset V) :
    iterNbr G n S ⊆ iterNbr G (n + 1) S := by
  change iterNbr G n S ⊆ closedNbr G (iterNbr G n S)
  exact Finset.subset_union_left

theorem iterNbr_mono_steps (G : SimpleGraph V) (S : Finset V)
    {n m : ℕ} (h : n ≤ m) : iterNbr G n S ⊆ iterNbr G m S := by
  induction m, h using Nat.le_induction with
  | base => exact Finset.Subset.rfl
  | succ m hm ih => exact ih.trans (iterNbr_subset_succ G m S)

theorem walk_end_mem_iterNbr (G : SimpleGraph V) {u v : V}
    (p : G.Walk u v) (n : ℕ) (S : Finset V)
    (hu : u ∈ iterNbr G n S) :
    v ∈ iterNbr G (n + p.length) S := by
  induction p generalizing n S with
  | nil => simpa using hu
  | cons h p ih =>
    have hv := mem_iterNbr_succ_of_adj G hu h
    have hw := ih (n + 1) S hv
    simpa only [SimpleGraph.Walk.length_cons, Nat.add_assoc,
      Nat.add_comm, Nat.add_left_comm] using hw

/-- A connected induced set of at most `k` vertices that meets `P` lies in
the `k`-step closed neighborhood of `P`. -/
theorem connected_subset_iterNbr (G : SimpleGraph V)
    (P Q : Finset V) (k : ℕ) (hsize : Q.card ≤ k)
    (hconn : (G.induce (Q : Set V)).Connected)
    (hoverlap : (P ∩ Q).Nonempty) : Q ⊆ iterNbr G k P := by
  obtain ⟨x, hx⟩ := hoverlap
  have hxP : x ∈ P := (Finset.mem_inter.mp hx).1
  have hxQ : x ∈ Q := (Finset.mem_inter.mp hx).2
  intro y hyQ
  let H := G.induce (Q : Set V)
  let xx : (Q : Set V) := ⟨x, hxQ⟩
  let yy : (Q : Set V) := ⟨y, hyQ⟩
  obtain ⟨p, hp⟩ := hconn.exists_isPath xx yy
  have hlen : p.length < k := by
    have hcard : Fintype.card (Q : Set V) = Q.card := by simp
    have hh : p.length < Fintype.card (Q : Set V) := hp.length_lt
    exact lt_of_lt_of_le (hcard ▸ hh) hsize
  let q : G.Walk x y := p.map (SimpleGraph.Embedding.induce (Q : Set V)).toHom
  have hreach : y ∈ iterNbr G q.length P := by
    have h := walk_end_mem_iterNbr G q 0 P (by simpa [iterNbr] using hxP)
    simpa using h
  have hmap : q.length = p.length := by
    dsimp [q]
    exact SimpleGraph.Walk.length_map
      (SimpleGraph.Embedding.induce (Q : Set V)).toHom p
  exact iterNbr_mono_steps G P (Nat.le_of_lt (hmap ▸ hlen)) hreach

theorem card_closedNbr_le (G : SimpleGraph V) (d : ℕ)
    (hdeg : ∀ v, G.degree v ≤ d) (S : Finset V) :
    (closedNbr G S).card ≤ (d + 1) * S.card := by
  unfold closedNbr
  calc
    (S ∪ S.biUnion (fun v => Finset.univ.filter (G.Adj v))).card ≤
        S.card + (S.biUnion (fun v => Finset.univ.filter (G.Adj v))).card :=
          Finset.card_union_le _ _
    _ ≤ S.card + S.card * d := by
      apply Nat.add_le_add_left
      apply Finset.card_biUnion_le_card_mul
      intro v hv
      simpa only [SimpleGraph.degree, SimpleGraph.neighborFinset_eq_filter] using hdeg v
    _ = (d + 1) * S.card := by simp [mul_add, mul_comm, add_comm]

theorem card_iterNbr_le (G : SimpleGraph V) (d n : ℕ)
    (hdeg : ∀ v, G.degree v ≤ d) (S : Finset V) :
    (iterNbr G n S).card ≤ (d + 1) ^ n * S.card := by
  induction n with
  | zero => simp [iterNbr]
  | succ n ih =>
    calc
      (iterNbr G (n + 1) S).card =
          (closedNbr G (iterNbr G n S)).card := rfl
      _ ≤ (d + 1) * (iterNbr G n S).card := card_closedNbr_le G d hdeg _
      _ ≤ (d + 1) * ((d + 1) ^ n * S.card) :=
        Nat.mul_le_mul_left _ ih
      _ = (d + 1) ^ (n + 1) * S.card := by rw [pow_succ]; ac_rfl

/-- Once every conflicting candidate is localized in `k` closed-neighborhood
rounds of `P`, the degree bound gives an order-independent conflict cap.
The next theorem supplies `hlocal` from connectedness. -/
theorem card_conflicts_le_of_local
    (G : SimpleGraph V)
    (boundarySet massSet : Finset V → ℝ)
    (b : ℝ) (k d : ℕ)
    (hdeg : ∀ v, G.degree v ≤ d)
    (P : Finset V) (hP : P.card ≤ k)
    (hlocal : ∀ Q ∈ conflicts G boundarySet massSet b k P,
      Q ⊆ iterNbr G k P) :
    (conflicts G boundarySet massSet b k P).card ≤
      2 ^ ((d + 1) ^ k * k) := by
  have hsub : conflicts G boundarySet massSet b k P ⊆
      (iterNbr G k P).powerset := by
    intro Q hQ
    exact Finset.mem_powerset.mpr (hlocal Q hQ)
  calc
    (conflicts G boundarySet massSet b k P).card ≤
        (iterNbr G k P).powerset.card := Finset.card_le_card hsub
    _ = 2 ^ (iterNbr G k P).card := Finset.card_powerset _
    _ ≤ 2 ^ ((d + 1) ^ k * P.card) := by
      exact Nat.pow_le_pow_right (by decide) (card_iterNbr_le G d k hdeg P)
    _ ≤ 2 ^ ((d + 1) ^ k * k) := by
      exact Nat.pow_le_pow_right (by decide)
        (Nat.mul_le_mul_left _ hP)

/-- Uniform conflict bound for all eligible connected sets of size at most
`k` in a graph of maximum degree `d`. It is independent of graph order,
weights, and the particular eligible set. -/
theorem card_conflicts_le
    (G : SimpleGraph V) (boundarySet massSet : Finset V → ℝ)
    (b : ℝ) (k d : ℕ)
    (hdeg : ∀ v, G.degree v ≤ d)
    (P : Finset V) (hP : P.card ≤ k) :
    (conflicts G boundarySet massSet b k P).card ≤
      2 ^ ((d + 1) ^ k * k) := by
  apply card_conflicts_le_of_local G boundarySet massSet b k d hdeg P hP
  intro Q hQ
  have hq : Q ∈ (eligibleSets G boundarySet massSet b k).filter
      (fun R => (P ∩ R).Nonempty) := hQ
  obtain ⟨helig, hoverlap⟩ := Finset.mem_filter.mp hq
  obtain ⟨_, hne, hsize, hconn, hbd⟩ := Finset.mem_filter.mp helig
  exact connected_subset_iterNbr G P Q k hsize hconn hoverlap

variable {C E : Type*} [Fintype C] [DecidableEq C] [Fintype E]

end ryo.Planar.BoundedConflict
end Unit294
section Unit295
-- ryo.TargetPrivateCandidateSlots
/-! A vertex-private priority address for each nonempty candidate.
The first coordinate is its least base-marked vertex; the second is the
set of its vertex marks. On the collision-free event this address is
injective and equivariant under relabeling. A vertex's private label can
therefore contain one independent priority digit per finite mark-set. -/
namespace ryo.Planar.TargetPrivateCandidateSlots

open scoped Classical

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {q : ℕ}
open ryo.Planar.BoundedConflict

omit [Fintype V] [DecidableEq V] in
theorem anchor_mem (mark : V → Fin q)
    (P : Finset V) (hP : P.Nonempty) :
    anchor mark P hP ∈ P :=
  (Classical.choose_spec (exists_minMark mark P hP)).1

omit [Fintype V] [DecidableEq V] in
theorem anchor_mark (mark : V → Fin q)
    (P : Finset V) (hP : P.Nonempty) :
    mark (anchor mark P hP) = minMark mark P hP :=
  (Classical.choose_spec (exists_minMark mark P hP)).2

noncomputable def slot (mark : V → Fin q)
    (P : Finset V) (hP : P.Nonempty) : V × Finset (Fin q) :=
  (anchor mark P hP, P.image mark)

omit [Fintype V] in
/-- Global injectivity is unnecessary: marks only need to be distinct on
the union of the two candidates whose bank addresses are compared. -/
theorem slot_injective_local (mark : V → Fin q)
    {P Q : Finset V} (hP : P.Nonempty) (hQ : Q.Nonempty)
    (hinj : Set.InjOn mark (↑(P ∪ Q) : Set V))
    (h : slot mark P hP = slot mark Q hQ) : P = Q := by
  have himage : P.image mark = Q.image mark := congrArg Prod.snd h
  ext v
  constructor
  · intro hv
    have hvmark : mark v ∈ Q.image mark := by
      rw [← himage]
      exact Finset.mem_image.mpr ⟨v, hv, rfl⟩
    obtain ⟨w, hw, heq⟩ := Finset.mem_image.mp hvmark
    have hvw : v = w := hinj
      (Finset.mem_coe.mpr (Finset.mem_union_left Q hv))
      (Finset.mem_coe.mpr (Finset.mem_union_right P hw)) heq.symm
    exact hvw ▸ hw
  · intro hv
    have hvmark : mark v ∈ P.image mark := by
      rw [himage]
      exact Finset.mem_image.mpr ⟨v, hv, rfl⟩
    obtain ⟨w, hw, heq⟩ := Finset.mem_image.mp hvmark
    have hvw : v = w := hinj
      (Finset.mem_coe.mpr (Finset.mem_union_right P hv))
      (Finset.mem_coe.mpr (Finset.mem_union_left Q hw)) heq.symm
    exact hvw ▸ hw

omit [Fintype V] [DecidableEq V] in
/-- The least marked anchor transports under any vertex relabeling that
transports the base marks. -/
theorem anchor_relabel
    {V' : Type*} [Fintype V'] [DecidableEq V']
    (σ : V ≃ V') (mark : V → Fin q) (mark' : V' → Fin q)
    (P : Finset V) (hP : P.Nonempty)
    (hinj : Set.InjOn mark (↑P : Set V))
    (hmark : ∀ v, mark' (σ v) = mark v) :
    anchor mark' (P.image σ) (hP.image σ) = σ (anchor mark P hP) := by
  have hmin : minMark mark' (P.image σ) (hP.image σ) =
      minMark mark P hP := by
    unfold minMark
    congr 1
    ext i
    simp [Finset.mem_image, hmark]
  have hmem : anchor mark' (P.image σ) (hP.image σ) ∈ P.image σ :=
    anchor_mem mark' _ _
  obtain ⟨v, hv, heq⟩ := Finset.mem_image.mp hmem
  have hlabel : mark v = mark (anchor mark P hP) := by
    calc
      mark v = mark' (σ v) := (hmark v).symm
      _ = minMark mark' (P.image σ) (hP.image σ) := by
        rw [heq]
        exact anchor_mark mark' _ _
      _ = minMark mark P hP := hmin
      _ = mark (anchor mark P hP) := (anchor_mark mark P hP).symm
  have hvanchor : v = anchor mark P hP :=
    hinj (Finset.mem_coe.mpr hv)
      (Finset.mem_coe.mpr (anchor_mem mark P hP)) hlabel
  rw [← heq, hvanchor]

omit [Fintype V] [DecidableEq V] in
theorem candidatePriority_relabel
    {V' : Type*} [Fintype V'] [DecidableEq V'] {p : ℕ}
    (σ : V ≃ V')
    (label : V → Fin q × (Finset (Fin q) → Fin p))
    (label' : V' → Fin q × (Finset (Fin q) → Fin p))
    (P : Finset V) (hP : P.Nonempty)
    (hinj : Set.InjOn (fun v => (label v).1) (↑P : Set V))
    (hlabel : ∀ v, label' (σ v) = label v) :
    candidatePriority label' (P.image σ) (hP.image σ) =
      candidatePriority label P hP := by
  let mark : V → Fin q := fun v => (label v).1
  let mark' : V' → Fin q := fun v => (label' v).1
  have hmark (v : V) : mark' (σ v) = mark v :=
    congrArg Prod.fst (hlabel v)
  have ha := anchor_relabel σ mark mark' P hP hinj hmark
  have hi : (P.image σ).image mark' = P.image mark := by
    ext i
    simp [Finset.mem_image, hmark]
  unfold candidatePriority
  dsimp only
  rw [ha, hi, hlabel]

omit [Fintype V] in
/-- Simultaneously selected candidates cannot overlap, even when some
priority digits tie or base marks collide elsewhere in the graph. -/
theorem strictSelected_pairwise_disjoint {p : ℕ}
    (label : V → Fin q × (Finset (Fin q) → Fin p))
    (candidates : Finset (Finset V))
    {P Q : Finset V} (hP : P.Nonempty) (hQ : Q.Nonempty)
    (hselP : strictSelected label candidates P hP)
    (hselQ : strictSelected label candidates Q hQ)
    (hne : P ≠ Q) : Disjoint P Q := by
  apply Finset.disjoint_iff_inter_eq_empty.mpr
  by_contra hneInt
  have hi : (P ∩ Q).Nonempty := Finset.nonempty_iff_ne_empty.mpr hneInt
  have hp := hselP.2.2 Q hselQ.1 hQ hselQ.2.1 hne.symm hi
  have hq := hselQ.2.2 P hselP.1 hP hselP.2.1 hne (by simpa [Finset.inter_comm] using hi)
  exact (lt_asymm hp hq)

end ryo.Planar.TargetPrivateCandidateSlots
end Unit295
section Unit296
-- ryo.TargetPrivatePriorityProbability
/-! Uniform finite product count for a candidate's private priority digit
being zero while all competing candidate digits are nonzero. -/
namespace ryo.Planar.TargetPrivatePriorityProbability

open scoped Classical BigOperators

theorem target_zero_rivals_nonzero_count
    {D : Type*} [Fintype D] [DecidableEq D]
    (p : ℕ) (hp : 0 < p) (a : D) (S : Finset D) (ha : a ∉ S) :
    (Finset.univ.filter fun ω : D → Fin p =>
      ω a = ⟨0, hp⟩ ∧ ∀ d ∈ S, ω d ≠ ⟨0, hp⟩).card =
      ∏ d : D, if d = a then 1 else if d ∈ S then p - 1 else p := by
  classical
  let z : Fin p := ⟨0, hp⟩
  let choices : D → Finset (Fin p) := fun d =>
    if d = a then {z} else if d ∈ S then Finset.univ.erase z else Finset.univ
  have hset : (Finset.univ.filter fun ω : D → Fin p =>
      ω a = z ∧ ∀ d ∈ S, ω d ≠ z) = Fintype.piFinset choices := by
    ext ω
    simp only [Finset.mem_filter, Finset.mem_univ, true_and,
      Fintype.mem_piFinset]
    constructor
    · rintro ⟨hzero, hrivals⟩ d
      dsimp [choices]
      by_cases hd : d = a
      · subst d
        simp [hzero]
      · by_cases hs : d ∈ S
        · simp [hd, hs, hrivals d hs]
        · simp [hd, hs]
    · intro h
      constructor
      · have ha' := h a
        simpa [choices] using ha'
      · intro d hd
        have hda : d ≠ a := by
          intro heq
          exact ha (heq ▸ hd)
        have hd' := h d
        simpa [choices, hda, hd] using hd'
  rw [hset, Fintype.card_piFinset]
  apply Finset.prod_congr rfl
  intro d _
  dsimp [choices]
  by_cases hd : d = a
  · simp [hd]
  · by_cases hs : d ∈ S
    · simp [hd, hs, Finset.card_erase_of_mem]
    · simp [hd, hs]

private theorem product_zero_rivals_nonzero
    {D : Type*} [Fintype D] [DecidableEq D]
    (p : ℕ) (a : D) (S : Finset D) (ha : a ∉ S) :
    (∏ d : D, if d = a then 1 else if d ∈ S then p - 1 else p) =
      (p - 1) ^ S.card * p ^ ((Finset.univ \ insert a S).card) := by
  have h1 : {d ∈ (Finset.univ.filter fun x : D => x ≠ a) | d ∈ S} = S := by
    ext d
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · exact fun h => h.2
    · intro hd
      exact ⟨by intro heq; subst d; exact ha hd, hd⟩
  have h2 : {d ∈ (Finset.univ.filter fun x : D => x ≠ a) | d ∉ S} =
      Finset.univ \ insert a S := by
    ext d
    simp [Finset.mem_sdiff, Finset.mem_insert]
  simp [Finset.prod_ite, Finset.prod_const, h1, h2]

private theorem two_mul_pred_pow_ge (p s : ℕ)
    (hp : 0 < p) (hs : 2 * s ≤ p) :
    p ^ s ≤ 2 * (p - 1) ^ s := by
  have hpR : (0 : ℝ) < p := by exact_mod_cast hp
  have hle : (s : ℝ) / p ≤ 1 / 2 := by
    have hsR : (2 : ℝ) * s ≤ p := by exact_mod_cast hs
    apply (div_le_iff₀ hpR).mpr
    nlinarith
  have hber := (one_add_mul_le_pow (a := -(1 / (p : ℝ))) (n := s) (by
    have hpR1 : (1 : ℝ) ≤ p := by exact_mod_cast (show 1 ≤ p from hp)
    have hunit : 1 / (p : ℝ) ≤ 1 :=
      (div_le_iff₀ hpR).mpr (by simpa using hpR1)
    linarith))
  have hh : (1 / 2 : ℝ) ≤ (1 - 1 / (p : ℝ)) ^ s := by
    have hber' : 1 - (s : ℝ) / p ≤ (1 - 1 / (p : ℝ)) ^ s := by
      simpa [sub_eq_add_neg, div_eq_mul_inv, mul_neg, neg_mul] using hber
    linarith
  have hpow : (0 : ℝ) < (p : ℝ) ^ s := pow_pos hpR _
  have hpred : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by
    have heq : ((p - 1 : ℕ) : ℝ) + 1 = (p : ℝ) := by
      exact_mod_cast Nat.sub_add_cancel hp
    linarith
  have hratio : (1 - 1 / (p : ℝ)) ^ s =
      (((p - 1 : ℕ) : ℝ) ^ s) / ((p : ℝ) ^ s) := by
    rw [hpred]
    have heq : (1 - 1 / (p : ℝ)) = ((p : ℝ) - 1) / p := by
      field_simp
    rw [heq, div_pow]
  rw [hratio] at hh
  have hgoal : ((p : ℝ) ^ s) ≤ 2 * (((p - 1 : ℕ) : ℝ) ^ s) := by
    apply (le_div_iff₀ hpow).mp at hh
    nlinarith
  exact_mod_cast hgoal

/-- With independent `Fin (2L)` digits, the target gets digit zero and
all at most `L-1` rivals get nonzero digits in at least a `1/(4L)`
fraction of all assignments. The coordinates are concrete private-label
slots, not a permutation of candidate sets. -/
theorem target_zero_rivals_nonzero_fraction
    {D : Type*} [Fintype D] [DecidableEq D]
    (L : ℕ) (hL : 0 < L) (a : D) (S : Finset D)
    (ha : a ∉ S) (hS : S.card < L) :
    Fintype.card (D → Fin (2 * L)) ≤
      4 * L * (Finset.univ.filter fun ω : D → Fin (2 * L) =>
        ω a = ⟨0, by omega⟩ ∧
          ∀ d ∈ S, ω d ≠ ⟨0, by omega⟩).card := by
  let p := 2 * L
  let R := Finset.univ \ insert a S
  have hp : 0 < p := by dsimp [p]; omega
  have hs : 2 * S.card ≤ p := by dsimp [p]; omega
  have hpred := two_mul_pred_pow_ge p S.card hp hs
  have hgood : (Finset.univ.filter fun ω : D → Fin p =>
      ω a = ⟨0, hp⟩ ∧ ∀ d ∈ S, ω d ≠ ⟨0, hp⟩).card =
      (p - 1) ^ S.card * p ^ R.card := by
    rw [target_zero_rivals_nonzero_count p hp a S ha]
    exact product_zero_rivals_nonzero p a S ha
  have hcard : Fintype.card D = S.card + 1 + R.card := by
    have h : R.card + (insert a S).card = Fintype.card D := by
      simpa only [R, Finset.card_univ] using
        (Finset.card_sdiff_add_card_eq_card
          (Finset.subset_univ (insert a S)))
    simp [ha] at h
    omega
  have hfrac : Fintype.card (D → Fin p) ≤
      2 * p * (Finset.univ.filter fun ω : D → Fin p =>
        ω a = ⟨0, hp⟩ ∧ ∀ d ∈ S, ω d ≠ ⟨0, hp⟩).card := by
    rw [Fintype.card_fun, Fintype.card_fin, hcard, hgood]
    have hmul := Nat.mul_le_mul_right (p * p ^ R.card) hpred
    calc
      p ^ (S.card + 1 + R.card) = p ^ S.card * (p * p ^ R.card) := by
        rw [pow_add, pow_add]
        ring
      _ ≤ (2 * (p - 1) ^ S.card) * (p * p ^ R.card) := hmul
      _ = 2 * p * ((p - 1) ^ S.card * p ^ R.card) := by ring
  simpa [p, Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using hfrac

end ryo.Planar.TargetPrivatePriorityProbability
end Unit296
section Unit297
-- ryo.TargetPrivateEligibleWin
/-! Conditional private-label win probability for the actual eligible-set
family. The only condition is collision-free base marks on the bounded
union of candidates intersecting the target candidate. -/
namespace ryo.Planar.TargetPrivateEligibleWin

open scoped Classical BigOperators
open ryo.Planar.BoundedPartition
open ryo.Planar.TargetPrivateCandidateSlots
open ryo.Planar.TargetPrivatePriorityProbability

theorem eligible_strict_win_conditional_fraction
    {V : Type*} [Fintype V] [DecidableEq V]
    {q : ℕ} (mark : V → Fin q)
    (G : SimpleGraph V) (boundarySet massSet : Finset V → ℝ)
    (b : ℝ) (k L : ℕ) (hL : 0 < L)
    (P : Finset V) (hP : P ∈ eligibleSets G boundarySet massSet b k)
    (hconf : (conflicts G boundarySet massSet b k P).card ≤ L)
    (hguard : Set.InjOn mark
      (↑((conflicts G boundarySet massSet b k P).biUnion id) : Set V)) :
    let p := 2 * L
    let D := V × Finset (Fin q)
    let label : (D → Fin p) → V → Fin q × (Finset (Fin q) → Fin p) :=
      fun ω v => (mark v, fun key => ω (v, key))
    Fintype.card (D → Fin p) ≤
      4 * L * (Finset.univ.filter fun ω : D → Fin p =>
        strictSelected (label ω) (eligibleSets G boundarySet massSet b k)
          P (by
            obtain ⟨_, hne, _, _, _⟩ := Finset.mem_filter.mp hP
            exact hne)).card := by
  classical
  let cand := eligibleSets G boundarySet massSet b k
  let conf := conflicts G boundarySet massSet b k P
  let p := 2 * L
  let D := V × Finset (Fin q)
  let label : (D → Fin p) → V → Fin q × (Finset (Fin q) → Fin p) :=
    fun ω v => (mark v, fun key => ω (v, key))
  have hPne : P.Nonempty := (Finset.mem_filter.mp hP).2.1
  have hPconf : P ∈ conf := by
    apply Finset.mem_filter.mpr
    exact ⟨hP, by simpa using hPne⟩
  let C := conf
  let cP : C := ⟨P, hPconf⟩
  have hCne (Q : C) : Q.1.Nonempty :=
    (Finset.mem_filter.mp Q.2).1 |> fun h => (Finset.mem_filter.mp h).2.1
  let coord : C → D := fun Q => slot mark Q.1 (hCne Q)
  have hcoord : Function.Injective coord := by
    intro Q R h
    apply Subtype.ext
    apply slot_injective_local mark (hCne Q) (hCne R)
    · apply hguard.mono
      intro v hv
      have hv' : v ∈ Q.1 ∪ R.1 := Finset.mem_coe.mp hv
      rcases Finset.mem_union.mp hv' with hq | hr
      · exact Finset.mem_coe.mpr
          (Finset.mem_biUnion.mpr ⟨Q.1, Q.2, hq⟩)
      · exact Finset.mem_coe.mpr
          (Finset.mem_biUnion.mpr ⟨R.1, R.2, hr⟩)
    · exact h
  let rivals : Finset D := (Finset.univ.erase cP).image coord
  have ha : coord cP ∉ rivals := by
    intro ha'
    obtain ⟨Q, hQ, heq⟩ := Finset.mem_image.mp ha'
    have hneq : Q ≠ cP := (Finset.mem_erase.mp hQ).1
    exact hneq (hcoord heq)
  have hrivals : rivals.card < L := by
    have hcard : rivals.card ≤ (Finset.univ.erase cP).card :=
      Finset.card_image_le
    have herase : (Finset.univ.erase cP).card = conf.card - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ cP)]
      simp [C]
    rw [herase] at hcard
    have hbound : conf.card ≤ L := hconf
    omega
  have hp : 0 < p := by dsimp [p]; omega
  let z : Fin p := ⟨0, hp⟩
  let event : Finset (D → Fin p) := Finset.univ.filter fun ω =>
    ω (coord cP) = z ∧ ∀ d ∈ rivals, ω d ≠ z
  have hprob : Fintype.card (D → Fin p) ≤ 4 * L * event.card := by
    exact target_zero_rivals_nonzero_fraction L hL (coord cP)
      rivals ha hrivals
  have hsubset : event ⊆ (Finset.univ.filter fun ω : D → Fin p =>
      strictSelected (label ω) cand P hPne) := by
    intro ω hω
    obtain ⟨hzero, hrival⟩ := (Finset.mem_filter.mp hω).2
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, hP, ?_, ?_⟩
    · apply hguard.mono
      intro v hv
      exact Finset.mem_coe.mpr
        (Finset.mem_biUnion.mpr ⟨P, hPconf, Finset.mem_coe.mp hv⟩)
    · intro Q hQ hQne hQvalid hneq hinter
      have hQconf : Q ∈ conf := Finset.mem_filter.mpr ⟨hQ, hinter⟩
      let cQ : C := ⟨Q, hQconf⟩
      have hcQne : cQ ≠ cP := by
        intro heq
        exact hneq (congrArg Subtype.val heq)
      have hcmem : coord cQ ∈ rivals := by
        apply Finset.mem_image.mpr
        exact ⟨cQ, Finset.mem_erase.mpr ⟨hcQne, Finset.mem_univ _⟩, rfl⟩
      have hqnonzero := hrival (coord cQ) hcmem
      have hlt : ω (coord cP) < ω (coord cQ) := by
        rw [hzero]
        exact (@Fin.pos_iff_ne_zero p ⟨by omega⟩ (ω (coord cQ))).mpr hqnonzero
      exact hlt
  exact hprob.trans (Nat.mul_le_mul_left _ (Finset.card_le_card hsubset))

end ryo.Planar.TargetPrivateEligibleWin
end Unit297
section Unit298
-- ryo.TargetPrivateMarkCollision
/-! Uniform finite private base marks: two distinct inspected vertices
collide with exact probability `1/q`. -/
namespace ryo.Planar.TargetPrivateMarkCollision

open scoped Classical BigOperators

private def equalPairEquiv
    {V : Type*} [DecidableEq V] {q : ℕ}
    (u v : V) (huv : u ≠ v) :
    {ω : V → Fin q // ω u = ω v} ≃ ({x : V // x ≠ v} → Fin q) where
  toFun ω x := ω.1 x.1
  invFun f := ⟨fun x => if hx : x = v then f ⟨u, huv⟩ else f ⟨x, hx⟩, by
    simp [huv]⟩
  left_inv ω := by
    apply Subtype.ext
    funext x
    by_cases hx : x = v
    · subst x
      simpa using ω.2
    · simp [hx]
  right_inv f := by
    funext x
    simp [x.2]

theorem pair_collision_count
    {V : Type*} [Fintype V] [DecidableEq V]
    (q : ℕ) (u v : V) (huv : u ≠ v) :
    q * (Finset.univ.filter fun ω : V → Fin q => ω u = ω v).card =
      Fintype.card (V → Fin q) := by
  classical
  let T := {x : V // x ≠ v}
  have hevent : (Finset.univ.filter fun ω : V → Fin q => ω u = ω v).card =
      Fintype.card (T → Fin q) := by
    calc
      _ = Fintype.card {ω : V → Fin q // ω u = ω v} := by
        simp [Fintype.card_subtype]
      _ = Fintype.card (T → Fin q) :=
        Fintype.card_congr (equalPairEquiv u v huv)
  have hT : Fintype.card V = Fintype.card T + 1 := by
    have hsub : Fintype.card T = Fintype.card V - 1 := by
      simp [T]
    have hv : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨v⟩
    omega
  rw [hevent, Fintype.card_fun, Fintype.card_fun, hT, pow_succ]
  simp [mul_comm]

/-- A union bound over ordered distinct pairs in the inspected set.
The alphabet size may depend on the local set-size bound, but the theorem
does not require marks to be injective anywhere outside `S`. -/
theorem local_collision_count
    {V : Type*} [Fintype V] [DecidableEq V]
    (q : ℕ) (S : Finset V) :
    q * (Finset.univ.filter fun ω : V → Fin q =>
      ¬ Set.InjOn ω (↑S : Set V)).card ≤
      S.card * S.card * Fintype.card (V → Fin q) := by
  classical
  let pairs : Finset (V × V) :=
    (S.product S).filter fun uv => uv.1 ≠ uv.2
  let event (uv : V × V) : Finset (V → Fin q) :=
    Finset.univ.filter fun ω => ω uv.1 = ω uv.2
  let bad : Finset (V → Fin q) :=
    Finset.univ.filter fun ω => ¬ Set.InjOn ω (↑S : Set V)
  have hsub : bad ⊆ pairs.biUnion event := by
    intro ω hω
    have hbad := (Finset.mem_filter.mp hω).2
    unfold Set.InjOn at hbad
    push Not at hbad
    obtain ⟨u, hu, v, hv, heq, hne⟩ := hbad
    apply Finset.mem_biUnion.mpr
    refine ⟨(u, v), ?_, ?_⟩
    · apply Finset.mem_filter.mpr
      exact ⟨Finset.mem_product.mpr
        ⟨Finset.mem_coe.mp hu, Finset.mem_coe.mp hv⟩, hne⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq⟩
  have hsum : q * bad.card ≤
      ∑ uv ∈ pairs, q * (event uv).card := by
    calc
      q * bad.card ≤ q * (pairs.biUnion event).card :=
        Nat.mul_le_mul_left q (Finset.card_le_card hsub)
      _ ≤ q * ∑ uv ∈ pairs, (event uv).card :=
        Nat.mul_le_mul_left q Finset.card_biUnion_le
      _ = ∑ uv ∈ pairs, q * (event uv).card := by rw [Finset.mul_sum]
  have hevent (uv : V × V) (huv : uv ∈ pairs) :
      q * (event uv).card = Fintype.card (V → Fin q) := by
    exact pair_collision_count q uv.1 uv.2
      (Finset.mem_filter.mp huv).2
  have hpairs : pairs.card ≤ S.card * S.card := by
    calc
      pairs.card ≤ (S.product S).card :=
        Finset.card_le_card (Finset.filter_subset _ _)
      _ = S.card * S.card := Finset.card_product S S
  calc
    q * (Finset.univ.filter fun ω : V → Fin q =>
        ¬ Set.InjOn ω (↑S : Set V)).card = q * bad.card := rfl
    _ ≤ ∑ uv ∈ pairs, q * (event uv).card := hsum
    _ = ∑ uv ∈ pairs, Fintype.card (V → Fin q) := by
      apply Finset.sum_congr rfl
      intro uv huv
      exact hevent uv huv
    _ = pairs.card * Fintype.card (V → Fin q) := by
      simp [Finset.sum_const]
    _ ≤ S.card * S.card * Fintype.card (V → Fin q) :=
      Nat.mul_le_mul_right _ hpairs

/-- If the finite mark alphabet has at least twice the square of the
inspected local set size, at least half of all independent vertex-mark
assignments are collision-free there. -/
theorem local_injective_half
    {V : Type*} [Fintype V] [DecidableEq V]
    (q : ℕ) (hq : 0 < q) (S : Finset V)
    (hlarge : 2 * S.card * S.card ≤ q) :
    Fintype.card (V → Fin q) ≤
      2 * (Finset.univ.filter fun ω : V → Fin q =>
        Set.InjOn ω (↑S : Set V)).card := by
  classical
  let good := Finset.univ.filter fun ω : V → Fin q =>
    Set.InjOn ω (↑S : Set V)
  let bad := Finset.univ.filter fun ω : V → Fin q =>
    ¬ Set.InjOn ω (↑S : Set V)
  have hsplit : good.card + bad.card = Fintype.card (V → Fin q) := by
    have heq : good = badᶜ := by
      ext ω
      simp [good, bad]
    rw [heq, Finset.card_compl]
    exact Nat.sub_add_cancel (Finset.card_le_card (Finset.subset_univ bad))
  have hbad := local_collision_count q S
  change q * bad.card ≤ S.card * S.card * Fintype.card (V → Fin q) at hbad
  have hupper : 2 * q * bad.card ≤
      q * Fintype.card (V → Fin q) := by
    calc
      2 * q * bad.card ≤
          (2 * S.card * S.card) * Fintype.card (V → Fin q) := by
            nlinarith [hbad]
      _ ≤ q * Fintype.card (V → Fin q) :=
        Nat.mul_le_mul_right _ hlarge
  have hgoal : q * Fintype.card (V → Fin q) ≤
      q * (2 * good.card) := by
    nlinarith [hsplit, hupper]
  exact Nat.le_of_mul_le_mul_left hgoal hq

end ryo.Planar.TargetPrivateMarkCollision
end Unit298
section Unit299
-- ryo.TargetPrivateActualWin
/-! Two independent finite layers of vertex-private labels: base marks and
priority banks. The fixed alphabet sizes depend only on degree and the
eligible-set order bound, not on graph order. -/
namespace ryo.Planar.TargetPrivateActualWin

open scoped Classical BigOperators
open ryo.Planar.BoundedPartition ryo.Planar.BoundedConflict
open ryo.Planar.TargetPrivateCandidateSlots
open ryo.Planar.TargetPrivateEligibleWin
open ryo.Planar.TargetPrivateMarkCollision

private theorem two_layer_count
    {A B : Type*} [Fintype A] [Fintype B]
    (L : ℕ) (good : A → Prop) (selected : A → B → Prop)
    (hgood : Fintype.card A ≤
      2 * (Finset.univ.filter good).card)
    (hcond : ∀ a, good a → Fintype.card B ≤
      4 * L * (Finset.univ.filter fun b => selected a b).card) :
    Fintype.card (A × B) ≤
      8 * L * (Finset.univ.filter fun ab : A × B =>
        selected ab.1 ab.2).card := by
  classical
  let count (a : A) := (Finset.univ.filter fun b : B => selected a b).card
  have hsum : (Finset.univ.filter good).card * Fintype.card B ≤
      4 * L * ∑ a : A, count a := by
    have hleft : (Finset.univ.filter good).card * Fintype.card B =
        ∑ a : A, if good a then Fintype.card B else 0 := by
      rw [Finset.card_filter, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro a _
      by_cases ha : good a <;> simp [ha]
    rw [hleft, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro a _
    by_cases ha : good a
    · simpa [ha, count] using hcond a ha
    · simp [ha]
  have hcount : (∑ a : A, count a) =
      (Finset.univ.filter fun ab : A × B => selected ab.1 ab.2).card := by
    unfold count
    simp_rw [Finset.card_filter]
    rw [Fintype.sum_prod_type]
  have hmul := Nat.mul_le_mul_right (Fintype.card B) hgood
  rw [hcount] at hsum
  rw [Fintype.card_prod]
  nlinarith [hmul, hsum]

/-- Every candidate conflicting with `P` lies in a union of at most `L`
sets of order at most `k`. This is the exact local set inspected by the
collision guard for `P`. -/
theorem conflict_union_card_le
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (boundarySet massSet : Finset V → ℝ)
    (b : ℝ) (k L : ℕ) (P : Finset V)
    (hconf : (conflicts G boundarySet massSet b k P).card ≤ L) :
    ((conflicts G boundarySet massSet b k P).biUnion id).card ≤ L * k := by
  let conf := conflicts G boundarySet massSet b k P
  calc
    (conf.biUnion id).card ≤ conf.card * k := by
      apply Finset.card_biUnion_le_card_mul
      intro Q hQ
      exact (Finset.mem_filter.mp (Finset.mem_filter.mp hQ).1).2.2.1
    _ ≤ L * k := Nat.mul_le_mul_right k hconf

set_option maxHeartbeats 2000000 in
/-- Each actual eligible candidate wins its strict local priority contest
with probability at least `1/(8L)` under an entirely finite product of
independent private vertex labels. Base-mark collision control is required
only on this candidate's bounded conflict union. -/
theorem eligible_strict_win_unconditional_fraction
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (boundarySet massSet : Finset V → ℝ)
    (b : ℝ) (k d : ℕ)
    (hdeg : ∀ v, G.degree v ≤ d)
    (P : Finset V) (hP : P ∈ eligibleSets G boundarySet massSet b k) :
    let L := 2 ^ ((d + 1) ^ k * k)
    let q₀ := 2 * (L * k) * (L * k) + 1
    let p := 2 * L
    let D := V × Finset (Fin q₀)
    let label : ((V → Fin q₀) × (D → Fin p)) →
        V → Fin q₀ × (Finset (Fin q₀) → Fin p) :=
      fun ω v => (ω.1 v, fun key => ω.2 (v, key))
    Fintype.card ((V → Fin q₀) × (D → Fin p)) ≤
      8 * L * (Finset.univ.filter fun ω :
        (V → Fin q₀) × (D → Fin p) =>
        strictSelected (label ω) (eligibleSets G boundarySet massSet b k)
          P (by
            obtain ⟨_, hne, _, _, _⟩ := Finset.mem_filter.mp hP
            exact hne)).card := by
  classical
  let L := 2 ^ ((d + 1) ^ k * k)
  let q₀ := 2 * (L * k) * (L * k) + 1
  let p := 2 * L
  let D := V × Finset (Fin q₀)
  let conf := conflicts G boundarySet massSet b k P
  let U := conf.biUnion id
  have hPsize : P.card ≤ k := (Finset.mem_filter.mp hP).2.2.1
  have hconf : conf.card ≤ L :=
    card_conflicts_le G boundarySet massSet b k d hdeg P hPsize
  have hU : U.card ≤ L * k :=
    conflict_union_card_le G boundarySet massSet b k L P hconf
  have hq : 0 < q₀ := by dsimp [q₀]; omega
  have hlarge : 2 * U.card * U.card ≤ q₀ := by
    have hsquare := Nat.mul_self_le_mul_self hU
    dsimp [q₀]
    nlinarith
  have hL : 0 < L := by dsimp [L]; positivity
  have hgood : Fintype.card (V → Fin q₀) ≤
      2 * (Finset.univ.filter fun mark : V → Fin q₀ =>
        Set.InjOn mark (↑U : Set V)).card :=
    local_injective_half q₀ hq U hlarge
  have hcond (mark : V → Fin q₀)
      (hguard : Set.InjOn mark (↑U : Set V)) :
      Fintype.card (D → Fin p) ≤
      4 * L * (Finset.univ.filter fun bank : D → Fin p =>
        strictSelected
          (fun v => (mark v, fun key => bank (v, key)))
          (eligibleSets G boundarySet massSet b k) P
          (Finset.mem_filter.mp hP).2.1).card := by
    exact eligible_strict_win_conditional_fraction mark G boundarySet massSet
      b k L hL P hP hconf hguard
  let good : (V → Fin q₀) → Prop := fun mark =>
    Set.InjOn mark (↑U : Set V)
  let selected : (V → Fin q₀) → (D → Fin p) → Prop :=
    fun mark bank => strictSelected
      (fun v => (mark v, fun key => bank (v, key)))
      (eligibleSets G boundarySet massSet b k) P
      (Finset.mem_filter.mp hP).2.1
  have hgood' : Fintype.card (V → Fin q₀) ≤
      2 * (@Finset.filter _ good (Classical.decPred good) Finset.univ).card := by
    have heq : (@Finset.filter _ good (Classical.decPred good) Finset.univ) =
        (Finset.univ.filter fun mark : V → Fin q₀ =>
          Set.InjOn mark (↑U : Set V)) := by
      ext mark
      simp [good]
    rw [heq]
    exact hgood
  have hcond' (mark : V → Fin q₀) (hm : good mark) :
      Fintype.card (D → Fin p) ≤
      4 * L * (Finset.univ.filter fun bank => selected mark bank).card := by
    exact hcond mark hm
  have hres := two_layer_count L good selected hgood' hcond'
  simpa [good, selected, D, p, q₀, L] using hres

end ryo.Planar.TargetPrivateActualWin
end Unit299
section Unit300
-- ryo.TargetPrivateCandidateLocality
/-! Private candidate decisions depend on a bounded labeled neighborhood,
without a global ordering of all candidate sets. -/
namespace ryo.Planar.TargetPrivateCandidateLocality

open scoped Classical
open ryo.Planar.TargetPrivateCandidateSlots
open ryo.Planar.BoundedPartition
open ryo.Planar.BoundedConflict

theorem candidatePriority_local
    {V : Type*} [Fintype V] [DecidableEq V]
    {q p : ℕ}
    (label label' : V → Fin q × (Finset (Fin q) → Fin p))
    (P : Finset V) (hP : P.Nonempty)
    (hinj : Set.InjOn (fun v => (label v).1) (↑P : Set V))
    (heq : ∀ v ∈ P, label v = label' v) :
    candidatePriority label P hP = candidatePriority label' P hP := by
  classical
  let mark : V → Fin q := fun v => (label v).1
  let mark' : V → Fin q := fun v => (label' v).1
  have hmark (v : V) (hv : v ∈ P) : mark v = mark' v :=
    congrArg Prod.fst (heq v hv)
  have himage : P.image mark = P.image mark' := by
    apply Finset.image_congr
    intro v hv
    exact hmark v hv
  have hmin : minMark mark P hP = minMark mark' P hP := by
    unfold minMark
    simp only [himage]
  have ha : anchor mark P hP = anchor mark' P hP := by
    apply hinj (Finset.mem_coe.mpr (anchor_mem mark P hP))
      (Finset.mem_coe.mpr (anchor_mem mark' P hP))
    calc
      mark (anchor mark P hP) = minMark mark P hP := anchor_mark mark P hP
      _ = minMark mark' P hP := hmin
      _ = mark' (anchor mark' P hP) := (anchor_mark mark' P hP).symm
      _ = mark (anchor mark' P hP) :=
        (hmark _ (anchor_mem mark' P hP)).symm
  unfold candidatePriority
  dsimp only
  rw [ha, himage]
  exact congrArg (fun x : Fin q × (Finset (Fin q) → Fin p) =>
    x.2 (P.image mark')) (heq _ (anchor_mem mark' P hP))

end ryo.Planar.TargetPrivateCandidateLocality
end Unit300
section Unit301
-- ryo.TargetPrivateBoundaryTransport
/-! Weighted edge boundary and vertex mass commute with graph isomorphisms.
The intended use is the root-domain quotient isomorphism of a physical view. -/

namespace ryo.Planar.TargetPrivateBoundaryTransport

open scoped Classical BigOperators

private def pairCost_u301 {V : Type*} [DecidableEq V]
    (μ : V → ℝ) (P : Finset V) (a z : V) : ℝ :=
  if (a ∈ P) ≠ (z ∈ P) then min (μ a) (μ z) else 0

private theorem pairCost_sym_u301 {V : Type*} [DecidableEq V]
    (μ : V → ℝ) (P : Finset V) (a z : V) :
    pairCost_u301 μ P a z = pairCost_u301 μ P z a := by
  by_cases h : (a ∈ P) = (z ∈ P)
  · simp [pairCost_u301, h, eq_comm]
  · simp [pairCost_u301, h, eq_comm, min_comm]

private noncomputable def symCost_u301 {V : Type*} [DecidableEq V]
    (μ : V → ℝ) (P : Finset V) : Sym2 V → ℝ :=
  Sym2.lift ⟨pairCost_u301 μ P, pairCost_sym_u301 μ P⟩

private noncomputable def crosses {V : Type*} [DecidableEq V]
    (P : Finset V) : Sym2 V → Prop :=
  Sym2.lift ⟨fun a z => (a ∈ P) ≠ (z ∈ P), by
    intro a z
    exact propext ne_comm⟩

private theorem crosses_out {V : Type*} [DecidableEq V]
    (P : Finset V) (e : Sym2 V) :
    crosses P e ↔ (e.out.1 ∈ P) ≠ (e.out.2 ∈ P) := by
  conv_lhs => rw [← e.out_eq]
  exact Iff.rfl

private theorem edgeBoundary_filter
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (μ : V → ℝ) (P : Finset V) :
    edgeBoundary G μ P =
      ∑ e ∈ G.edgeFinset.filter (crosses P),
        min (μ e.out.1) (μ e.out.2) := by
  classical
  unfold edgeBoundary
  rw [Finset.sum_filter]
  rw [← Finset.sum_subtype G.edgeFinset (fun _ => Iff.rfl)
    (fun e => if (e.out.1 ∈ P) ≠ (e.out.2 ∈ P) then
      min (μ e.out.1) (μ e.out.2) else 0)]
  apply Finset.sum_congr rfl
  intro e he
  simp only [crosses_out]

private theorem mem_edgeFinset_iff_adj_out
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (e : Sym2 V) :
    e ∈ G.edgeFinset ↔ G.Adj e.out.1 e.out.2 := by
  calc
    e ∈ G.edgeFinset ↔ e ∈ G.edgeSet := G.mem_edgeFinset
    _ ↔ G.Adj e.out.1 e.out.2 := by
      conv_lhs => rw [← e.out_eq]
      exact G.mem_edgeSet

/-- Boundary cost is determined by adjacency on all pairs incident to the
candidate, without inspecting edges between vertices outside the candidate. -/
theorem edgeBoundary_eq_of_adj_on_candidate
    {V : Type*} [Fintype V] [DecidableEq V]
    (G H : SimpleGraph V) (μ : V → ℝ) (P : Finset V)
    (h : ∀ a z, a ∈ P ∨ z ∈ P → (G.Adj a z ↔ H.Adj a z)) :
    edgeBoundary G μ P = edgeBoundary H μ P := by
  classical
  rw [edgeBoundary_filter, edgeBoundary_filter]
  have hf : G.edgeFinset.filter (crosses P) =
      H.edgeFinset.filter (crosses P) := by
    apply Finset.ext
    intro e
    have hG := mem_edgeFinset_iff_adj_out G e
    have hH := mem_edgeFinset_iff_adj_out H e
    have hP : crosses P e → e.out.1 ∈ P ∨ e.out.2 ∈ P := by
      intro hc
      have hc' := (crosses_out P e).mp hc
      by_cases ha : e.out.1 ∈ P
      · exact Or.inl ha
      · exact Or.inr (by by_contra hz; exact hc' (by simp [ha, hz]))
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨hge, hc⟩
      exact ⟨hH.mpr ((h _ _ (hP hc)).mp (hG.mp hge)), hc⟩
    · rintro ⟨hhe, hc⟩
      exact ⟨hG.mpr ((h _ _ (hP hc)).mpr (hH.mp hhe)), hc⟩
  rw [hf]

theorem edgeBoundary_eq_of_mass_on_crossing_edges
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (μ ν : V → ℝ) (P : Finset V)
    (h : ∀ a z, G.Adj a z → (a ∈ P) ≠ (z ∈ P) →
      μ a = ν a ∧ μ z = ν z) :
    edgeBoundary G μ P = edgeBoundary G ν P := by
  classical
  unfold edgeBoundary
  apply Finset.sum_congr rfl
  intro e he
  by_cases hc : (e.1.out.1 ∈ P) ≠ (e.1.out.2 ∈ P)
  · obtain ⟨ha, hz⟩ := h _ _
      ((mem_edgeFinset_iff_adj_out G e.1).mp e.2) hc
    simp [hc, ha, hz]
  · simp [hc]

private theorem symCost_out_u301 {V : Type*} [DecidableEq V]
    (μ : V → ℝ) (P : Finset V) (e : Sym2 V) :
    symCost_u301 μ P e = pairCost_u301 μ P e.out.1 e.out.2 := by
  conv_lhs => rw [← e.out_eq]
  exact Sym2.lift_mk _ _ _

private theorem symCost_map
    {V W : Type*} [DecidableEq V] [DecidableEq W]
    (f : V ≃ W) (μ : V → ℝ) (μ' : W → ℝ)
    (hμ : ∀ v, μ' (f v) = μ v) (P : Finset V) (e : Sym2 V) :
    symCost_u301 μ P e = symCost_u301 μ' (P.image f) (Sym2.map f e) := by
  induction e using Sym2.ind with
  | _ a z =>
    simp only [symCost_u301, Sym2.lift_mk, Sym2.map_mk, pairCost_u301,
      Finset.mem_image]
    have ha : (∃ x ∈ P, f x = f a) ↔ a ∈ P := by
      simp [f.injective.eq_iff]
    have hz : (∃ x ∈ P, f x = f z) ↔ z ∈ P := by
      simp [f.injective.eq_iff]
    simp [ha, hz, hμ]

private noncomputable def edgeIndexEquiv
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) : G.edgeFinset ≃ G.edgeSet :=
  Equiv.subtypeEquivRight (fun e => G.mem_edgeFinset)

theorem edgeBoundary_iso
    {V W : Type*} [Fintype V] [DecidableEq V]
    [Fintype W] [DecidableEq W]
    (G : SimpleGraph V) (G' : SimpleGraph W)
    (f : G ≃g G') (μ : V → ℝ) (μ' : W → ℝ)
    (hμ : ∀ v, μ' (f v) = μ v) (P : Finset V) :
    edgeBoundary G μ P = edgeBoundary G' μ' (P.image f) := by
  classical
  unfold edgeBoundary
  change (∑ e : G.edgeFinset, pairCost_u301 μ P e.1.out.1 e.1.out.2) =
    ∑ e : G'.edgeFinset, pairCost_u301 μ' (P.image f) e.1.out.1 e.1.out.2
  simp_rw [← symCost_out_u301]
  let e : G.edgeFinset ≃ G'.edgeFinset :=
    (edgeIndexEquiv G).trans (f.mapEdgeSet.trans (edgeIndexEquiv G').symm)
  apply Fintype.sum_equiv e
  intro e
  exact symCost_map f μ μ' hμ P e.1

/-- A two-graph boundary comparison needs graph agreement only at edges
incident to the candidate, and masses only at its crossing edges. -/
theorem edgeBoundary_transport_local
    {V W : Type*} [Fintype V] [DecidableEq V]
    [Fintype W] [DecidableEq W]
    (G : SimpleGraph V) (G' : SimpleGraph W) (f : V ≃ W)
    (μ : V → ℝ) (μ' : W → ℝ) (P : Finset V)
    (hAdj : ∀ a z, a ∈ P ∨ z ∈ P →
      (G.Adj a z ↔ G'.Adj (f a) (f z)))
    (hMass : ∀ a z, G.Adj a z → (a ∈ P) ≠ (z ∈ P) →
      μ a = μ' (f a) ∧ μ z = μ' (f z)) :
    edgeBoundary G μ P = edgeBoundary G' μ' (P.image f) := by
  let J : SimpleGraph V := G'.comap f
  let e : J ≃g G' := ⟨f, by intro a z; rfl⟩
  calc
    edgeBoundary G μ P = edgeBoundary G (μ' ∘ f) P :=
      edgeBoundary_eq_of_mass_on_crossing_edges G μ (μ' ∘ f) P hMass
    _ = edgeBoundary J (μ' ∘ f) P :=
      edgeBoundary_eq_of_adj_on_candidate G J (μ' ∘ f) P hAdj
    _ = edgeBoundary G' μ' (P.image f) :=
      edgeBoundary_iso J G' e (μ' ∘ f) μ' (by intro v; rfl) P

theorem vertexMass_iso
    {V W : Type*} [Fintype V] [DecidableEq V]
    [Fintype W] [DecidableEq W]
    (f : V ≃ W) (μ : V → ℝ) (μ' : W → ℝ)
    (hμ : ∀ v, μ' (f v) = μ v) (P : Finset V) :
    vertexMass μ P = vertexMass μ' (P.image f) := by
  unfold vertexMass
  rw [Finset.sum_image]
  · exact Finset.sum_congr rfl (fun v hv => (hμ v).symm)
  · exact fun _ _ _ _ h => f.injective h

end ryo.Planar.TargetPrivateBoundaryTransport
end Unit301
section Unit303
-- ryo.TargetPrivateCandidateTransport
/-! Transport of the local, pre-priority part of a private candidate test. -/
namespace ryo.Planar.TargetPrivateCandidateTransport

open scoped Classical
open ryo.Planar.TargetPrivateBoundaryTransport
open ryo.Planar.BoundedPartition
open ryo.Planar.BoundedConflict
open ryo.Planar.TargetPrivateCandidateLocality
open ryo.Planar.TargetPrivateCandidateSlots
open ryo.Planar.BagState
open ryo.Planar.TargetChoice

theorem connected_candidate_image_iff
    {V W : Type*} [Fintype V] [DecidableEq V]
    [Fintype W] [DecidableEq W]
    (G : SimpleGraph V) (G' : SimpleGraph W) (f : V ≃ W)
    (Q : Finset V)
    (hAdj : ∀ a ∈ Q, ∀ z ∈ Q,
      G.Adj a z ↔ G'.Adj (f a) (f z)) :
    (G.induce (Q : Set V)).Connected ↔
      (G'.induce (Q.image f : Set W)).Connected := by
  let e : (Q : Set V) ≃ (Q.image f : Set W) :=
    f.subtypeEquiv (by intro x; simp [f.injective.eq_iff])
  let i : G.induce (Q : Set V) ≃g
      G'.induce (Q.image f : Set W) :=
    ⟨e, by
      intro a z
      exact (hAdj a.1 a.2 z.1 z.2).symm⟩
  exact i.connected_iff

/-- Candidate priorities are equivariant when private labels agree only on
the candidate. No global coupling of the label fields is required. -/
theorem candidatePriority_relabel_local
    {V W : Type*} [Fintype V] [DecidableEq V]
    [Fintype W] [DecidableEq W] {q p : ℕ}
    (f : V ≃ W)
    (label : V → Fin q × (Finset (Fin q) → Fin p))
    (label' : W → Fin q × (Finset (Fin q) → Fin p))
    (P : Finset V) (hP : P.Nonempty)
    (hinj : markedCandidateValid label P)
    (hlocal : ∀ v ∈ P, label' (f v) = label v) :
    candidatePriority label' (P.image f) (hP.image f) =
      candidatePriority label P hP := by
  let pulled : W → Fin q × (Finset (Fin q) → Fin p) :=
    fun w => label (f.symm w)
  have hvalid : markedCandidateValid pulled (P.image f) := by
    intro a ha b hb hmark
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp ha)
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hb)
    apply congrArg f
    exact hinj (Finset.mem_coe.mpr hx) (Finset.mem_coe.mpr hy)
      (by simpa [pulled] using hmark)
  have heq : ∀ w ∈ P.image f, pulled w = label' w := by
    intro w hw
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hw
    simpa [pulled] using (hlocal v hv).symm
  calc
    candidatePriority label' (P.image f) (hP.image f) =
        candidatePriority pulled (P.image f) (hP.image f) :=
      (candidatePriority_local pulled label' (P.image f)
        (hP.image f) hvalid heq).symm
    _ = candidatePriority label P hP := by
      apply candidatePriority_relabel f label pulled P hP hinj
      intro v
      simp [pulled]

theorem markedCandidateValid_relabel_local
    {V W : Type*} [Fintype V] [DecidableEq V]
    [Fintype W] [DecidableEq W] {q p : ℕ}
    (f : V ≃ W)
    (label : V → Fin q × (Finset (Fin q) → Fin p))
    (label' : W → Fin q × (Finset (Fin q) → Fin p))
    (P : Finset V)
    (hlocal : ∀ v ∈ P, label' (f v) = label v) :
    markedCandidateValid label P ↔
      markedCandidateValid label' (P.image f) := by
  constructor
  · intro h a ha b hb heq
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp ha)
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hb)
    apply congrArg f
    apply h (Finset.mem_coe.mpr hx) (Finset.mem_coe.mpr hy)
    simpa only [hlocal x hx, hlocal y hy] using heq
  · intro h a ha b hb heq
    apply f.injective
    apply h (Finset.mem_coe.mpr (Finset.mem_image.mpr
      ⟨a, Finset.mem_coe.mp ha, rfl⟩))
      (Finset.mem_coe.mpr (Finset.mem_image.mpr
      ⟨b, Finset.mem_coe.mp hb, rfl⟩))
    simpa only [hlocal a (Finset.mem_coe.mp ha),
      hlocal b (Finset.mem_coe.mp hb)] using heq

/-- A relabeling preserves the strict private-priority decision when it
preserves only the eligible competitors that meet the tested candidate. -/
theorem strictSelected_relabel_local
    {V W : Type*} [Fintype V] [DecidableEq V]
    [Fintype W] [DecidableEq W] {q p : ℕ}
    (f : V ≃ W)
    (E : Finset (Finset V)) (E' : Finset (Finset W))
    (label : V → Fin q × (Finset (Fin q) → Fin p))
    (label' : W → Fin q × (Finset (Fin q) → Fin p))
    (P : Finset V) (hPne : P.Nonempty)
    (hE : P ∈ E)
    (htrans : ∀ Q : Finset V, (P ∩ Q).Nonempty →
      (Q ∈ E ↔ Q.image f ∈ E'))
    (hlocal : ∀ Q : Finset V, (P ∩ Q).Nonempty → Q ∈ E →
      ∀ v ∈ Q, label' (f v) = label v) :
    strictSelected label E P hPne ↔
      strictSelected label' E' (P.image f) (hPne.image f) := by
  classical
  have hPmeet : (P ∩ P).Nonempty := by simpa using hPne
  have hE' : P.image f ∈ E' :=
    (htrans P hPmeet).mp hE
  have hPvalid := markedCandidateValid_relabel_local f label label' P
    (hlocal P hPmeet hE)
  have hMeet (Q : Finset V) :
      (P ∩ Q).Nonempty ↔
        (P.image f ∩ Q.image f).Nonempty := by
    rw [← Finset.image_inter P Q f.injective]
    constructor
    · exact fun h => h.image f
    · rintro ⟨y,hy⟩
      obtain ⟨x,hx,_⟩ := Finset.mem_image.mp hy
      exact ⟨x,hx⟩
  constructor
  · intro hsel
    refine ⟨hE', hPvalid.mp hsel.2.1, ?_⟩
    intro Q' hQ'E hQ'ne hQ'valid hneq hmeet'
    let Q : Finset V := Q'.image f.symm
    have hQimage : Q.image f = Q' := by simp [Q, Finset.image_image]
    have hmeet : (P ∩ Q).Nonempty := by
      apply (hMeet Q).mpr
      simpa only [hQimage] using hmeet'
    have hQE : Q ∈ E :=
      (htrans Q hmeet).mpr (by simpa only [hQimage] using hQ'E)
    have hQne : Q.Nonempty := by simpa [Q] using hQ'ne
    have hQvalid : markedCandidateValid label Q := by
      apply (markedCandidateValid_relabel_local f label label' Q
        (hlocal Q hmeet hQE)).mpr
      simpa only [hQimage] using hQ'valid
    have hQneq : Q ≠ P := by
      intro h
      apply hneq
      simpa only [hQimage] using congrArg (Finset.image f) h
    have hlt := hsel.2.2 Q hQE hQne hQvalid hQneq hmeet
    rw [← candidatePriority_relabel_local f label label' P hPne
        hsel.2.1 (hlocal P hPmeet hE),
      ← candidatePriority_relabel_local f label label' Q hQne
        hQvalid (hlocal Q hmeet hQE)] at hlt
    simpa only [hQimage] using hlt
  · intro hsel
    refine ⟨hE, hPvalid.mpr hsel.2.1, ?_⟩
    intro Q hQE hQne hQvalid hneq hmeet
    have hQ'E : Q.image f ∈ E' := (htrans Q hmeet).mp hQE
    have hQ'valid := (markedCandidateValid_relabel_local f label label' Q
      (hlocal Q hmeet hQE)).mp hQvalid
    have hQneq : Q.image f ≠ P.image f := by
      intro h
      exact hneq (Finset.image_injective f.injective h)
    have hlt := hsel.2.2 (Q.image f) hQ'E (hQne.image f)
      hQ'valid hQneq ((hMeet Q).mp hmeet)
    rw [candidatePriority_relabel_local f label label' P hPne
        (hPvalid.mpr hsel.2.1) (hlocal P hPmeet hE),
      candidatePriority_relabel_local f label label' Q hQne
        hQvalid (hlocal Q hmeet hQE)] at hlt
    exact hlt

theorem eligible_candidate_image_iff
    {V W : Type*} [Fintype V] [DecidableEq V]
    [Fintype W] [DecidableEq W]
    (G : SimpleGraph V) (G' : SimpleGraph W) (f : V ≃ W)
    (μ : V → ℝ) (μ' : W → ℝ) (b : ℝ) (k : ℕ)
    (Q : Finset V)
    (hAdj : ∀ a ∈ Q, ∀ z ∈ Q,
      G.Adj a z ↔ G'.Adj (f a) (f z))
    (hBoundary : edgeBoundary G μ Q =
      edgeBoundary G' μ' (Q.image f))
    (hMass : vertexMass μ Q = vertexMass μ' (Q.image f)) :
    Q ∈ eligibleSets G (edgeBoundary G μ) (vertexMass μ) b k ↔
      Q.image f ∈ eligibleSets G' (edgeBoundary G' μ')
        (vertexMass μ') b k := by
  classical
  rw [eligibleSets, Finset.mem_filter, eligibleSets, Finset.mem_filter]
  simp only [Finset.mem_univ, true_and]
  have hne : Q.Nonempty ↔ (Q.image f).Nonempty := by
    simp
  have hcard : (Q.image f).card = Q.card :=
    Finset.card_image_of_injective Q f.injective
  rw [hne, hcard, connected_candidate_image_iff G G' f Q hAdj,
    hBoundary, hMass]

end ryo.Planar.TargetPrivateCandidateTransport
end Unit303
section Unit304
-- ryo.TargetPrivateRestrictedView
/-! Radius control for private residual rounds on a shrinking active set. -/
namespace ryo.Planar.TargetPrivateRestrictedView

open scoped Classical
open ryo.Planar.TargetChoice
open ryo.Planar.TargetPrivateCandidateLocality
open ryo.Planar.TargetPrivateBoundaryTransport
open ryo.Planar.BagState
open ryo.Planar.BoundedPartition
open ryo.Planar.BoundedConflict
open ryo.Planar.TargetPrivateCandidateTransport
open ryo.Planar.TargetPrivateCandidateSlots

theorem quotient_mono_active
    {n : ℕ} {G : SimpleGraph (Fin n)}
    (S : State G) (U : Finset (Fin n)) (hU : U ⊆ S.active) :
    quotient S.H U S.bag ≤ quotient S.H S.active S.bag := by
  intro a z haz
  exact ⟨haz.1, hU haz.2.1, hU haz.2.2.1, haz.2.2.2⟩

theorem quotient_restrict_adj_iff
    {n : ℕ} {G : SimpleGraph (Fin n)}
    (S : State G) (U : Finset (Fin n)) (hU : U ⊆ S.active)
    (a z : Fin n) :
    (quotient S.H U S.bag).Adj a z ↔
      (quotient S.H S.active S.bag).Adj a z ∧
        a ∈ U ∧ z ∈ U := by
  constructor
  · intro haz
    exact ⟨(quotient_mono_active S U hU) haz,
      haz.2.1, haz.2.2.1⟩
  · rintro ⟨haz, ha, hz⟩
    exact ⟨haz.1, ha, hz, haz.2.2.2⟩

/-- The subtype graph used by the probabilistic private-round estimates
equals the induced restricted quotient. -/
theorem restricted_quotient_induce_eq
    {n : ℕ} {G : SimpleGraph (Fin n)}
    (S : State G) (U : Finset (Fin n)) (hU : U ⊆ S.active) :
    (quotient S.H U S.bag).induce (↑U : Set (Fin n)) =
      (quotient S.H S.active S.bag).induce (↑U : Set (Fin n)) := by
  ext a z
  change (quotient S.H U S.bag).Adj a.1 z.1 ↔
    (quotient S.H S.active S.bag).Adj a.1 z.1
  exact (quotient_restrict_adj_iff S U hU a.1 z.1).trans
    (and_iff_left ⟨a.2, z.2⟩)

/-- A connected restricted candidate touching the residual set lies
entirely in that set. This is the carrier fact needed for the subtype
probabilistic formulation. -/
theorem connected_restricted_candidate_subset
    {n : ℕ} {G : SimpleGraph (Fin n)} (S : State G)
    (U P : Finset (Fin n))
    (hconn : ((quotient S.H U S.bag).induce
      (P : Set (Fin n))).Connected)
    (v : Fin n) (hvP : v ∈ P) (hvU : v ∈ U) :
    P ⊆ U := by
  intro x hx
  let J := quotient S.H U S.bag
  have hreach : (J.induce (P : Set (Fin n))).Reachable
      ⟨x, by simpa using hx⟩ ⟨v, by simpa using hvP⟩ :=
    hconn _ _
  obtain ⟨p⟩ := hreach
  cases p with
  | nil => simpa using hvU
  | cons h p => exact h.2.1

theorem restrictedNextActive_subset
    {n p₀ p₁ : ℕ} {G : SimpleGraph (Fin n)}
    (S : State G) (U : Finset (Fin n)) (b : ℝ) (k : ℕ)
    (label : Fin n → Fin p₀ × (Finset (Fin p₀) → Fin p₁)) :
    restrictedNextActive S U b k label ⊆ U :=
  Finset.filter_subset _ _

theorem restrictedRounds_subset_initial
    {n p₀ p₁ : ℕ} {G : SimpleGraph (Fin n)}
    (S : State G) (U : Finset (Fin n)) (b : ℝ) (k : ℕ)
    (labels : ℕ → Fin n → Fin p₀ × (Finset (Fin p₀) → Fin p₁))
    (t : ℕ) : restrictedRounds S U b k labels t ⊆ U := by
  induction t with
  | zero => exact Finset.Subset.rfl
  | succ t ih =>
      exact (restrictedNextActive_subset S _ b k (labels t)).trans ih

end ryo.Planar.TargetPrivateRestrictedView
end Unit304
section Unit305
-- ryo.TargetPrivateRoundMass
/-! A finite, vertex-private sample-space interface for one eligible-set
selection round. It does not use a global permutation of candidates. -/
namespace ryo.Planar.TargetPrivateRoundMass

open scoped Classical BigOperators

theorem one_round_mass_of_candidate_win
    {V Ω : Type*} [Fintype V] [Fintype Ω] [DecidableEq V]
    (E : Finset (Finset V)) (μ : V → ℝ) (C : ℕ)
    (hC : 0 < C) (hμ : ∀ v, 0 ≤ μ v)
    (selected : Ω → Finset V → Prop)
    (hcover : (∑ v : V,
      if ∃ P ∈ E, v ∈ P then μ v else 0) ≥ (∑ v : V, μ v) / 2)
    (hwin : ∀ P ∈ E,
      Fintype.card Ω ≤ C * (Finset.univ.filter fun ω : Ω => selected ω P).card) :
    (2 * (C : ℝ)) *
      (∑ ω : Ω, ∑ v : V,
        if ∃ P ∈ E, selected ω P ∧ v ∈ P then 0 else μ v) ≤
      (2 * (C : ℝ) - 1) * (Fintype.card Ω : ℝ) * ∑ v : V, μ v := by
  classical
  let removed : Ω → V → Prop := fun ω v =>
    ∃ P ∈ E, selected ω P ∧ v ∈ P
  let covered : V → Prop := fun v => ∃ P ∈ E, v ∈ P
  have hpoint (v : V) (hv : covered v) :
      (Fintype.card Ω : ℝ) * μ v ≤
        (C : ℝ) * (∑ ω : Ω, if removed ω v then μ v else 0) := by
    obtain ⟨P, hPE, hvP⟩ := hv
    have hsub : (Finset.univ.filter fun ω : Ω => selected ω P) ⊆
        (Finset.univ.filter fun ω : Ω => removed ω v) := by
      intro ω hω
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        ⟨P, hPE, (Finset.mem_filter.mp hω).2, hvP⟩⟩
    have hn : Fintype.card Ω ≤ C *
        (Finset.univ.filter fun ω : Ω => removed ω v).card :=
      (hwin P hPE).trans (Nat.mul_le_mul_left C (Finset.card_le_card hsub))
    have hnR : (Fintype.card Ω : ℝ) ≤ (C : ℝ) *
        ((Finset.univ.filter fun ω : Ω => removed ω v).card : ℝ) := by
      exact_mod_cast hn
    have hsum : (∑ ω : Ω, if removed ω v then μ v else 0) =
        ((Finset.univ.filter fun ω : Ω => removed ω v).card : ℝ) * μ v := by
      rw [Finset.sum_ite]
      simp
    rw [hsum]
    nlinarith [mul_le_mul_of_nonneg_right hnR (hμ v)]
  have hremoved : (Fintype.card Ω : ℝ) *
      (∑ v : V, if covered v then μ v else 0) ≤
      (C : ℝ) * (∑ ω : Ω, ∑ v : V,
        if removed ω v then μ v else 0) := by
    calc
      _ = ∑ v : V, (Fintype.card Ω : ℝ) *
          (if covered v then μ v else 0) := by rw [Finset.mul_sum]
      _ ≤ ∑ v : V, (C : ℝ) *
          (∑ ω : Ω, if removed ω v then μ v else 0) := by
            apply Finset.sum_le_sum
            intro v _
            by_cases hv : covered v
            · simpa [hv] using hpoint v hv
            · simp only [if_neg hv, mul_zero]
              apply mul_nonneg (by exact_mod_cast hC.le)
              apply Finset.sum_nonneg
              intro ω _
              split_ifs <;> simp [hμ v]
      _ = _ := by rw [← Finset.mul_sum, Finset.sum_comm]
  have htotal :
      (∑ ω : Ω, ∑ v : V, if removed ω v then 0 else μ v) +
      (∑ ω : Ω, ∑ v : V, if removed ω v then μ v else 0) =
      (Fintype.card Ω : ℝ) * ∑ v : V, μ v := by
    rw [← Finset.sum_add_distrib]
    simp_rw [← Finset.sum_add_distrib]
    have heq : ∀ ω : Ω, ∀ v : V,
        (if removed ω v then 0 else μ v) +
        (if removed ω v then μ v else 0) = μ v := by
      intro ω v
      split_ifs <;> simp
    simp_rw [heq]
    simp
  have hcard : (0 : ℝ) ≤ Fintype.card Ω := by positivity
  have hhalf := mul_le_mul_of_nonneg_left hcover hcard
  have hCR : (0 : ℝ) ≤ C := by exact_mod_cast hC.le
  dsimp only [removed] at hremoved htotal ⊢
  nlinarith [hremoved, hhalf, htotal]

end ryo.Planar.TargetPrivateRoundMass
end Unit305
section Unit306
-- ryo.TargetPrivateRoundCompose
/-! One concrete finite private-priority round, assuming only eligible-set
mass coverage and a degree bound. -/
namespace ryo.Planar.TargetPrivateRoundCompose

open scoped Classical BigOperators
open ryo.Planar.BoundedPartition
open ryo.Planar.TargetPrivateCandidateSlots
open ryo.Planar.TargetPrivateActualWin
open ryo.Planar.TargetPrivateRoundMass

set_option maxHeartbeats 400000 in
theorem actual_candidate_win
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (boundarySet massSet : Finset V → ℝ)
    (b : ℝ) (k d : ℕ) (hdeg : ∀ v, G.degree v ≤ d)
    (P : Finset V) (hP : P ∈ eligibleSets G boundarySet massSet b k) :
    Fintype.card (PrioritySample V d k) ≤
      8 * conflictCap d k *
        (Finset.univ.filter fun ω : PrioritySample V d k =>
          selected G boundarySet massSet b d k ω P).card := by
  classical
  have hPne : P.Nonempty := by
    unfold eligibleSets at hP
    exact (Finset.mem_filter.mp hP).2.1
  have hraw := eligible_strict_win_unconditional_fraction
    G boundarySet massSet b k d hdeg P hP
  have hraw' : Fintype.card (PrioritySample V d k) ≤
      8 * conflictCap d k *
        (Finset.univ.filter fun ω : PrioritySample V d k =>
          strictSelected (vertexLabel ω)
            (eligibleSets G boundarySet massSet b k) P hPne).card := by
    exact hraw
  have hsub : (Finset.univ.filter fun ω : PrioritySample V d k =>
      strictSelected (vertexLabel ω)
        (eligibleSets G boundarySet massSet b k) P hPne) ⊆
      (Finset.univ.filter fun ω : PrioritySample V d k =>
        selected G boundarySet massSet b d k ω P) := by
    intro ω hω
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      ⟨hPne, (Finset.mem_filter.mp hω).2⟩⟩
  exact hraw'.trans (Nat.mul_le_mul_left _ (Finset.card_le_card hsub))

set_option maxHeartbeats 400000 in
theorem one_graph_actual_round
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (μ : V → ℝ)
    (boundarySet massSet : Finset V → ℝ)
    (b : ℝ) (k d : ℕ)
    (hμ : ∀ v, 0 ≤ μ v)
    (hdeg : ∀ v, G.degree v ≤ d)
    (hcover : (∑ v : V,
      if ∃ P ∈ eligibleSets G boundarySet massSet b k, v ∈ P
      then μ v else 0) ≥ (∑ v : V, μ v) / 2) :
    (2 * ((8 * conflictCap d k : ℕ) : ℝ)) *
      (∑ ω : PrioritySample V d k, ∑ v : V,
        if ∃ P ∈ eligibleSets G boundarySet massSet b k,
          selected G boundarySet massSet b d k ω P ∧ v ∈ P
        then 0 else μ v) ≤
      (2 * ((8 * conflictCap d k : ℕ) : ℝ) - 1) *
        (Fintype.card (PrioritySample V d k) : ℝ) * ∑ v : V, μ v := by
  have hC : 0 < 8 * conflictCap d k := by
    unfold conflictCap
    positivity
  exact one_round_mass_of_candidate_win
    (eligibleSets G boundarySet massSet b k) μ (8 * conflictCap d k)
    hC hμ (selected G boundarySet massSet b d k)
    hcover (actual_candidate_win G boundarySet massSet b k d hdeg)

end ryo.Planar.TargetPrivateRoundCompose
end Unit306
section Unit307
-- ryo.TargetPrivateLabelEquiv
/-! The private sample is a product of one independent finite label per vertex.
The curried implementation is an equivalent coordinate presentation. -/
namespace ryo.Planar.TargetPrivateLabelEquiv

open scoped Classical BigOperators
open ryo.Planar.BoundedPartition
open ryo.Planar.TargetPrivateRoundCompose
open ryo.Planar.TargetPrivateCandidateSlots

/-- A function of labels on S has exactly the product multiplicity of
all unused vertex labels. -/
theorem projection_sum
    {V Label : Type*} [Fintype V] [DecidableEq V] [Fintype Label]
    (S : Finset V) (f : ((↑S : Set V) → Label) → ℝ) :
    (∑ ω : V → Label, f (fun s => ω s.1)) =
      (Fintype.card ({v : V // v ∉ S} → Label) : ℝ) *
        ∑ a : ((↑S : Set V) → Label), f a := by
  classical
  let e : (V → Label) ≃
      (((↑S : Set V) → Label) × ({v : V // v ∉ S} → Label)) :=
    Equiv.piEquivPiSubtypeProd (fun v => v ∈ S) (fun _ => Label)
  calc
    (∑ ω : V → Label, f (fun s => ω s.1)) =
        ∑ ab : (((↑S : Set V) → Label) ×
          ({v : V // v ∉ S} → Label)), f ab.1 := by
            apply Fintype.sum_equiv e
            intro ω
            rfl
    _ = (Fintype.card ({v : V // v ∉ S} → Label) : ℝ) *
        ∑ a : ((↑S : Set V) → Label), f a := by
          simp only [Fintype.sum_prod_type, Finset.sum_const,
            nsmul_eq_mul, Finset.card_univ]
          rw [Finset.mul_sum]

end ryo.Planar.TargetPrivateLabelEquiv
end Unit307
section Unit308
-- ryo.TargetEligibleVertexCoverage
/-! The small-cut witness covers at least half of the current residual
vertex mass by actual connected eligible sets. -/
namespace ryo.Planar.TargetEligibleVertexCoverage

open scoped Classical BigOperators
open ryo.Planar.EligibleMass ryo.Planar.BoundedPartition

theorem eligible_vertex_mass_half
    {V C E : Type*} [Fintype V] [DecidableEq V]
    [Fintype C] [DecidableEq C] [Fintype E]
    (G : SimpleGraph V) (src dst : E → C) (w : E → ℝ)
    (μ : V → ℝ) (mass : C → ℝ) (comp : V → C)
    (part : C → Finset V) (boundarySet massSet : Finset V → ℝ)
    (b : ℝ) (hb : 0 < b) (k : ℕ)
    (hw : ∀ e, 0 ≤ w e) (hμ : ∀ v, 0 ≤ μ v)
    (hbudget : crossingCost src dst w ≤ (b / 8) * ∑ c, mass c)
    (hne : ∀ c, (part c).Nonempty)
    (hsize : ∀ c, (part c).card ≤ k)
    (hconn : ∀ c, (G.induce (part c : Set V)).Connected)
    (hboundary : ∀ c, boundarySet (part c) = boundary src dst w c)
    (hmassSet : ∀ c, massSet (part c) = mass c)
    (hmass : ∀ c, mass c = ∑ v, if comp v = c then μ v else 0)
    (hpart : ∀ v, v ∈ part (comp v)) :
    (∑ v, if ∃ P ∈ eligibleSets G boundarySet massSet b k, v ∈ P
      then μ v else 0) ≥ (∑ v, μ v) / 2 := by
  let good : C → Prop := fun c =>
    boundary src dst w c ≤ (b / 2) * mass c
  have hcovered (v : V) (hv : good (comp v)) :
      ∃ P ∈ eligibleSets G boundarySet massSet b k, v ∈ P := by
    refine ⟨part (comp v), ?_, hpart v⟩
    simp only [eligibleSets, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨hne _, hsize _, hconn _, by
      rw [hboundary _, hmassSet _]
      exact hv⟩
  have hpoint (v : V) :
      (if good (comp v) then μ v else 0) ≤
        (if ∃ P ∈ eligibleSets G boundarySet massSet b k, v ∈ P
          then μ v else 0) := by
    by_cases hv : good (comp v)
    · simp [hv, hcovered v hv]
    · by_cases hc : ∃ P ∈ eligibleSets G boundarySet massSet b k, v ∈ P
      · simp [hv, hc, hμ v]
      · simp [hv, hc]
  have hfiber :
      (∑ v, if good (comp v) then μ v else 0) =
        ∑ c, if good c then mass c else 0 := by
    calc
      (∑ v, if good (comp v) then μ v else 0) =
          ∑ v, ∑ c, if comp v = c then
            (if good c then μ v else 0) else 0 := by
          apply Finset.sum_congr rfl
          intro v _
          simp
      _ = ∑ c, ∑ v, if comp v = c then
            (if good c then μ v else 0) else 0 := Finset.sum_comm
      _ = ∑ c, if good c then mass c else 0 := by
          apply Finset.sum_congr rfl
          intro c _
          by_cases hc : good c
          · simp [hc, hmass c]
          · simp [hc]
  have htotal : (∑ c, mass c) = ∑ v, μ v := by
    simp_rw [hmass]
    rw [Finset.sum_comm]
    simp
  have hgood := good_mass_half src dst w mass hw b hb hbudget
  change (∑ c, if good c then mass c else 0) ≥
    (∑ c, mass c) / 2 at hgood
  calc
    (∑ v, if ∃ P ∈ eligibleSets G boundarySet massSet b k, v ∈ P
        then μ v else 0) ≥
      ∑ v, if good (comp v) then μ v else 0 := by
        apply Finset.sum_le_sum
        intro v _
        exact hpoint v
    _ = ∑ c, if good c then mass c else 0 := hfiber
    _ ≥ (∑ c, mass c) / 2 := hgood
    _ = (∑ v, μ v) / 2 := by rw [htotal]

end ryo.Planar.TargetEligibleVertexCoverage
end Unit308
section Unit309
-- ryo.TargetIntrinsicCutComponents
/-! Extract the eligible-set coverage witness from an actual spanning cut
graph. Edges and their weights come from the graph's edge finset. -/
namespace ryo.Planar.TargetIntrinsicCutComponents

open scoped Classical BigOperators
open ryo.Planar.EligibleMass ryo.Planar.BoundedPartition
open ryo.Planar.TargetEligibleVertexCoverage

theorem eligible_coverage_of_spanning_cut
    {V : Type*} [Fintype V] [DecidableEq V]
    (G H : SimpleGraph V) (hHG : H ≤ G)
    (μ : V → ℝ) (w : G.edgeFinset → ℝ)
    (b : ℝ) (hb : 0 < b) (k : ℕ)
    (hμ : ∀ v, 0 ≤ μ v) (hw : ∀ e, 0 ≤ w e)
    (hcut : (∑ e : G.edgeFinset,
      if H.Adj e.1.out.1 e.1.out.2 then 0 else w e) ≤
      (b / 8) * ∑ v, μ v)
    (hsize : ∀ C : H.ConnectedComponent, C.supp.toFinset.card ≤ k) :
    let massSet : Finset V → ℝ := fun P => ∑ v ∈ P, μ v
    let boundarySet : Finset V → ℝ := fun P =>
      ∑ e : G.edgeFinset,
        if (e.1.out.1 ∈ P) ≠ (e.1.out.2 ∈ P) then w e else 0
    (∑ v, if ∃ P ∈ eligibleSets G boundarySet massSet b k, v ∈ P
      then μ v else 0) ≥ (∑ v, μ v) / 2 := by
  classical
  let E := G.edgeFinset
  let src : E → V := fun e => e.1.out.1
  let dst : E → V := fun e => e.1.out.2
  let comp : V → H.ConnectedComponent := H.connectedComponentMk
  let part : H.ConnectedComponent → Finset V := fun C => C.supp.toFinset
  let massSet : Finset V → ℝ := fun P => ∑ v ∈ P, μ v
  let boundarySet : Finset V → ℝ := fun P =>
    ∑ e : E, if (src e ∈ P) ≠ (dst e ∈ P) then w e else 0
  let mass : H.ConnectedComponent → ℝ := fun C =>
    ∑ v, if comp v = C then μ v else 0
  have htotal : (∑ C, mass C) = ∑ v, μ v := by
    dsimp [mass]
    rw [Finset.sum_comm]
    simp
  have hbudget : crossingCost (comp ∘ src) (comp ∘ dst) w ≤
      (b / 8) * ∑ C, mass C := by
    rw [htotal]
    calc
      crossingCost (comp ∘ src) (comp ∘ dst) w ≤
          ∑ e : E, if H.Adj (src e) (dst e) then 0 else w e := by
            unfold crossingCost
            apply Finset.sum_le_sum
            intro e _
            by_cases hc : comp (src e) = comp (dst e)
            · by_cases ha : H.Adj (src e) (dst e)
              · simp [Function.comp, hc, ha]
              · simp [Function.comp, hc, ha, hw e]
            · have hn : ¬H.Adj (src e) (dst e) := by
                intro ha
                exact hc (SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj ha)
              simp [Function.comp, hc, hn]
      _ ≤ (b / 8) * ∑ v, μ v := hcut
  have hne (C : H.ConnectedComponent) : (part C).Nonempty := by
    obtain ⟨v, hv⟩ := C.nonempty_supp
    exact ⟨v, Set.mem_toFinset.mpr hv⟩
  have hconn (C : H.ConnectedComponent) :
      (G.induce (part C : Set V)).Connected := by
    have hle : H.induce C.supp ≤ G.induce C.supp := by
      intro u v ha
      exact hHG ha
    have h := C.connected_toSimpleGraph.mono hle
    have heq : (↑(part C) : Set V) = C.supp := by
      ext v
      simp [part]
    rw [heq]
    exact h
  have hboundary (C : H.ConnectedComponent) :
      boundarySet (part C) = boundary (comp ∘ src) (comp ∘ dst) w C := by
    unfold boundarySet boundary
    apply Finset.sum_congr rfl
    intro e _
    have hs : src e ∈ part C ↔ comp (src e) = C := by
      simp [part, comp, SimpleGraph.ConnectedComponent.mem_supp_iff]
    have hd : dst e ∈ part C ↔ comp (dst e) = C := by
      simp [part, comp, SimpleGraph.ConnectedComponent.mem_supp_iff]
    by_cases hsc : comp (src e) = C
    · by_cases hdc : comp (dst e) = C
      · simp [hs, hd, hsc, hdc]
      · have hdc' : C ≠ comp (dst e) := Ne.symm hdc
        simp [hs, hd, hsc, hdc, hdc', Function.comp]
    · by_cases hdc : comp (dst e) = C
      · simp [hs, hd, hsc, hdc, Function.comp]
      · simp [hs, hd, hsc, hdc, Function.comp]
  have hmassSet (C : H.ConnectedComponent) : massSet (part C) = mass C := by
    have hset : C.supp.toFinset =
        Finset.univ.filter (fun v => comp v = C) := by
      ext v
      simp [comp]
    simp only [massSet, part, mass]
    rw [Finset.sum_ite]
    simp [hset]
  have hpart (v : V) : v ∈ part (comp v) := by
    simp [part, comp, SimpleGraph.ConnectedComponent.mem_supp_iff]
  have h := eligible_vertex_mass_half G (comp ∘ src) (comp ∘ dst) w
    μ mass comp part boundarySet massSet b hb k hw hμ hbudget
    hne (by intro C; simpa [part] using hsize C) hconn hboundary
    hmassSet (by intro C; rfl) hpart
  simpa [boundarySet, massSet, E, src, dst] using h

/-- The finite one-scale form of Setting 2's hereditary small-cut condition.
It applies to every induced vertex set, including every residual set arising
in later priority rounds. The cut cost is the sum of the actual graph-edge
weights `min (m x) (m y)` on edges deleted to form the spanning graph. -/
def HereditarySmallCutAt
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (m : V → ℝ) (b : ℝ) (k : ℕ) : Prop :=
  ∀ U : Finset V,
    ∃ H : SimpleGraph (↑U : Set V),
      H ≤ G.induce (↑U : Set V) ∧
      (∑ e : (G.induce (↑U : Set V)).edgeFinset,
        if H.Adj e.1.out.1 e.1.out.2 then 0 else
          min (m e.1.out.1.1) (m e.1.out.2.1)) ≤
        (b / 8) * ∑ v : (↑U : Set V), m v.1 ∧
      ∀ C : H.ConnectedComponent, C.supp.toFinset.card ≤ k

/-- Heredity supplies eligible-set mass coverage on every actual residual
induced graph, with no auxiliary component labels or boundary premise. -/
theorem hereditary_eligible_coverage
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (m : V → ℝ)
    (b : ℝ) (hb : 0 < b) (k : ℕ)
    (hm : ∀ v, 0 ≤ m v)
    (hhered : HereditarySmallCutAt G m b k)
    (U : Finset V) :
    let GU := G.induce (↑U : Set V)
    let μ : (↑U : Set V) → ℝ := fun v => m v.1
    let w : GU.edgeFinset → ℝ := fun e =>
      min (μ e.1.out.1) (μ e.1.out.2)
    let massSet : Finset (↑U : Set V) → ℝ := fun P => ∑ v ∈ P, μ v
    let boundarySet : Finset (↑U : Set V) → ℝ := fun P =>
      ∑ e : GU.edgeFinset,
        if (e.1.out.1 ∈ P) ≠ (e.1.out.2 ∈ P) then w e else 0
    (∑ v : (↑U : Set V),
      if ∃ P ∈ eligibleSets GU boundarySet massSet b k, v ∈ P
      then μ v else 0) ≥ (∑ v : (↑U : Set V), μ v) / 2 := by
  classical
  obtain ⟨H, hHG, hcut, hsize⟩ := hhered U
  let GU := G.induce (↑U : Set V)
  let μ : (↑U : Set V) → ℝ := fun v => m v.1
  let w : GU.edgeFinset → ℝ := fun e =>
    min (μ e.1.out.1) (μ e.1.out.2)
  have hw (e : GU.edgeFinset) : 0 ≤ w e :=
    le_min (hm e.1.out.1.1) (hm e.1.out.2.1)
  have hμ (v : (↑U : Set V)) : 0 ≤ μ v := hm v.1
  exact eligible_coverage_of_spanning_cut GU H hHG μ w b hb k
    hμ hw hcut hsize

end ryo.Planar.TargetIntrinsicCutComponents
end Unit309
section Unit310
-- ryo.TargetPrivateHereditaryCompose
/-! The concrete private round on every residual induced graph, using
Setting 2's intrinsic hereditary weighted small-cut witness. -/
namespace ryo.Planar.TargetPrivateHereditaryCompose

open scoped Classical BigOperators
open ryo.Planar.BoundedPartition
open ryo.Planar.TargetIntrinsicCutComponents
open ryo.Planar.TargetPrivateRoundCompose

private theorem degree_induce_le
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (U : Finset V) (v : (↑U : Set V)) :
    (G.induce (↑U : Set V)).degree v ≤ G.degree v.1 := by
  classical
  let f : ((G.induce (↑U : Set V)).neighborSet v) →
      (G.neighborSet v.1) := fun x => ⟨x.1.1, x.2⟩
  have hf : Function.Injective f := by
    intro x y h
    apply Subtype.ext
    apply Subtype.ext
    exact congrArg (fun z : G.neighborSet v.1 => z.1) h
  simpa only [SimpleGraph.card_neighborSet_eq_degree] using
    (Fintype.card_le_of_injective f hf)

set_option maxHeartbeats 400000 in
theorem hereditary_actual_one_round_mass
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (m : V → ℝ)
    (b : ℝ) (hb : 0 < b) (k d : ℕ)
    (hm : ∀ v, 0 ≤ m v)
    (hdeg : ∀ v, G.degree v ≤ d)
    (hhered : HereditarySmallCutAt G m b k)
    (U : Finset V) :
    let GU := G.induce (↑U : Set V)
    let μ : (↑U : Set V) → ℝ := fun v => m v.1
    let w : GU.edgeFinset → ℝ := fun e =>
      min (μ e.1.out.1) (μ e.1.out.2)
    let massSet : Finset (↑U : Set V) → ℝ := fun P => ∑ v ∈ P, μ v
    let boundarySet : Finset (↑U : Set V) → ℝ := fun P =>
      ∑ e : GU.edgeFinset,
        if (e.1.out.1 ∈ P) ≠ (e.1.out.2 ∈ P) then w e else 0
    (2 * ((8 * conflictCap d k : ℕ) : ℝ)) *
      (∑ ω : PrioritySample (↑U : Set V) d k,
        ∑ v : (↑U : Set V),
        if ∃ P ∈ eligibleSets GU boundarySet massSet b k,
          selected GU boundarySet massSet b d k ω P ∧ v ∈ P
        then 0 else μ v) ≤
      (2 * ((8 * conflictCap d k : ℕ) : ℝ) - 1) *
        (Fintype.card (PrioritySample (↑U : Set V) d k) : ℝ) *
        ∑ v : (↑U : Set V), μ v := by
  classical
  let GU := G.induce (↑U : Set V)
  let μ : (↑U : Set V) → ℝ := fun v => m v.1
  let w : GU.edgeFinset → ℝ := fun e =>
    min (μ e.1.out.1) (μ e.1.out.2)
  let massSet : Finset (↑U : Set V) → ℝ := fun P => ∑ v ∈ P, μ v
  let boundarySet : Finset (↑U : Set V) → ℝ := fun P =>
    ∑ e : GU.edgeFinset,
      if (e.1.out.1 ∈ P) ≠ (e.1.out.2 ∈ P) then w e else 0
  have hμ (v : (↑U : Set V)) : 0 ≤ μ v := hm v.1
  have hcover : (∑ v : (↑U : Set V),
      if ∃ P ∈ eligibleSets GU boundarySet massSet b k, v ∈ P
      then μ v else 0) ≥ (∑ v : (↑U : Set V), μ v) / 2 :=
    hereditary_eligible_coverage G m b hb k hm hhered U
  have hdegU (v : (↑U : Set V)) : GU.degree v ≤ d :=
    (degree_induce_le G U v).trans (hdeg v.1)
  exact one_graph_actual_round GU μ boundarySet massSet b k d
    hμ hdegU hcover

end ryo.Planar.TargetPrivateHereditaryCompose
end Unit310
section Unit311
-- ryo.TargetPrivateGlobalSampling
/-! Exact extension multiplicity for restrictions of a common uniform
vertex-private sample to an arbitrary residual vertex set. -/
namespace ryo.Planar.TargetPrivateGlobalSampling

open scoped Classical BigOperators
open ryo.Planar.TargetPrivateLabelEquiv
open ryo.Planar.TargetPrivateRoundCompose
open ryo.Planar.TargetPrivateHereditaryCompose
open ryo.Planar.TargetIntrinsicCutComponents
open ryo.Planar.BoundedPartition

/-- A common product sample on all vertices induces the correct uniform
law on each residual vertex set, with no graph-order-dependent choice. -/
theorem projection_crossmul
    {V Label : Type*} [Fintype V] [DecidableEq V] [Fintype Label]
    (S : Finset V) (f : ((↑S : Set V) → Label) → ℝ) :
    (Fintype.card ((↑S : Set V) → Label) : ℝ) *
        (∑ ω : V → Label, f (fun s => ω s.1)) =
      (Fintype.card (V → Label) : ℝ) *
        ∑ a : ((↑S : Set V) → Label), f a := by
  classical
  have hproj := projection_sum S f
  let e : (V → Label) ≃
      (((↑S : Set V) → Label) × ({v : V // v ∉ S} → Label)) :=
    Equiv.piEquivPiSubtypeProd (fun v => v ∈ S) (fun _ => Label)
  have hcard : (Fintype.card (V → Label) : ℝ) =
      (Fintype.card ((↑S : Set V) → Label) : ℝ) *
        (Fintype.card ({v : V // v ∉ S} → Label) : ℝ) := by
    rw [Fintype.card_congr e, Fintype.card_prod]
    norm_cast
  rw [hproj, hcard]
  ring

/-- The same equality in the concrete mark-plus-priority-bank coordinates
used by the private candidate selector. -/
theorem actual_sample_crossmul
    {V : Type*} [Fintype V] [DecidableEq V]
    (S : Finset V) (d k : ℕ)
    (f : PrioritySample (↑S : Set V) d k → ℝ) :
    (Fintype.card (PrioritySample (↑S : Set V) d k) : ℝ) *
        (∑ label : V → VertexLabel d k,
          f (sampleEquiv.symm (fun s => label s.1))) =
      (Fintype.card (V → VertexLabel d k) : ℝ) *
        ∑ ω : PrioritySample (↑S : Set V) d k, f ω := by
  let e : PrioritySample (↑S : Set V) d k ≃
      ((↑S : Set V) → VertexLabel d k) := sampleEquiv
  have hcard : Fintype.card (PrioritySample (↑S : Set V) d k) =
      Fintype.card ((↑S : Set V) → VertexLabel d k) :=
    Fintype.card_congr e
  have hsum : (∑ a : ((↑S : Set V) → VertexLabel d k),
      f (e.symm a)) = ∑ ω : PrioritySample (↑S : Set V) d k, f ω := by
    apply Fintype.sum_equiv e.symm
    intro a
    rfl
  rw [hcard, ← hsum]
  exact projection_crossmul S (fun a => f (e.symm a))

/-- Transfer any cross-multiplied one-round estimate from the residual
sample to the common full-vertex private sample. -/
theorem transfer_residual_bound
    {V : Type*} [Fintype V] [DecidableEq V]
    (S : Finset V) (d k : ℕ)
    (f : PrioritySample (↑S : Set V) d k → ℝ)
    (C M : ℝ)
    (hlocal : C * (∑ ω : PrioritySample (↑S : Set V) d k, f ω) ≤
      (C - 1) *
        (Fintype.card (PrioritySample (↑S : Set V) d k) : ℝ) * M) :
    C * (∑ label : V → VertexLabel d k,
        f (sampleEquiv.symm (fun s => label s.1))) ≤
      (C - 1) * (Fintype.card (V → VertexLabel d k) : ℝ) * M := by
  let Ω := PrioritySample (↑S : Set V) d k
  let Γ := V → VertexLabel d k
  have hq : 0 < baseAlphabet d k := by
    dsimp [baseAlphabet]
    omega
  have hp : 0 < 2 * conflictCap d k := by
    dsimp [conflictCap]
    positivity
  have hΩ : Nonempty Ω :=
    ⟨(fun _ => ⟨0, hq⟩), (fun _ => ⟨0, hp⟩)⟩
  have hcΩ : (0 : ℝ) < Fintype.card Ω := by
    exact_mod_cast (Fintype.card_pos_iff.mpr hΩ)
  have hcΓ : (0 : ℝ) ≤ Fintype.card Γ := Nat.cast_nonneg _
  have htransfer := actual_sample_crossmul S d k f
  have hmul := mul_le_mul_of_nonneg_left hlocal hcΓ
  have hbound : (Fintype.card Ω : ℝ) *
      (C * (∑ label : Γ,
        f (sampleEquiv.symm (fun s => label s.1)))) ≤
      (Fintype.card Ω : ℝ) *
        ((C - 1) * (Fintype.card Γ : ℝ) * M) := by
    calc
      _ = C * (Fintype.card Γ : ℝ) * (∑ ω : Ω, f ω) := by
        calc
          _ = C * ((Fintype.card Ω : ℝ) *
              ∑ label : Γ, f (sampleEquiv.symm (fun s => label s.1))) := by ring
          _ = C * ((Fintype.card Γ : ℝ) * ∑ ω : Ω, f ω) :=
            congrArg (fun x : ℝ => C * x) htransfer
          _ = _ := by ring
      _ ≤ (Fintype.card Γ : ℝ) *
          ((C - 1) * (Fintype.card Ω : ℝ) * M) := by
            calc
              _ = (Fintype.card Γ : ℝ) *
                  (C * (∑ ω : Ω, f ω)) := by ring
              _ ≤ _ := hmul
      _ = _ := by ring
  nlinarith [hbound]

set_option maxHeartbeats 400000 in
/-- Every residual induced graph satisfies the concrete contraction while
all inputs use one full-vertex product sample of the same label alphabet. -/
theorem hereditary_global_one_round_mass
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (m : V → ℝ)
    (b : ℝ) (hb : 0 < b) (k d : ℕ)
    (hm : ∀ v, 0 ≤ m v)
    (hdeg : ∀ v, G.degree v ≤ d)
    (hhered : HereditarySmallCutAt G m b k)
    (U : Finset V) :
    let GU := G.induce (↑U : Set V)
    let μ : (↑U : Set V) → ℝ := fun v => m v.1
    let w : GU.edgeFinset → ℝ := fun e =>
      min (μ e.1.out.1) (μ e.1.out.2)
    let massSet : Finset (↑U : Set V) → ℝ := fun P => ∑ v ∈ P, μ v
    let boundarySet : Finset (↑U : Set V) → ℝ := fun P =>
      ∑ e : GU.edgeFinset,
        if (e.1.out.1 ∈ P) ≠ (e.1.out.2 ∈ P) then w e else 0
    (2 * ((8 * conflictCap d k : ℕ) : ℝ)) *
      (∑ label : V → VertexLabel d k,
        ∑ v : (↑U : Set V),
          if ∃ P ∈ eligibleSets GU boundarySet massSet b k,
            selected GU boundarySet massSet b d k
              (sampleEquiv.symm (fun s => label s.1)) P ∧ v ∈ P
          then 0 else μ v) ≤
      (2 * ((8 * conflictCap d k : ℕ) : ℝ) - 1) *
        (Fintype.card (V → VertexLabel d k) : ℝ) *
        ∑ v : (↑U : Set V), μ v := by
  classical
  let GU := G.induce (↑U : Set V)
  let μ : (↑U : Set V) → ℝ := fun v => m v.1
  let w : GU.edgeFinset → ℝ := fun e =>
    min (μ e.1.out.1) (μ e.1.out.2)
  let massSet : Finset (↑U : Set V) → ℝ := fun P => ∑ v ∈ P, μ v
  let boundarySet : Finset (↑U : Set V) → ℝ := fun P =>
    ∑ e : GU.edgeFinset,
      if (e.1.out.1 ∈ P) ≠ (e.1.out.2 ∈ P) then w e else 0
  let f : PrioritySample (↑U : Set V) d k → ℝ := fun ω =>
    ∑ v : (↑U : Set V),
      if ∃ P ∈ eligibleSets GU boundarySet massSet b k,
        selected GU boundarySet massSet b d k ω P ∧ v ∈ P
      then 0 else μ v
  have hlocal :
      (2 * ((8 * conflictCap d k : ℕ) : ℝ)) *
        (∑ ω : PrioritySample (↑U : Set V) d k, f ω) ≤
      (2 * ((8 * conflictCap d k : ℕ) : ℝ) - 1) *
        (Fintype.card (PrioritySample (↑U : Set V) d k) : ℝ) *
        ∑ v : (↑U : Set V), μ v := by
    exact hereditary_actual_one_round_mass G m b hb k d hm hdeg hhered U
  exact transfer_residual_bound U d k f
    (2 * ((8 * conflictCap d k : ℕ) : ℝ))
    (∑ v : (↑U : Set V), μ v) hlocal

end ryo.Planar.TargetPrivateGlobalSampling
end Unit311
section Unit312
-- ryo.TargetPrivateResidualStep
/-! The actual residual vertex set after one common-label private round. -/
namespace ryo.Planar.TargetPrivateResidualStep

open scoped Classical BigOperators
open ryo.Planar.BoundedPartition
open ryo.Planar.TargetPrivateRoundCompose
open ryo.Planar.TargetPrivateLabelEquiv
open ryo.Planar.TargetPrivateGlobalSampling
open ryo.Planar.TargetIntrinsicCutComponents

theorem nextResidual_subset
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (m : V → ℝ)
    (b : ℝ) (d k : ℕ) (U : Finset V)
    (label : V → VertexLabel d k) :
    nextResidual G m b d k U label ⊆ U := by
  intro v hv
  unfold nextResidual at hv
  obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hv
  exact u.2

theorem nextResidual_mass_eq
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (m : V → ℝ)
    (b : ℝ) (d k : ℕ) (U : Finset V)
    (label : V → VertexLabel d k) :
    let GU := G.induce (↑U : Set V)
    let μ : (↑U : Set V) → ℝ := fun v => m v.1
    let w : GU.edgeFinset → ℝ := fun e =>
      min (μ e.1.out.1) (μ e.1.out.2)
    let massSet : Finset (↑U : Set V) → ℝ := fun P => ∑ v ∈ P, μ v
    let boundarySet : Finset (↑U : Set V) → ℝ := fun P =>
      ∑ e : GU.edgeFinset,
        if (e.1.out.1 ∈ P) ≠ (e.1.out.2 ∈ P) then w e else 0
    (∑ v ∈ nextResidual G m b d k U label, m v) =
      ∑ v : (↑U : Set V),
        if ∃ P ∈ eligibleSets GU boundarySet massSet b k,
          selected GU boundarySet massSet b d k
            (sampleEquiv.symm (fun s => label s.1)) P ∧ v ∈ P
        then 0 else μ v := by
  classical
  let GU := G.induce (↑U : Set V)
  let μ : (↑U : Set V) → ℝ := fun v => m v.1
  let w : GU.edgeFinset → ℝ := fun e =>
    min (μ e.1.out.1) (μ e.1.out.2)
  let massSet : Finset (↑U : Set V) → ℝ := fun P => ∑ v ∈ P, μ v
  let boundarySet : Finset (↑U : Set V) → ℝ := fun P =>
    ∑ e : GU.edgeFinset,
      if (e.1.out.1 ∈ P) ≠ (e.1.out.2 ∈ P) then w e else 0
  let E : (↑U : Set V) → Prop := fun v =>
    ∃ P ∈ eligibleSets GU boundarySet massSet b k,
      selected GU boundarySet massSet b d k
        (sampleEquiv.symm (fun s => label s.1)) P ∧ v ∈ P
  change (∑ v ∈ (Finset.univ.filter fun u : (↑U : Set V) =>
      ¬E u).image Subtype.val, m v) =
    ∑ v : (↑U : Set V), if E v then 0 else μ v
  rw [Finset.sum_image (fun u _ v _ h => Subtype.ext h)]
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro v _
  by_cases h : E v
  · simp [h, μ]
  · simp [h, μ]

/-- The actual residual-vertex update contracts in expectation under the
same full-vertex private-label law for every induced residual input. -/
theorem nextResidual_expected_mass
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (m : V → ℝ)
    (b : ℝ) (hb : 0 < b) (k d : ℕ)
    (hm : ∀ v, 0 ≤ m v)
    (hdeg : ∀ v, G.degree v ≤ d)
    (hhered : HereditarySmallCutAt G m b k)
    (U : Finset V) :
    (2 * ((8 * conflictCap d k : ℕ) : ℝ)) *
      (∑ label : V → VertexLabel d k,
        ∑ v ∈ nextResidual G m b d k U label, m v) ≤
      (2 * ((8 * conflictCap d k : ℕ) : ℝ) - 1) *
        (Fintype.card (V → VertexLabel d k) : ℝ) *
        ∑ v : (↑U : Set V), m v.1 := by
  have h := hereditary_global_one_round_mass G m b hb k d hm hdeg hhered U
  classical
  simp_rw [nextResidual_mass_eq G m b d k U]
  exact h

end ryo.Planar.TargetPrivateResidualStep
end Unit312
section Unit313
-- ryo.TargetPrivateIteration
/-! Iterate the same finite private-label rule over every residual induced
subgraph using an input-order-independent product sample. -/
namespace ryo.Planar.TargetPrivateIteration

open scoped Classical BigOperators
open ryo.Planar.TargetPrivateRoundCompose
open ryo.Planar.TargetPrivateLabelEquiv
open ryo.Planar.TargetPrivateResidualStep
open ryo.Planar.TargetIntrinsicCutComponents

universe u

noncomputable instance historyFintype {Γ : Type*} [Fintype Γ]
    (n : ℕ) : Fintype (History Γ n) := by
  induction n with
  | zero => exact inferInstanceAs (Fintype PUnit)
  | succ n ih =>
      letI := ih
      exact inferInstanceAs (Fintype (History Γ n × Γ))

theorem history_card {Γ : Type*} [Fintype Γ] (n : ℕ) :
    Fintype.card (History Γ n) = Fintype.card Γ ^ n := by
  induction n with
  | zero =>
      change Fintype.card PUnit = 1
      simp
  | succ n ih =>
      change Fintype.card (History Γ n × Γ) =
        Fintype.card Γ ^ (n + 1)
      rw [Fintype.card_prod, ih, pow_succ]

theorem mass_eq_subtype
    {V : Type*} [Fintype V] [DecidableEq V]
    (m : V → ℝ) (U : Finset V) :
    (∑ v ∈ U, m v) = ∑ v : (↑U : Set V), m v.1 := by
  classical
  calc
    (∑ v ∈ U, m v) = ∑ v ∈ U.attach, m v.1 :=
      (Finset.sum_attach U m).symm
    _ = ∑ v : (↑U : Set V), m v.1 := by
      apply Finset.sum_congr
      · ext v
        simp
      · intro v _
        rfl

theorem history_one_step
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (m : V → ℝ)
    (b : ℝ) (hb : 0 < b) (k d : ℕ)
    (hm : ∀ v, 0 ≤ m v)
    (hdeg : ∀ v, G.degree v ≤ d)
    (hhered : HereditarySmallCutAt G m b k)
    (n : ℕ) :
    let Γ := V → VertexLabel d k
    let C : ℝ := 2 * ((8 * conflictCap d k : ℕ) : ℝ)
    C * (∑ h : History Γ (n+1),
      ∑ v ∈ residual G m b d k (n+1) h, m v) ≤
    (C - 1) * (Fintype.card Γ : ℝ) *
      ∑ h : History Γ n, ∑ v ∈ residual G m b d k n h, m v := by
  classical
  let Γ := V → VertexLabel d k
  let C : ℝ := 2 * ((8 * conflictCap d k : ℕ) : ℝ)
  have hper (h : History Γ n) :
      C * (∑ label : Γ,
        ∑ v ∈ nextResidual G m b d k (residual G m b d k n h)
          label, m v) ≤
      (C - 1) * (Fintype.card Γ : ℝ) *
        ∑ v ∈ residual G m b d k n h, m v := by
    have hi := nextResidual_expected_mass G m b hb k d hm hdeg hhered
      (residual G m b d k n h)
    rw [← mass_eq_subtype m (residual G m b d k n h)] at hi
    exact hi
  have hsum := Finset.sum_le_sum (s := Finset.univ)
    (fun h _ => hper h)
  dsimp only
  change C * (∑ h : History Γ n × Γ,
    ∑ v ∈ nextResidual G m b d k (residual G m b d k n h.1)
      h.2, m v) ≤
    (C - 1) * (Fintype.card Γ : ℝ) *
      ∑ h : History Γ n, ∑ v ∈ residual G m b d k n h, m v
  simp only [Fintype.sum_prod_type]
  calc
    C * (∑ h : History Γ n,
        ∑ label : Γ,
          ∑ v ∈ nextResidual G m b d k (residual G m b d k n h)
            label, m v) =
      ∑ h : History Γ n, C *
        (∑ label : Γ,
          ∑ v ∈ nextResidual G m b d k (residual G m b d k n h)
            label, m v) := by rw [Finset.mul_sum]
    _ ≤ ∑ h : History Γ n,
        (C - 1) * (Fintype.card Γ : ℝ) *
          ∑ v ∈ residual G m b d k n h, m v := hsum
    _ = _ := by rw [Finset.mul_sum]

/-- Finite-product one-step contraction iterates without selecting a
graph-dependent favorable history. -/
theorem geometric_from_crossmul
    (S : ℕ → ℝ) (C A : ℝ)
    (hC : 1 ≤ C) (hA : 0 ≤ A)
    (hstep : ∀ n, C * S (n + 1) ≤ (C - 1) * A * S n) (n : ℕ) :
    C ^ n * S n ≤ (C - 1) ^ n * A ^ n * S 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
      have hpow : 0 ≤ C ^ n := pow_nonneg (by linarith) _
      have hfactor : 0 ≤ (C - 1) * A :=
        mul_nonneg (by linarith) hA
      have hs := mul_le_mul_of_nonneg_left (hstep n) hpow
      have hi := mul_le_mul_of_nonneg_left ih hfactor
      calc
        C ^ (n + 1) * S (n + 1) =
            C ^ n * (C * S (n + 1)) := by rw [pow_succ]; ring
        _ ≤ C ^ n * ((C - 1) * A * S n) := hs
        _ = ((C - 1) * A) * (C ^ n * S n) := by ring
        _ ≤ ((C - 1) * A) *
            ((C - 1) ^ n * A ^ n * S 0) := hi
        _ = (C - 1) ^ (n + 1) * A ^ (n + 1) * S 0 := by
          rw [pow_succ, pow_succ]
          ring

theorem history_mass_geometric
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (m : V → ℝ)
    (b : ℝ) (hb : 0 < b) (k d : ℕ)
    (hm : ∀ v, 0 ≤ m v)
    (hdeg : ∀ v, G.degree v ≤ d)
    (hhered : HereditarySmallCutAt G m b k)
    (n : ℕ) :
    let Γ := V → VertexLabel d k
    let C : ℝ := 2 * ((8 * conflictCap d k : ℕ) : ℝ)
    C ^ n *
      (∑ h : History Γ n, ∑ v ∈ residual G m b d k n h, m v) ≤
    (C - 1) ^ n * (Fintype.card Γ : ℝ) ^ n *
      ∑ v : V, m v := by
  classical
  let Γ := V → VertexLabel d k
  let C : ℝ := 2 * ((8 * conflictCap d k : ℕ) : ℝ)
  let S : ℕ → ℝ := fun j =>
    ∑ h : History Γ j, ∑ v ∈ residual G m b d k j h, m v
  have hC : 1 ≤ C := by
    have hL : 0 < conflictCap d k := by
      dsimp [conflictCap]
      positivity
    dsimp [C]
    exact_mod_cast (show 1 ≤ 2 * (8 * conflictCap d k) by omega)
  have hA : (0 : ℝ) ≤ Fintype.card Γ := Nat.cast_nonneg _
  have hstep (j : ℕ) : C * S (j + 1) ≤
      (C - 1) * (Fintype.card Γ : ℝ) * S j :=
    history_one_step G m b hb k d hm hdeg hhered j
  have hzero : S 0 = ∑ v : V, m v := by
    change (∑ _ : PUnit, ∑ v ∈ (Finset.univ : Finset V), m v) =
      ∑ v : V, m v
    simp
  have hgeom := geometric_from_crossmul S C (Fintype.card Γ : ℝ)
    hC hA hstep n
  simpa only [S, hzero] using hgeom

end ryo.Planar.TargetPrivateIteration
end Unit313
section Unit314
-- ryo.TargetPrivateSubtypeBridge
/-! Compare the private residual process on the subtype graph with the
restricted quotient used in the rooted transport theorem. -/
namespace ryo.Planar.TargetPrivateSubtypeBridge

open scoped Classical BigOperators
open ryo.Planar.TargetPrivateRestrictedView
open ryo.Planar.TargetPrivateCandidateTransport
open ryo.Planar.TargetPrivateResidualStep
open ryo.Planar.TargetPrivateBoundaryTransport
open ryo.Planar.BoundedPartition
open ryo.Planar.TargetPrivateCandidateSlots
open ryo.Planar.TargetPrivateRoundCompose
open ryo.Planar.TargetPrivateLabelEquiv
open ryo.Planar.TargetPrivateIteration
open ryo.Planar.TargetIntrinsicCutComponents
open ryo.Planar.BagState

noncomputable def liftSet {V : Type*} [Fintype V] [DecidableEq V]
    (U P : Finset V) : Finset (↑U : Set V) :=
  Finset.univ.filter fun x => x.1 ∈ P

theorem mem_liftSet {V : Type*} [Fintype V] [DecidableEq V]
    (U P : Finset V) (x : (↑U : Set V)) :
    x ∈ liftSet U P ↔ x.1 ∈ P := by
  simp [liftSet]

theorem image_liftSet {V : Type*} [Fintype V] [DecidableEq V]
    (U P : Finset V) (hP : P ⊆ U) :
    (liftSet U P).image Subtype.val = P := by
  classical
  ext x
  constructor
  · intro hx
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
    exact (mem_liftSet U P y).mp hy
  · intro hx
    exact Finset.mem_image.mpr
      ⟨⟨x, hP hx⟩, (mem_liftSet U P _).mpr hx, rfl⟩

theorem liftSet_image {V : Type*} [Fintype V] [DecidableEq V]
    (U : Finset V) (P : Finset (↑U : Set V)) :
    liftSet U (P.image Subtype.val) = P := by
  classical
  ext x
  rw [mem_liftSet]
  constructor
  · intro hx
    obtain ⟨y, hy, heq⟩ := Finset.mem_image.mp hx
    have : y = x := Subtype.ext heq
    simpa [this] using hy
  · intro hx
    exact Finset.mem_image.mpr ⟨x, hx, rfl⟩

noncomputable def nestedCandidateEquiv
    {V : Type*} [Fintype V] [DecidableEq V]
    (U P : Finset V) (hP : P ⊆ U) :
    {x : (↑U : Set V) // x ∈ liftSet U P} ≃
      (↑P : Set V) where
  toFun x := ⟨x.1.1, (mem_liftSet U P x.1).mp x.2⟩
  invFun y := ⟨⟨y.1, hP y.2⟩, (mem_liftSet U P _).mpr y.2⟩
  left_inv x := by
    apply Subtype.ext
    apply Subtype.ext
    rfl
  right_inv y := by
    apply Subtype.ext
    rfl

noncomputable def nestedCandidateIso
    {V : Type*} [Fintype V] [DecidableEq V]
    (J : SimpleGraph V) (U P : Finset V) (hP : P ⊆ U) :
    ((J.induce (↑U : Set V)).induce
      (↑(liftSet U P) : Set (↑U : Set V))) ≃g
      (J.induce (↑P : Set V)) :=
  ⟨nestedCandidateEquiv U P hP, by intro x y; rfl⟩

theorem nestedCandidate_connected_iff
    {V : Type*} [Fintype V] [DecidableEq V]
    (J : SimpleGraph V) (U P : Finset V) (hP : P ⊆ U) :
    ((J.induce (↑U : Set V)).induce
      (↑(liftSet U P) : Set (↑U : Set V))).Connected ↔
      (J.induce (↑P : Set V)).Connected :=
  (nestedCandidateIso J U P hP).connected_iff

theorem liftSet_card
    {V : Type*} [Fintype V] [DecidableEq V]
    (U P : Finset V) (hP : P ⊆ U) :
    (liftSet U P).card = P.card := by
  conv_rhs => rw [← image_liftSet U P hP]
  exact (Finset.card_image_of_injective (liftSet U P)
    (fun x y h => Subtype.ext h)).symm

theorem liftSet_vertexMass
    {V : Type*} [Fintype V] [DecidableEq V]
    (U P : Finset V) (hP : P ⊆ U) (m : V → ℝ) :
    vertexMass (fun x : (↑U : Set V) => m x.1) (liftSet U P) =
      vertexMass m P := by
  unfold vertexMass
  conv_rhs => rw [← image_liftSet U P hP]
  rw [Finset.sum_image (fun x _ y _ h => Subtype.ext h)]

private def pairCost_u314 {V : Type*} [DecidableEq V]
    (μ : V → ℝ) (P : Finset V) (a z : V) : ℝ :=
  if (a ∈ P) ≠ (z ∈ P) then min (μ a) (μ z) else 0

private theorem pairCost_sym_u314 {V : Type*} [DecidableEq V]
    (μ : V → ℝ) (P : Finset V) (a z : V) :
    pairCost_u314 μ P a z = pairCost_u314 μ P z a := by
  by_cases h : (a ∈ P) = (z ∈ P)
  · simp [pairCost_u314, h, eq_comm]
  · simp [pairCost_u314, h, eq_comm, min_comm]

private noncomputable def symCost_u314 {V : Type*} [DecidableEq V]
    (μ : V → ℝ) (P : Finset V) : Sym2 V → ℝ :=
  Sym2.lift ⟨pairCost_u314 μ P, pairCost_sym_u314 μ P⟩

private theorem symCost_out_u314 {V : Type*} [DecidableEq V]
    (μ : V → ℝ) (P : Finset V) (e : Sym2 V) :
    symCost_u314 μ P e = pairCost_u314 μ P e.out.1 e.out.2 := by
  conv_lhs => rw [← e.out_eq]
  exact Sym2.lift_mk _ _ _

private theorem symCost_subtype
    {V : Type*} [Fintype V] [DecidableEq V]
    (U P : Finset V) (μ : V → ℝ)
    (e : Sym2 (↑U : Set V)) :
    symCost_u314 (fun x : (↑U : Set V) => μ x.1) (liftSet U P) e =
      symCost_u314 μ P (Sym2.map Subtype.val e) := by
  induction e using Sym2.ind with
  | _ a z =>
    simp only [symCost_u314, Sym2.lift_mk, Sym2.map_mk, pairCost_u314,
      mem_liftSet]

private theorem quotient_support_subset
    {n : ℕ} {G : SimpleGraph (Fin n)}
    (S : State G) (U : Finset (Fin n)) :
    (quotient S.H U S.bag).support ⊆ (↑U : Set (Fin n)) := by
  intro x hx
  obtain ⟨z, hxz⟩ := (quotient S.H U S.bag).mem_support.mp hx
  exact hxz.2.1

theorem edgeBoundary_induce_of_support_subset
    {V : Type*} [Fintype V] [DecidableEq V]
    (J : SimpleGraph V) (U P : Finset V) (μ : V → ℝ)
    (hsupp : J.support ⊆ (↑U : Set V)) :
    edgeBoundary (J.induce (↑U : Set V))
      (fun x : (↑U : Set V) => μ x.1) (liftSet U P) =
    edgeBoundary J μ P := by
  classical
  let emb := (Function.Embedding.subtype (· ∈ (↑U : Set V))).sym2Map
  have hmap : (J.induce (↑U : Set V)).edgeFinset.map emb =
      J.edgeFinset := by
    ext e
    induction e using Sym2.ind with
    | _ a z =>
      constructor
      · intro he
        obtain ⟨e', he', heq⟩ := Finset.mem_map.mp he
        have hadj' := (J.induce (↑U : Set V)).mem_edgeFinset.mp he'
        rw [← heq]
        apply J.mem_edgeFinset.mpr
        change Sym2.map Subtype.val e' ∈ J.edgeSet
        induction e' using Sym2.ind with
        | _ x y =>
          change J.Adj x.1 y.1
          exact (J.induce (↑U : Set V)).mem_edgeSet.mp hadj'
      · intro he
        have hadj : J.Adj a z := J.mem_edgeFinset.mp he
        have ha : a ∈ (↑U : Set V) := hsupp hadj.mem_support_left
        have hz : z ∈ (↑U : Set V) := hsupp hadj.mem_support_right
        apply Finset.mem_map.mpr
        refine ⟨s(⟨a, ha⟩, ⟨z, hz⟩), ?_, ?_⟩
        · exact (J.induce (↑U : Set V)).mem_edgeFinset.mpr hadj
        · rfl
  let e : (J.induce (↑U : Set V)).edgeFinset ≃ J.edgeFinset :=
    (Finset.equivMap emb _).trans
      (Equiv.subtypeEquivRight (fun x => by rw [hmap]))
  unfold edgeBoundary
  change (∑ a : (J.induce (↑U : Set V)).edgeFinset,
      pairCost_u314 (fun x : (↑U : Set V) => μ x.1)
        (liftSet U P) a.1.out.1 a.1.out.2) =
    ∑ a : J.edgeFinset, pairCost_u314 μ P a.1.out.1 a.1.out.2
  simp_rw [← symCost_out_u314]
  apply Fintype.sum_equiv e
  intro a
  have hval : (e a).1 = Sym2.map Subtype.val a.1 := by
    change emb a.1 = _
    rfl
  rw [hval]
  exact symCost_subtype U P μ a.1

theorem edgeBoundary_subtype_restricted
    {n : ℕ} {G : SimpleGraph (Fin n)}
    (S : State G) (U P : Finset (Fin n)) :
    edgeBoundary ((quotient S.H U S.bag).induce (↑U : Set (Fin n)))
      (fun x : (↑U : Set (Fin n)) => (S.mass x.1 : ℝ))
      (liftSet U P) =
    edgeBoundary (quotient S.H U S.bag) (restrictedMass S U) P := by
  have h := edgeBoundary_induce_of_support_subset
    (quotient S.H U S.bag) U P (restrictedMass S U)
    (quotient_support_subset S U)
  simpa [restrictedMass] using h

theorem eligible_subtype_restricted
    {n : ℕ} {G : SimpleGraph (Fin n)}
    (S : State G) (U P : Finset (Fin n)) (hU : U ⊆ S.active)
    (hP : P ⊆ U) (b : ℝ) (k : ℕ) :
    P ∈ eligibleSets (quotient S.H U S.bag)
        (edgeBoundary (quotient S.H U S.bag) (restrictedMass S U))
        (vertexMass (restrictedMass S U)) b k ↔
      liftSet U P ∈ eligibleSets
        ((quotient S.H S.active S.bag).induce (↑U : Set (Fin n)))
        (edgeBoundary ((quotient S.H S.active S.bag).induce
          (↑U : Set (Fin n)))
          (fun x : (↑U : Set (Fin n)) => (S.mass x.1 : ℝ)))
        (vertexMass (fun x : (↑U : Set (Fin n)) =>
          (S.mass x.1 : ℝ))) b k := by
  let J := quotient S.H U S.bag
  have hJ := restricted_quotient_induce_eq S U hU
  have hne : (liftSet U P).Nonempty ↔ P.Nonempty := by
    constructor
    · rintro ⟨x, hx⟩
      exact ⟨x.1, (mem_liftSet U P x).mp hx⟩
    · rintro ⟨x, hx⟩
      exact ⟨⟨x, hP hx⟩, (mem_liftSet U P _).mpr hx⟩
  have hmass : vertexMass (restrictedMass S U) P =
      vertexMass (fun x => (S.mass x : ℝ)) P := by
    unfold vertexMass
    apply Finset.sum_congr rfl
    intro x hx
    simp [restrictedMass, hP hx]
  rw [← hJ]
  simp only [eligibleSets, Finset.mem_filter, Finset.mem_univ, true_and]
  rw [← hne, liftSet_card U P hP]
  rw [← (nestedCandidate_connected_iff J U P hP)]
  rw [edgeBoundary_subtype_restricted S U P]
  rw [hmass]
  rw [← liftSet_vertexMass U P hP (fun x => (S.mass x : ℝ))]

theorem markedCandidateValid_subtype
    {V : Type*} [Fintype V] [DecidableEq V] {q p : ℕ}
    (U P : Finset V) (hP : P ⊆ U)
    (label : V → Fin q × (Finset (Fin q) → Fin p)) :
    markedCandidateValid (fun x : (↑U : Set V) => label x.1)
      (liftSet U P) ↔ markedCandidateValid label P := by
  constructor
  · intro h a ha z hz heq
    have ha' : (⟨a, hP (Finset.mem_coe.mp ha)⟩ : (↑U : Set V)) ∈
        (↑(liftSet U P) : Set (↑U : Set V)) :=
      Finset.mem_coe.mpr ((mem_liftSet U P _).mpr (Finset.mem_coe.mp ha))
    have hz' : (⟨z, hP (Finset.mem_coe.mp hz)⟩ : (↑U : Set V)) ∈
        (↑(liftSet U P) : Set (↑U : Set V)) :=
      Finset.mem_coe.mpr ((mem_liftSet U P _).mpr (Finset.mem_coe.mp hz))
    exact congrArg Subtype.val (h ha' hz' heq)
  · intro h a ha z hz heq
    apply Subtype.ext
    exact h (Finset.mem_coe.mpr ((mem_liftSet U P a).mp
      (Finset.mem_coe.mp ha)))
      (Finset.mem_coe.mpr ((mem_liftSet U P z).mp
        (Finset.mem_coe.mp hz))) heq

theorem candidatePriority_subtype
    {V : Type*} [Fintype V] [DecidableEq V] {q p : ℕ}
    (U P : Finset V) (hP : P ⊆ U)
    (label : V → Fin q × (Finset (Fin q) → Fin p))
    (hPne : P.Nonempty) (hSub : (liftSet U P).Nonempty)
    (hvalid : markedCandidateValid label P) :
    candidatePriority (fun x : (↑U : Set V) => label x.1)
      (liftSet U P) hSub =
      candidatePriority label P hPne := by
  let mark : V → Fin q := fun x => (label x).1
  let markSub : (↑U : Set V) → Fin q := fun x => mark x.1
  have himage : (liftSet U P).image markSub = P.image mark := by
    change (liftSet U P).image (mark ∘ Subtype.val) = P.image mark
    rw [← Finset.image_image]
    exact congrArg (Finset.image mark) (image_liftSet U P hP)
  have hmin : minMark markSub (liftSet U P) hSub =
      minMark mark P hPne := by
    unfold minMark
    simpa only [himage]
  have haSub : (anchor markSub (liftSet U P) hSub).1 ∈ P :=
    (mem_liftSet U P _).mp (anchor_mem markSub _ _)
  have hmark : mark (anchor markSub (liftSet U P) hSub).1 =
      mark (anchor mark P hPne) := by
    calc
      _ = minMark markSub (liftSet U P) hSub :=
        anchor_mark markSub _ _
      _ = minMark mark P hPne := hmin
      _ = mark (anchor mark P hPne) := (anchor_mark mark P hPne).symm
  have ha : (anchor markSub (liftSet U P) hSub).1 =
      anchor mark P hPne :=
    hvalid (Finset.mem_coe.mpr haSub)
      (Finset.mem_coe.mpr (anchor_mem mark P hPne)) hmark
  unfold candidatePriority
  change (label (anchor markSub (liftSet U P) hSub).1).2
      ((liftSet U P).image markSub) =
    (label (anchor mark P hPne)).2 (P.image mark)
  rw [ha, himage]

theorem eligible_subtype_image_iff
    {n : ℕ} {G : SimpleGraph (Fin n)}
    (S : State G) (U : Finset (Fin n)) (hU : U ⊆ S.active)
    (Q : Finset (↑U : Set (Fin n))) (b : ℝ) (k : ℕ) :
    Q ∈ eligibleSets
        ((quotient S.H S.active S.bag).induce (↑U : Set (Fin n)))
        (edgeBoundary ((quotient S.H S.active S.bag).induce
          (↑U : Set (Fin n)))
          (fun x : (↑U : Set (Fin n)) => (S.mass x.1 : ℝ)))
        (vertexMass (fun x : (↑U : Set (Fin n)) =>
          (S.mass x.1 : ℝ))) b k ↔
      Q.image Subtype.val ∈ eligibleSets (quotient S.H U S.bag)
        (edgeBoundary (quotient S.H U S.bag) (restrictedMass S U))
        (vertexMass (restrictedMass S U)) b k := by
  have hsub : Q.image Subtype.val ⊆ U := by
    intro x hx
    obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hx
    exact y.2
  simpa only [liftSet_image U Q] using
    (eligible_subtype_restricted S U (Q.image Subtype.val)
      hU hsub b k).symm

theorem liftSet_inter_nonempty_iff
    {V : Type*} [Fintype V] [DecidableEq V]
    (U P Q : Finset V) (hP : P ⊆ U) (hQ : Q ⊆ U) :
    ((liftSet U P) ∩ (liftSet U Q)).Nonempty ↔
      (P ∩ Q).Nonempty := by
  constructor
  · rintro ⟨x, hx⟩
    have hxP := (mem_liftSet U P x).mp (Finset.mem_inter.mp hx).1
    have hxQ := (mem_liftSet U Q x).mp (Finset.mem_inter.mp hx).2
    exact ⟨x.1, Finset.mem_inter.mpr ⟨hxP, hxQ⟩⟩
  · rintro ⟨x, hx⟩
    have hxP := (Finset.mem_inter.mp hx).1
    have hxQ := (Finset.mem_inter.mp hx).2
    exact ⟨⟨x, hP hxP⟩, Finset.mem_inter.mpr
      ⟨(mem_liftSet U P _).mpr hxP,
        (mem_liftSet U Q _).mpr hxQ⟩⟩

theorem strictSelected_subtype_iff
    {V : Type*} [Fintype V] [DecidableEq V] {q p : ℕ}
    (U : Finset V)
    (E : Finset (Finset V))
    (Esub : Finset (Finset (↑U : Set V)))
    (label : V → Fin q × (Finset (Fin q) → Fin p))
    (P : Finset V) (hPsub : P ⊆ U) (hPne : P.Nonempty)
    (hP : P ∈ E)
    (hE : ∀ Q : Finset (↑U : Set V),
      Q ∈ Esub ↔ Q.image Subtype.val ∈ E)
    (hmeetSub : ∀ Q : Finset V, (P ∩ Q).Nonempty → Q ∈ E → Q ⊆ U) :
    strictSelected label E P hPne ↔
      strictSelected (fun x : (↑U : Set V) => label x.1)
        Esub (liftSet U P)
        (by obtain ⟨x,hx⟩ := hPne
            exact ⟨⟨x,hPsub hx⟩,(mem_liftSet U P _).mpr hx⟩) := by
  classical
  let Pl := liftSet U P
  have hPlne : Pl.Nonempty := by
    obtain ⟨x,hx⟩ := hPne
    exact ⟨⟨x,hPsub hx⟩,(mem_liftSet U P _).mpr hx⟩
  have hPl : Pl ∈ Esub := (hE Pl).mpr (by
    change (liftSet U P).image Subtype.val ∈ E
    rw [image_liftSet U P hPsub]
    exact hP)
  constructor
  · intro hsel
    refine ⟨hPl, (markedCandidateValid_subtype U P hPsub label).mpr hsel.2.1, ?_⟩
    intro Ql hQl hQlne hQlvalid hneq hmeet
    let Q := Ql.image Subtype.val
    have hQsub : Q ⊆ U := by
      intro x hx
      obtain ⟨y,_,rfl⟩ := Finset.mem_image.mp hx
      exact y.2
    have hQlEq : liftSet U Q = Ql := by
      simpa only [Q] using liftSet_image U Ql
    have hQE : Q ∈ E := (hE Ql).mp hQl
    have hQne : Q.Nonempty := hQlne.image Subtype.val
    have hQvalid : markedCandidateValid label Q := by
      apply (markedCandidateValid_subtype U Q hQsub label).mp
      rw [hQlEq]
      exact hQlvalid
    have hQneq : Q ≠ P := by
      intro h
      apply hneq
      calc
        Ql = liftSet U Q := (liftSet_image U Ql).symm
        _ = Pl := by simpa [Pl, h]
    have hmeetFull : (P ∩ Q).Nonempty := by
      obtain ⟨x,hx⟩ := hmeet
      have hxP : x.1 ∈ P :=
        (mem_liftSet U P x).mp (Finset.mem_inter.mp hx).1
      have hxQ : x.1 ∈ Q := Finset.mem_image.mpr
        ⟨x,(Finset.mem_inter.mp hx).2,rfl⟩
      exact ⟨x.1,Finset.mem_inter.mpr ⟨hxP,hxQ⟩⟩
    have hlt := hsel.2.2 Q hQE hQne hQvalid hQneq hmeetFull
    have hp := candidatePriority_subtype U P hPsub label hPne hPlne hsel.2.1
    have hq := candidatePriority_subtype U Q hQsub label hQne
      (by rw [hQlEq]; exact hQlne) hQvalid
    have hq' : candidatePriority
        (fun x : (↑U : Set V) => label x.1) Ql hQlne =
        candidatePriority label Q hQne := by
      simpa only [hQlEq] using hq
    simpa only [Pl] using hp.symm ▸ (hq'.symm ▸ hlt)
  · intro hsel
    have hvalid : markedCandidateValid label P :=
      (markedCandidateValid_subtype U P hPsub label).mp hsel.2.1
    refine ⟨hP, hvalid, ?_⟩
    intro Q hQE hQne hQvalid hneq hmeet
    have hQsub : Q ⊆ U := hmeetSub Q hmeet hQE
    let Ql := liftSet U Q
    have hQl : Ql ∈ Esub := (hE Ql).mpr (by
      change (liftSet U Q).image Subtype.val ∈ E
      rw [image_liftSet U Q hQsub]
      exact hQE)
    have hQlne : Ql.Nonempty := by
      obtain ⟨x,hx⟩ := hQne
      exact ⟨⟨x,hQsub hx⟩,(mem_liftSet U Q _).mpr hx⟩
    have hQlvalid : markedCandidateValid
        (fun x : (↑U : Set V) => label x.1) Ql :=
      (markedCandidateValid_subtype U Q hQsub label).mpr hQvalid
    have hQlneq : Ql ≠ Pl := by
      intro h
      apply hneq
      have := congrArg (Finset.image Subtype.val) h
      simpa only [Ql, Pl, image_liftSet U Q hQsub,
        image_liftSet U P hPsub] using this
    have hmeetl : (Pl ∩ Ql).Nonempty :=
      (liftSet_inter_nonempty_iff U P Q hPsub hQsub).mpr hmeet
    have hlt := hsel.2.2 Ql hQl hQlne hQlvalid hQlneq hmeetl
    have hp := candidatePriority_subtype U P hPsub label hPne hPlne hvalid
    have hq := candidatePriority_subtype U Q hQsub label hQne hQlne hQvalid
    simpa only [Pl, Ql] using hp ▸ (hq ▸ hlt)

theorem strictSelected_restricted_iff
    {n p₀ p₁ : ℕ} {G : SimpleGraph (Fin n)}
    (S : State G) (U P : Finset (Fin n)) (hU : U ⊆ S.active)
    (hPsub : P ⊆ U) (b : ℝ) (k : ℕ)
    (label : Fin n → Fin p₀ × (Finset (Fin p₀) → Fin p₁))
    (hPne : P.Nonempty)
    (hP : P ∈ eligibleSets (quotient S.H U S.bag)
      (edgeBoundary (quotient S.H U S.bag) (restrictedMass S U))
      (vertexMass (restrictedMass S U)) b k) :
    strictSelected label
      (eligibleSets (quotient S.H U S.bag)
        (edgeBoundary (quotient S.H U S.bag) (restrictedMass S U))
        (vertexMass (restrictedMass S U)) b k)
      P hPne ↔
    strictSelected (fun x : (↑U : Set (Fin n)) => label x.1)
      (eligibleSets
        ((quotient S.H S.active S.bag).induce (↑U : Set (Fin n)))
        (edgeBoundary ((quotient S.H S.active S.bag).induce
          (↑U : Set (Fin n)))
          (fun x : (↑U : Set (Fin n)) => (S.mass x.1 : ℝ)))
        (vertexMass (fun x : (↑U : Set (Fin n)) =>
          (S.mass x.1 : ℝ))) b k)
      (liftSet U P) (by
        obtain ⟨x,hx⟩ := hPne
        exact ⟨⟨x,hPsub hx⟩,(mem_liftSet U P _).mpr hx⟩) := by
  let E := eligibleSets (quotient S.H U S.bag)
    (edgeBoundary (quotient S.H U S.bag) (restrictedMass S U))
    (vertexMass (restrictedMass S U)) b k
  let Esub := eligibleSets
    ((quotient S.H S.active S.bag).induce (↑U : Set (Fin n)))
    (edgeBoundary ((quotient S.H S.active S.bag).induce
      (↑U : Set (Fin n)))
      (fun x : (↑U : Set (Fin n)) => (S.mass x.1 : ℝ)))
    (vertexMass (fun x : (↑U : Set (Fin n)) =>
      (S.mass x.1 : ℝ))) b k
  apply strictSelected_subtype_iff U E Esub label P hPsub
    hPne hP
  · intro Q
    exact eligible_subtype_image_iff S U hU Q b k
  · intro Q hmeet hQ
    obtain ⟨w,hw⟩ := hmeet
    have hwP : w ∈ P := (Finset.mem_inter.mp hw).1
    have hwQ : w ∈ Q := (Finset.mem_inter.mp hw).2
    have hQdata : Q.Nonempty ∧ Q.card ≤ k ∧
        ((quotient S.H U S.bag).induce (Q : Set (Fin n))).Connected ∧
        edgeBoundary (quotient S.H U S.bag) (restrictedMass S U) Q ≤
          (b / 2) * vertexMass (restrictedMass S U) Q := by
      simpa only [E, eligibleSets, Finset.mem_filter,
        Finset.mem_univ, true_and] using hQ
    exact connected_restricted_candidate_subset S U Q
      hQdata.2.2.1
      w hwQ (hPsub hwP)

theorem selectedCarrier_subtype_iff
    {n p₀ p₁ : ℕ} {G : SimpleGraph (Fin n)}
    (S : State G) (U : Finset (Fin n)) (hU : U ⊆ S.active)
    (b : ℝ) (k : ℕ)
    (label : Fin n → Fin p₀ × (Finset (Fin p₀) → Fin p₁))
    (v : (↑U : Set (Fin n))) :
    selectedCarrier (quotient S.H U S.bag) (restrictedMass S U)
      b k label v.1 ↔
    selectedCarrier
      ((quotient S.H S.active S.bag).induce (↑U : Set (Fin n)))
      (fun x : (↑U : Set (Fin n)) => (S.mass x.1 : ℝ))
      b k (fun x => label x.1) v := by
  constructor
  · rintro ⟨P,hP,hvP,hsel⟩
    have hPdata : P.Nonempty ∧ P.card ≤ k ∧
        ((quotient S.H U S.bag).induce (P : Set (Fin n))).Connected ∧
        edgeBoundary (quotient S.H U S.bag) (restrictedMass S U) P ≤
          (b / 2) * vertexMass (restrictedMass S U) P := by
      simpa only [eligibleSets, Finset.mem_filter,
        Finset.mem_univ, true_and] using hP
    have hPsub : P ⊆ U :=
      connected_restricted_candidate_subset S U P
        hPdata.2.2.1 v.1 hvP v.2
    have hP' := (eligible_subtype_restricted S U P hU hPsub b k).mp hP
    refine ⟨liftSet U P,hP', (mem_liftSet U P v).mpr hvP, ?_⟩
    exact (strictSelected_restricted_iff S U P hU hPsub b k label
      hPdata.1 hP).mp hsel
  · rintro ⟨Q,hQ,hvQ,hsel⟩
    let P := Q.image Subtype.val
    have hPsub : P ⊆ U := by
      intro x hx
      obtain ⟨y,_,rfl⟩ := Finset.mem_image.mp hx
      exact y.2
    have hP := (eligible_subtype_image_iff S U hU Q b k).mp hQ
    have hvP : v.1 ∈ P := Finset.mem_image.mpr ⟨v,hvQ,rfl⟩
    have hPne : P.Nonempty := by
      exact ⟨v.1,hvP⟩
    refine ⟨P,hP,hvP,?_⟩
    have hiff := strictSelected_restricted_iff S U P hU hPsub b k
      label hPne hP
    apply hiff.mpr
    simpa only [P, liftSet_image U Q] using hsel

theorem selectedCarrier_iff_round_selected
    {V : Type*} [Fintype V] [DecidableEq V]
    (J : SimpleGraph V) (μ : V → ℝ)
    (b : ℝ) (d k : ℕ) (label : V → VertexLabel d k)
    (v : V) :
    selectedCarrier J μ b k label v ↔
      ∃ P ∈ eligibleSets J (edgeBoundary J μ) (vertexMass μ) b k,
        selected J (edgeBoundary J μ) (vertexMass μ) b d k
          (sampleEquiv.symm label) P ∧ v ∈ P := by
  constructor
  · rintro ⟨P,hP,hvP,hsel⟩
    refine ⟨P,hP,?_,hvP⟩
    have hPdata : P.Nonempty ∧ P.card ≤ k ∧
        (J.induce (P : Set V)).Connected ∧
        edgeBoundary J μ P ≤ (b / 2) * vertexMass μ P := by
      simpa only [eligibleSets, Finset.mem_filter,
        Finset.mem_univ, true_and] using hP
    refine ⟨hPdata.1,?_⟩
    change strictSelected label
      (eligibleSets J (edgeBoundary J μ) (vertexMass μ) b k)
      P hPdata.1
    exact hsel
  · rintro ⟨P,hP,⟨hPne,hsel⟩,hvP⟩
    refine ⟨P,hP,hvP,?_⟩
    have hPdata : P.Nonempty ∧ P.card ≤ k ∧
        (J.induce (P : Set V)).Connected ∧
        edgeBoundary J μ P ≤ (b / 2) * vertexMass μ P := by
      simpa only [eligibleSets, Finset.mem_filter,
        Finset.mem_univ, true_and] using hP
    change strictSelected label
      (eligibleSets J (edgeBoundary J μ) (vertexMass μ) b k)
      P hPdata.1
    exact hsel

/-- The private residual process in the probabilistic argument is exactly the
restricted quotient process used by the rooted transport argument. -/
theorem nextResidual_eq_restrictedNextActive
    {n : ℕ} {G : SimpleGraph (Fin n)}
    (S : State G) (U : Finset (Fin n)) (hU : U ⊆ S.active)
    (b : ℝ) (d k : ℕ) (label : Fin n → VertexLabel d k) :
    nextResidual (quotient S.H S.active S.bag)
      (fun x => (S.mass x : ℝ)) b d k U label =
    restrictedNextActive S U b k label := by
  classical
  ext v
  by_cases hv : v ∈ U
  · let J := ((quotient S.H S.active S.bag).induce
        (↑U : Set (Fin n)))
    let μ : (↑U : Set (Fin n)) → ℝ :=
      fun x => (S.mass x.1 : ℝ)
    have hnext :
        v ∈ nextResidual (quotient S.H S.active S.bag)
          (fun x => (S.mass x : ℝ)) b d k U label ↔
        ¬selectedCarrier J μ b k (fun x => label x.1) ⟨v,hv⟩ := by
      change v ∈ (Finset.univ.filter fun x : (↑U : Set (Fin n)) =>
        ¬∃ P ∈ eligibleSets J (edgeBoundary J μ) (vertexMass μ) b k,
          selected J (edgeBoundary J μ) (vertexMass μ) b d k
            (sampleEquiv.symm (fun s => label s.1)) P ∧ x ∈ P).image
          Subtype.val ↔ _
      constructor
      · intro h
        obtain ⟨x,hx,heq⟩ := Finset.mem_image.mp h
        have hxv : x = ⟨v,hv⟩ := Subtype.ext heq
        subst x
        have hneg := (Finset.mem_filter.mp hx).2
        exact (not_congr (selectedCarrier_iff_round_selected J μ b d k
          (fun x => label x.1) ⟨v,hv⟩)).symm.mp hneg
      · intro h
        have hneg := (not_congr (selectedCarrier_iff_round_selected J μ
          b d k (fun x => label x.1) ⟨v,hv⟩)).mp h
        exact Finset.mem_image.mpr
          ⟨⟨v,hv⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hneg⟩,rfl⟩
    have hrestrict : v ∈ restrictedNextActive S U b k label ↔
        ¬selectedCarrier (quotient S.H U S.bag)
          (restrictedMass S U) b k label v := by
      simp only [restrictedNextActive, Finset.mem_filter, hv, true_and]
    rw [hnext, hrestrict]
    exact (not_congr (selectedCarrier_subtype_iff S U hU b k
      label ⟨v,hv⟩)).symm
  · constructor
    · intro h
      exact False.elim (hv
        (nextResidual_subset _ _ b d k U label h))
    · intro h
      exact False.elim (hv
        (restrictedNextActive_subset S U b k label h))

end ryo.Planar.TargetPrivateSubtypeBridge
end Unit314
section Unit320
-- ryo.TargetFinalMarkedCut
/-! Delete the final unmarked quotient links before applying the weighted
hereditary small-cut argument. -/
namespace ryo.Planar.TargetFinalMarkedCut

open scoped Classical BigOperators
open SimpleGraph
open ryo.Planar.BagState
open ryo.Planar.TargetChoice

theorem finalMarkedCut_quotient
    {n : ℕ} {G : SimpleGraph (Fin n)}
    (S : State G) :
    quotient (finalMarkedCut S).H
      (finalMarkedCut S).active (finalMarkedCut S).bag =
      S.marked := by
  rw [finalMarkedCut, S.cutLinks_quotient]
  ext x y
  simp only [SimpleGraph.deleteEdges_adj, Set.mem_ofPred_eq,
    SimpleGraph.mem_edgeSet]
  constructor
  · intro h
    exact Classical.not_not.mp (fun hn => h.2 ⟨h.1, hn⟩)
  · intro h
    exact ⟨S.marks h, fun hK => hK.2 h⟩

theorem finalMarkedCut_marked
    {n : ℕ} {G : SimpleGraph (Fin n)}
    (S : State G) : (finalMarkedCut S).marked = S.marked := by
  change S.marked.deleteEdges
    {e | e ∈ (quotient S.H S.active S.bag).edgeSet ∧
      e ∉ S.marked.edgeSet} = S.marked
  ext x y
  simp only [SimpleGraph.deleteEdges_adj, Set.mem_ofPred_eq,
    SimpleGraph.mem_edgeSet]
  tauto

theorem finalMarkedCut_mass
    {n : ℕ} {G : SimpleGraph (Fin n)}
    (S : State G) (x : Fin n) :
    (finalMarkedCut S).mass x = S.mass x := by
  exact S.cutLinks_mass
    {e | e ∈ (quotient S.H S.active S.bag).edgeSet ∧
      e ∉ S.marked.edgeSet} x

theorem finalHeavyCut_quotient
    {n : ℕ} {G : SimpleGraph (Fin n)}
    (S : State G) (τ : ℝ) :
    quotient (finalHeavyCut S τ).H
      (finalHeavyCut S τ).active (finalHeavyCut S τ).bag =
      (finalHeavyCut S τ).marked := by
  rw [finalHeavyCut, State.cutLinks_quotient, finalMarkedCut_quotient]
  change S.marked.deleteEdges ((finalMarkedCut S).lightPairs τ) =
    (finalMarkedCut S).marked.deleteEdges ((finalMarkedCut S).lightPairs τ)
  rw [finalMarkedCut_marked]

/-- Once light links are removed, all remaining marked links are heavy.
The older marked-degree theorem then gives a uniform degree bound from
the existing mass-comparison exponent. -/
theorem finalHeavyCut_marked_degree_le
    {n : ℕ} {g : AtlasA.Graph n}
    (R : RoundData g) (τ : ℝ) (hτ : 0 < τ) (K : ℕ)
    (hcover : ((2 ^ R.massExponent : ℕ) : ℝ) ≤ (K : ℝ) * τ)
    (x : Fin n) :
    (finalHeavyCut R.state τ).marked.degree x ≤ K := by
  classical
  letI : DecidableRel (⊥ : SimpleGraph (Fin n)).Adj :=
    fun _ _ => Classical.propDecidable _
  let X := finalHeavyCut R.state τ
  let A : ℝ := (2 ^ R.massExponent : ℕ)
  have hA : 1 ≤ A := by
    dsimp [A]
    norm_cast
    have hp : 0 < (2 ^ R.massExponent : ℕ) := pow_pos (by decide) _
    omega
  have hmass (z : Fin n) : X.mass z = R.state.mass z := by
    dsimp [X, finalHeavyCut]
    rw [State.cutLinks_mass, finalMarkedCut_mass]
  have hmark : ∀ z y, X.marked.Adj z y → R.state.marked.Adj z y := by
    intro z y h
    have h' : (finalMarkedCut R.state).marked.Adj z y := by
      exact (SimpleGraph.deleteEdges_adj.mp h).1
    rw [finalMarkedCut_marked] at h'
    exact h'
  have hcomparison : ∀ z y, X.marked.Adj z y →
      (X.mass z : ℝ) ≤ A * (X.mass y : ℝ) := by
    intro z y h
    have h' := R.mark_mass_le z y (hmark z y h)
    rw [hmass, hmass]
    simpa only [A, Nat.cast_pow, Nat.cast_ofNat, mul_comm] using
      (show (R.state.mass z : ℝ) ≤
        (R.state.mass y : ℝ) * ((2 ^ R.massExponent : ℕ) : ℝ) from
        by exact_mod_cast h')
  have hheavy : ∀ z y, X.marked.Adj z y →
      τ * min (X.mass z : ℝ) (X.mass y : ℝ) ≤
        (ryo.BagMass.linkWeight X.H X.activeBag z y : ℝ) := by
    intro z y h
    have hq : (quotient X.H X.active X.bag).Adj z y := by
      rw [finalHeavyCut_quotient]
      exact h
    exact (finalMarkedCut R.state).light_cut_survivor_heavy τ hq
  have hdeg := X.auxiliary_degree_le_of_marked_links
    (⊥ : SimpleGraph (Fin n)) 0 K A τ hA hτ hcover
    (by intro z; simp) hcomparison hheavy x
  have hle : X.marked.degree x ≤
      ((⊥ : SimpleGraph (Fin n)) ⊔ X.marked).degree x :=
    X.marked.degree_le_of_le le_sup_right
  have hmain := hle.trans hdeg
  simpa only [zero_add, X] using hmain

/-- The numerical bound depends on the round's public comparison exponent
and the chosen light-link threshold, not on the graph order. -/
theorem finalHeavyCut_marked_degree_uniform
    {n : ℕ} {g : AtlasA.Graph n}
    (R : RoundData g) (τ : ℝ) (hτ : 0 < τ) :
    ∀ x : Fin n,
      (finalHeavyCut R.state τ).marked.degree x ≤
        ⌈((2 ^ R.massExponent : ℕ) : ℝ) / τ⌉₊ := by
  intro x
  apply finalHeavyCut_marked_degree_le R τ hτ _
  exact (div_le_iff₀ hτ).mp (Nat.le_ceil _)

end ryo.Planar.TargetFinalMarkedCut
end Unit320
section Unit322
-- ryo.SelectedPieces
open SimpleGraph
open scoped Classical

namespace ryo.SelectedPieces

variable {W V : Type*} [Fintype W] [DecidableEq W] [DecidableEq V]
    (H : SimpleGraph W) (G : SimpleGraph V)
    (r : W → V) (support : W → Finset V) (L : ℕ)
    (endpoint : ∀ x y, H.Adj x y → V)
    (hend : ∀ x y (h : H.Adj x y), endpoint x y h ∈ support x)
    (hrep : ∀ x, r x ∈ support x)
    (hpath : ∀ x y (h : H.Adj x y),
      ∃ p : G.Walk (r x) (endpoint x y h),
        p.length ≤ L ∧ ∀ v ∈ p.support, v ∈ support x)

/-- Intrinsic diameter, not ambient distance, supplies the support-internal
short paths used by the selected-piece construction. -/
theorem path_of_intrinsic_diameter
    (hend : ∀ x y (h : H.Adj x y), endpoint x y h ∈ support x)
    (hrep : ∀ x, r x ∈ support x)
    (hconn : ∀ x, (G.induce (↑(support x) : Set V)).Connected)
    (hdiam : ∀ x (a b : (↑(support x) : Set V)),
      (G.induce (↑(support x) : Set V)).dist a b ≤ L)
    (x y : W) (h : H.Adj x y) :
    ∃ p : G.Walk (r x) (endpoint x y h),
      p.length ≤ L ∧ ∀ v ∈ p.support, v ∈ support x := by
  let a : (↑(support x) : Set V) := ⟨r x, hrep x⟩
  let b : (↑(support x) : Set V) := ⟨endpoint x y h, hend x y h⟩
  obtain ⟨p, hp⟩ := (hconn x).exists_walk_length_eq_dist a b
  let q : G.Walk (r x) (endpoint x y h) :=
    p.map (SimpleGraph.Embedding.induce (↑(support x) : Set V)).toHom
  refine ⟨q, ?_, ?_⟩
  · change (p.map (SimpleGraph.Embedding.induce
      (↑(support x) : Set V)).toHom).length ≤ L
    rw [Walk.length_map, hp]
    exact hdiam x a b
  · intro v hv
    change v ∈ (p.map (SimpleGraph.Embedding.induce
      (↑(support x) : Set V)).toHom).support at hv
    rw [Walk.support_map] at hv
    obtain ⟨z, hz, hzeq⟩ := List.mem_map.mp hv
    exact hzeq ▸ z.2

noncomputable def chosenWalk (x y : W) (h : H.Adj x y) :
    G.Walk (r x) (endpoint x y h) :=
  Classical.choose (hpath x y h)

theorem chosenWalk_length (x y : W) (h : H.Adj x y) :
    (chosenWalk H G r support L endpoint hpath x y h).length ≤ L :=
  (Classical.choose_spec (hpath x y h)).1

theorem chosenWalk_support (x y : W) (h : H.Adj x y) :
    ∀ v ∈ (chosenWalk H G r support L endpoint hpath x y h).support,
      v ∈ support x :=
  (Classical.choose_spec (hpath x y h)).2

noncomputable def pathSet (x y : W) : Finset V :=
  if h : H.Adj x y then
    (chosenWalk H G r support L endpoint hpath x y h).support.toFinset
  else ∅

noncomputable def piece (U : Finset W) (x : W) : Finset V :=
  insert (r x) ((U.filter (H.Adj x)).biUnion
    (pathSet H G r support L endpoint hpath x))

theorem pathSet_subset_support (x y : W) :
    pathSet H G r support L endpoint hpath x y ⊆ support x := by
  unfold pathSet
  split
  · rename_i h
    intro v hv
    exact chosenWalk_support H G r support L endpoint hpath x y h v
      (List.mem_toFinset.mp hv)
  · simp

theorem pathSet_card_le (x y : W) :
    (pathSet H G r support L endpoint hpath x y).card ≤ L + 1 := by
  unfold pathSet
  split
  · rename_i h
    have h1 := List.toFinset_card_le
      (chosenWalk H G r support L endpoint hpath x y h).support
    have h2 := chosenWalk_length H G r support L endpoint hpath x y h
    rw [Walk.length_support] at h1
    exact h1.trans (Nat.add_le_add_right h2 1)
  · simp

theorem piece_subset_support (hrep : ∀ x, r x ∈ support x)
    (U : Finset W) (x : W) :
    piece H G r support L endpoint hpath U x ⊆ support x := by
  intro v hv
  rcases Finset.mem_insert.mp hv with rfl | hv
  · exact hrep x
  · obtain ⟨y, hy, hvy⟩ := Finset.mem_biUnion.mp hv
    exact pathSet_subset_support H G r support L endpoint hpath x y hvy

theorem piece_card_le (U : Finset W) (x : W)
    (d : ℕ) (hdeg : H.degree x ≤ d) :
    (piece H G r support L endpoint hpath U x).card ≤ 1 + d * (L + 1) := by
  unfold piece
  have hcard : ((U.filter (H.Adj x)).biUnion
      (pathSet H G r support L endpoint hpath x)).card ≤
      (U.filter (H.Adj x)).card * (L + 1) := by
    apply Finset.card_biUnion_le_card_mul
    intro y hy
    exact pathSet_card_le H G r support L endpoint hpath x y
  have hneighbors : (U.filter (H.Adj x)).card ≤ d := by
    have hs : U.filter (H.Adj x) ⊆ H.neighborFinset x := by
      intro y hy
      exact (H.mem_neighborFinset x y).mpr (Finset.mem_filter.mp hy).2
    exact (Finset.card_le_card hs).trans (by simpa using hdeg)
  calc
    (insert (r x) ((U.filter (H.Adj x)).biUnion
      (pathSet H G r support L endpoint hpath x))).card ≤
        1 + ((U.filter (H.Adj x)).biUnion
          (pathSet H G r support L endpoint hpath x)).card := by
          simpa only [Nat.add_comm] using Finset.card_insert_le (r x)
            ((U.filter (H.Adj x)).biUnion
              (pathSet H G r support L endpoint hpath x))
    _ ≤ 1 + (U.filter (H.Adj x)).card * (L + 1) :=
      Nat.add_le_add_left hcard 1
    _ ≤ 1 + d * (L + 1) :=
      Nat.add_le_add_left (Nat.mul_le_mul_right _ hneighbors) 1

theorem rep_mem_piece (U : Finset W) (x : W) :
    r x ∈ piece H G r support L endpoint hpath U x := by
  simp [piece]

theorem walk_support_mem_piece (U : Finset W) (x y : W)
    (hy : y ∈ U) (hxy : H.Adj x y) (v : V)
    (hv : v ∈ (chosenWalk H G r support L endpoint hpath x y hxy).support) :
    v ∈ piece H G r support L endpoint hpath U x := by
  apply Finset.mem_insert_of_mem
  apply Finset.mem_biUnion.mpr
  refine ⟨y, Finset.mem_filter.mpr ⟨hy, hxy⟩, ?_⟩
  unfold pathSet
  simp only [dif_pos hxy]
  exact List.mem_toFinset.mpr hv

theorem endpoint_mem_piece (U : Finset W) (x y : W)
    (hy : y ∈ U) (hxy : H.Adj x y) :
    endpoint x y hxy ∈ piece H G r support L endpoint hpath U x :=
  walk_support_mem_piece H G r support L endpoint hpath U x y hy hxy _
    (Walk.end_mem_support _)

theorem piece_connected (U : Finset W) (x : W) :
    (G.induce (↑(piece H G r support L endpoint hpath U x) : Set V)).Connected := by
  let P := piece H G r support L endpoint hpath U x
  have hroot : r x ∈ P := rep_mem_piece H G r support L endpoint hpath U x
  have hreach (v : P) : (G.induce (↑P : Set V)).Reachable
      ⟨r x, hroot⟩ v := by
    rcases Finset.mem_insert.mp v.2 with hv | hv
    · have heq : v = ⟨r x, hroot⟩ := Subtype.ext hv
      subst v
      rfl
    · obtain ⟨y, hy, hvSet⟩ := Finset.mem_biUnion.mp hv
      obtain ⟨hyU, hxy⟩ := Finset.mem_filter.mp hy
      let p := chosenWalk H G r support L endpoint hpath x y hxy
      have hvp : v.1 ∈ p.support := by
        simpa [p, pathSet, hxy] using hvSet
      let q := p.takeUntil v.1 hvp
      have hqP : ∀ z ∈ q.support, z ∈ (↑P : Set V) := by
        intro z hz
        exact walk_support_mem_piece H G r support L endpoint hpath U x y
          hyU hxy z (p.support_takeUntil_subset_support hvp hz)
      exact (q.induce (↑P : Set V) hqP).reachable
  letI : Nonempty P := ⟨⟨r x, hroot⟩⟩
  refine ⟨?_⟩
  intro a b
  exact (hreach a).symm.trans (hreach b)

theorem piece_connector (U : Finset W) (x y : W)
    (hx : x ∈ U) (hy : y ∈ U) (hxy : H.Adj x y)
    (hlink : ∀ a b (hab : H.Adj a b),
      G.Adj (endpoint a b hab) (endpoint b a hab.symm)) :
    ∃ a ∈ piece H G r support L endpoint hpath U x,
      ∃ b ∈ piece H G r support L endpoint hpath U y,
        G.Adj a b := by
  exact ⟨endpoint x y hxy,
    endpoint_mem_piece H G r support L endpoint hpath U x y hy hxy,
    endpoint y x hxy.symm,
    endpoint_mem_piece H G r support L endpoint hpath U y x hx hxy.symm,
    hlink x y hxy⟩

theorem selected_union_card_le (U : Finset W) (d : ℕ)
    (hdeg : ∀ x, H.degree x ≤ d) :
    (U.biUnion (piece H G r support L endpoint hpath U)).card ≤
      (1 + d * (L + 1)) * U.card := by
  calc
    (U.biUnion (piece H G r support L endpoint hpath U)).card ≤
        U.card * (1 + d * (L + 1)) := by
          apply Finset.card_biUnion_le_card_mul
          intro x hx
          exact piece_card_le H G r support L endpoint hpath U x d (hdeg x)
    _ = (1 + d * (L + 1)) * U.card := by ac_rfl

/-- Finite route pieces for every bag in `U`, with a uniform safe size bound. -/
theorem exists_selected_pieces_of_intrinsic_diameter
    (U : Finset W) (d : ℕ)
    (hdeg : ∀ x, H.degree x ≤ d)
    (hend : ∀ x y (h : H.Adj x y), endpoint x y h ∈ support x)
    (hrep : ∀ x, r x ∈ support x)
    (hconn : ∀ x, (G.induce (↑(support x) : Set V)).Connected)
    (hdiam : ∀ x (a b : (↑(support x) : Set V)),
      (G.induce (↑(support x) : Set V)).dist a b ≤ L)
    (hlink : ∀ x y (h : H.Adj x y),
      G.Adj (endpoint x y h) (endpoint y x h.symm)) :
    ∃ P : W → Finset V,
      (∀ x ∈ U, r x ∈ P x ∧ P x ⊆ support x ∧
        (G.induce (↑(P x) : Set V)).Connected ∧
        (P x).card ≤ 1 + d * (L + 1)) ∧
      (∀ x y, x ∈ U → y ∈ U → H.Adj x y →
        ∃ a ∈ P x, ∃ b ∈ P y, G.Adj a b) ∧
      (U.biUnion P).card ≤ (1 + d * (L + 1)) * U.card := by
  let hp : ∀ x y (h : H.Adj x y),
      ∃ p : G.Walk (r x) (endpoint x y h),
        p.length ≤ L ∧ ∀ v ∈ p.support, v ∈ support x :=
    path_of_intrinsic_diameter H G r support L endpoint hend hrep hconn hdiam
  let P : W → Finset V := piece H G r support L endpoint hp U
  refine ⟨P, ?_, ?_, ?_⟩
  · intro x hx
    exact ⟨rep_mem_piece H G r support L endpoint hp U x,
      piece_subset_support H G r support L endpoint hp hrep U x,
      piece_connected H G r support L endpoint hp U x,
      piece_card_le H G r support L endpoint hp U x d (hdeg x)⟩
  · intro x y hx hy hxy
    exact piece_connector H G r support L endpoint hp U x y hx hy hxy hlink
  · exact selected_union_card_le H G r support L endpoint hp U d hdeg

end ryo.SelectedPieces
end Unit322
section Unit323
-- ryo.TargetFinalSelectedPieces
/-! Connect an actual terminal bag state to the finite path-piece input
used by the separator transfer argument. -/
namespace ryo.Planar.TargetFinalSelectedPieces

open scoped Classical
open SimpleGraph
open ryo.Planar.BagState

variable {n : ℕ} {G : SimpleGraph (Fin n)} (S : State G)

noncomputable def activeRep (x : Active S) : Fin n :=
  Classical.choose (S.nonempty x.1 x.2)

theorem activeRep_mem_bag (x : Active S) :
    activeRep S x ∈ S.bag x.1 :=
  Classical.choose_spec (S.nonempty x.1 x.2)

theorem activeRep_mem_support (x : Active S) :
    activeRep S x ∈ S.support x.1 :=
  S.contained x.1 x.2 (activeRep_mem_bag S x)

theorem activeRep_injective : Function.Injective (activeRep S) := by
  intro x y h
  apply Subtype.ext
  have hy : activeRep S x ∈ S.bag y.1 := by
    rw [h]
    exact activeRep_mem_bag S y
  exact S.bag_unique x.2 y.2 (activeRep_mem_bag S x) hy

noncomputable def activeConflict : SimpleGraph (Active S) :=
  S.supportConflict.induce (Active S)

theorem activeConflict_of_support_overlap (x y : Active S)
    (hne : x ≠ y)
    (hoverlap : ∃ v, v ∈ S.support x.1 ∧ v ∈ S.support y.1) :
    (activeConflict S).Adj x y := by
  have hval : x.1 ≠ y.1 := by
    intro heq
    exact hne (Subtype.ext heq)
  have hnot : ¬Disjoint (S.support x.1) (S.support y.1) := by
    rw [Finset.disjoint_left]
    exact fun hd => by
      obtain ⟨v, hvx, hvy⟩ := hoverlap
      exact hd hvx hvy
  exact ⟨hval, x.2, y.2, hnot⟩

private theorem linkPair_exists (x y : Active S)
    (h : (activeQuotient S).Adj x y) :
    ∃ p : Fin n × Fin n,
      p.1 ∈ S.bag x.1 ∧ p.2 ∈ S.bag y.1 ∧ G.Adj p.1 p.2 := by
  change (quotient S.H S.active S.bag).Adj x.1 y.1 at h
  obtain ⟨_, _, _, u, hu, v, hv, huv⟩ := h
  exact ⟨(u,v), hu, hv, S.surviving huv⟩

private noncomputable def linkPair (x y : Active S)
    (h : (activeQuotient S).Adj x y) :
    {p : Fin n × Fin n //
      p.1 ∈ S.bag x.1 ∧ p.2 ∈ S.bag y.1 ∧ G.Adj p.1 p.2} :=
  ⟨Classical.choose (linkPair_exists S x y h),
    Classical.choose_spec (linkPair_exists S x y h)⟩

noncomputable def endpoint (x y : Active S)
    (h : (activeQuotient S).Adj x y) : Fin n :=
  if x.1 < y.1 then (linkPair S x y h).1.1
  else (linkPair S y x h.symm).1.2

theorem endpoint_mem_support (x y : Active S)
    (h : (activeQuotient S).Adj x y) :
    endpoint S x y h ∈ S.support x.1 := by
  classical
  unfold endpoint
  split_ifs with hlt
  · exact S.contained x.1 x.2 (linkPair S x y h).2.1
  · exact S.contained x.1 x.2 (linkPair S y x h.symm).2.2.1

theorem endpoint_adj (x y : Active S)
    (h : (activeQuotient S).Adj x y) :
    G.Adj (endpoint S x y h) (endpoint S y x h.symm) := by
  classical
  have hne : x.1 ≠ y.1 := by
    change (quotient S.H S.active S.bag).Adj x.1 y.1 at h
    exact h.1
  by_cases hlt : x.1 < y.1
  · have hnot : ¬ y.1 < x.1 := by omega
    simp only [endpoint, hlt, hnot]
    exact (linkPair S x y h).2.2.2
  · have hgt : y.1 < x.1 := by omega
    simp only [endpoint, hlt, hgt]
    exact (linkPair S y x h.symm).2.2.2.symm

theorem activeQuotient_degree_le (x : Active S) :
    (activeQuotient S).degree x ≤
      (quotient S.H S.active S.bag).degree x.1 := by
  classical
  let f : (activeQuotient S).neighborSet x →
      (quotient S.H S.active S.bag).neighborSet x.1 :=
    fun y => ⟨y.1.1, y.2⟩
  have hf : Function.Injective f := by
    intro a b h
    apply Subtype.ext
    apply Subtype.ext
    exact congrArg (fun z : (quotient S.H S.active S.bag).neighborSet x.1 => z.1) h
  simpa only [SimpleGraph.card_neighborSet_eq_degree] using
    (Fintype.card_le_of_injective f hf)

theorem activeConflict_degree_le (x : Active S) :
    (activeConflict S).degree x ≤ S.supportConflict.degree x.1 := by
  classical
  let f : (activeConflict S).neighborSet x →
      S.supportConflict.neighborSet x.1 :=
    fun y => ⟨y.1.1, y.2⟩
  have hf : Function.Injective f := by
    intro a b h
    apply Subtype.ext
    apply Subtype.ext
    exact congrArg (fun z : S.supportConflict.neighborSet x.1 => z.1) h
  simpa only [SimpleGraph.card_neighborSet_eq_degree] using
    (Fintype.card_le_of_injective f hf)

/-- For every induced subgraph of the actual terminal quotient, use one
representative per active bag and at most one short path per incident link.
The selected union is linear in the number of bags, even when full supports
overlap and are much larger. -/
theorem exists_selected_pieces
    (L d : ℕ)
    (hdiam : ∀ x : Active S,
      ∀ a b : (S.support x.1 : Set (Fin n)),
        (G.induce (S.support x.1 : Set (Fin n))).dist a b ≤ L)
    (hdeg : ∀ x : Active S, (activeQuotient S).degree x ≤ d)
    (U : Finset (Active S)) :
    ∃ P : Active S → Finset (Fin n),
      (∀ x ∈ U, activeRep S x ∈ P x ∧
        P x ⊆ S.support x.1 ∧
        (G.induce (↑(P x) : Set (Fin n))).Connected ∧
        (P x).card ≤ 1 + d * (L + 1)) ∧
      (∀ x y, x ∈ U → y ∈ U → (activeQuotient S).Adj x y →
        ∃ a ∈ P x, ∃ b ∈ P y, G.Adj a b) ∧
      (U.biUnion P).card ≤ (1 + d * (L + 1)) * U.card := by
  exact ryo.SelectedPieces.exists_selected_pieces_of_intrinsic_diameter
    (activeQuotient S) G (activeRep S) (fun x => S.support x.1)
    L (endpoint S) U d hdeg
    (endpoint_mem_support S) (activeRep_mem_support S)
    (fun x => S.connected x.1 x.2) hdiam (endpoint_adj S)

theorem final_active_degree_uniform
    {g : AtlasA.Graph n}
    (R : ryo.Planar.TargetChoice.RoundData g)
    (τ : ℝ) (hτ : 0 < τ)
    (x : Active (ryo.Planar.TargetFinalMarkedCut.finalHeavyCut R.state τ)) :
    (activeQuotient
      (ryo.Planar.TargetFinalMarkedCut.finalHeavyCut R.state τ)).degree x ≤
      ⌈((2 ^ R.massExponent : ℕ) : ℝ) / τ⌉₊ := by
  let X := ryo.Planar.TargetFinalMarkedCut.finalHeavyCut R.state τ
  calc
    (activeQuotient X).degree x ≤
        (quotient X.H X.active X.bag).degree x.1 :=
      activeQuotient_degree_le X x
    _ = X.marked.degree x.1 := by
      rw [ryo.Planar.TargetFinalMarkedCut.finalHeavyCut_quotient]
    _ ≤ ⌈((2 ^ R.massExponent : ℕ) : ℝ) / τ⌉₊ :=
      ryo.Planar.TargetFinalMarkedCut.finalHeavyCut_marked_degree_uniform
        R τ hτ x.1

theorem final_active_conflict_degree_uniform
    {g : AtlasA.Graph n}
    (R : ryo.Planar.TargetChoice.RoundData g)
    (τ : ℝ)
    (x : Active (ryo.Planar.TargetFinalMarkedCut.finalHeavyCut R.state τ)) :
    (activeConflict
      (ryo.Planar.TargetFinalMarkedCut.finalHeavyCut R.state τ)).degree x ≤
      R.degreeBound := by
  let X := ryo.Planar.TargetFinalMarkedCut.finalHeavyCut R.state τ
  calc
    (activeConflict X).degree x ≤ X.supportConflict.degree x.1 :=
      activeConflict_degree_le X x
    _ = R.state.supportConflict.degree x.1 := rfl
    _ ≤ R.degreeBound := R.degree_le x.1

/-- The actual terminal public output provides short selected paths for
every induced active-bag subgraph, with constants fixed before the graph
order and the particular public history. -/
theorem public_final_selected_pieces
    {g : AtlasA.Graph n}
    (b : ryo.Planar.TargetChoice.PublicBounds)
    (P : ryo.Planar.TargetChoice.PublicPhysicalData g b)
    (τ : ℝ) (hτ : 0 < τ)
    (U : Finset
      (Active (ryo.Planar.TargetFinalMarkedCut.finalHeavyCut P.round.state τ))) :
    let X := ryo.Planar.TargetFinalMarkedCut.finalHeavyCut P.round.state τ
    let d := ⌈((2 ^ b.exponent : ℕ) : ℝ) / τ⌉₊
    ∃ Q : Active X → Finset (Fin n),
      (∀ x ∈ U, activeRep X x ∈ Q x ∧
        Q x ⊆ X.support x.1 ∧
        ((ryo.PlaneDrawingBridge.graph g).induce
          (↑(Q x) : Set (Fin n))).Connected ∧
        (Q x).card ≤ 1 + d * (b.diameter + 1)) ∧
      (∀ x y, x ∈ U → y ∈ U → (activeQuotient X).Adj x y →
        ∃ a ∈ Q x, ∃ c ∈ Q y,
          (ryo.PlaneDrawingBridge.graph g).Adj a c) ∧
      (U.biUnion Q).card ≤ (1 + d * (b.diameter + 1)) * U.card ∧
      (∀ x y : Active X, x ≠ y →
        (∃ v, v ∈ X.support x.1 ∧ v ∈ X.support y.1) →
        (activeConflict X).Adj x y) ∧
      (∀ x : Active X, (activeConflict X).degree x ≤ b.degree) := by
  let X := ryo.Planar.TargetFinalMarkedCut.finalHeavyCut P.round.state τ
  let d := ⌈((2 ^ b.exponent : ℕ) : ℝ) / τ⌉₊
  have hdiam : ∀ x : Active X,
      ∀ a c : (X.support x.1 : Set (Fin n)),
        ((ryo.PlaneDrawingBridge.graph g).induce
          (X.support x.1 : Set (Fin n))).dist a c ≤ b.diameter := by
    intro x a c
    exact P.diameter_bound x.1 x.2 a c
  have hdeg : ∀ x : Active X, (activeQuotient X).degree x ≤ d := by
    intro x
    simpa only [d, P.exponent_eq] using
      (final_active_degree_uniform P.round τ hτ x)
  obtain ⟨Q, hQ, hlink, hsize⟩ :=
    exists_selected_pieces X b.diameter d hdiam hdeg U
  refine ⟨Q, hQ, hlink, hsize, ?_, ?_⟩
  · intro x y hne hoverlap
    exact activeConflict_of_support_overlap X x y hne hoverlap
  · intro x
    simpa only [P.degree_eq] using
      (final_active_conflict_degree_uniform P.round τ x)

end ryo.Planar.TargetFinalSelectedPieces
end Unit323
section Unit324
-- ryo.QuotientTransfer
open SimpleGraph
open scoped Classical

namespace ryo.QuotientTransfer

variable {W V : Type*} (H : SimpleGraph W)

theorem constant_on_reachable {K : Type*} (f : W → K)
    (hedge : ∀ x y, H.Adj x y → f x = f y) {x y : W}
    (hxy : H.Reachable x y) : f x = f y := by
  have hconst : ∀ a b : W, Relation.ReflTransGen H.Adj a b → f a = f b := by
    intro a b hab
    induction hab with
    | refl => rfl
    | tail _ hadj ih => exact ih.trans (hedge _ _ hadj)
  exact hconst x y ((H.reachable_iff_reflTransGen x y).mp hxy)

theorem component_constant {K : Type*} (f : W → K)
    (hedge : ∀ x y, H.Adj x y → f x = f y)
    (C : H.ConnectedComponent) :
    ∃ k : K, ∀ x ∈ C.supp, f x = k := by
  obtain ⟨w, hw⟩ := C.exists_rep
  refine ⟨f w, ?_⟩
  intro x hx
  have heq : H.connectedComponentMk x = H.connectedComponentMk w := by
    calc
      H.connectedComponentMk x = C := hx
      _ = H.connectedComponentMk w := hw.symm
  exact constant_on_reachable H f hedge (ConnectedComponent.eq.mp heq)

theorem component_card_le_of_fiber_bound {K : Type*} [Finite W]
    (f : W → K) (hedge : ∀ x y, H.Adj x y → f x = f y)
    (N : ℕ)
    (hbalanced : ∀ k : K, 3 * ({x : W | f x = k} : Set W).ncard ≤ 2 * N)
    (C : H.ConnectedComponent) :
    3 * C.supp.ncard ≤ 2 * N := by
  obtain ⟨k, hk⟩ := component_constant H f hedge C
  have hsub : C.supp ⊆ {x : W | f x = k} := by
    intro x hx
    exact hk x hx
  have hcard := Set.ncard_le_ncard hsub
  exact (Nat.mul_le_mul_left 3 hcard).trans (hbalanced k)

variable (G : SimpleGraph V) (S : Set W) (T : Set V) (r : W → V)

/-- Representative balance transfers from the original graph to quotient components. -/
theorem quotient_component_two_thirds [Finite W]
    (hrep : ∀ x ∈ S, r x ∈ T)
    (hedge : ∀ x y, (hx : x ∈ S) → (hy : y ∈ S) → H.Adj x y →
      (G.induce T).Reachable ⟨r x, hrep x hx⟩ ⟨r y, hrep y hy⟩)
    (N : ℕ)
    (hbalanced : ∀ D : (G.induce T).ConnectedComponent,
      3 * ({x : S | (G.induce T).connectedComponentMk
        ⟨r x.1, hrep x.1 x.2⟩ = D} : Set S).ncard ≤ 2 * N)
    (C : (H.induce S).ConnectedComponent) :
    3 * C.supp.ncard ≤ 2 * N := by
  let f : S → (G.induce T).ConnectedComponent := fun x =>
    (G.induce T).connectedComponentMk ⟨r x.1, hrep x.1 x.2⟩
  have hconst : ∀ x y : S, (H.induce S).Adj x y → f x = f y := by
    intro x y hxy
    apply ConnectedComponent.sound
    exact hedge x.1 y.1 x.2 y.2 hxy
  exact component_card_le_of_fiber_bound (H.induce S) f hconst N hbalanced C

/-- The separator balances representatives of the original bag set `U`.
Removing bad bags leaves `S ⊆ U`; injectivity of representatives converts
the geometric count to a quotient component count. -/
theorem quotient_component_of_joint_balance [Finite W]
    (U : Set W) (hSU : S ⊆ U) (hrinj : Function.Injective r)
    (hrep : ∀ x ∈ S, r x ∈ T)
    (hedge : ∀ x y, (hx : x ∈ S) → (hy : y ∈ S) → H.Adj x y →
      (G.induce T).Reachable ⟨r x, hrep x hx⟩ ⟨r y, hrep y hy⟩)
    (hseparator : ∀ D : (G.induce T).ConnectedComponent,
      3 * ((Subtype.val '' D.supp) ∩ (r '' U)).ncard ≤ 2 * U.ncard)
    (C : (H.induce S).ConnectedComponent) :
    3 * C.supp.ncard ≤ 2 * U.ncard := by
  apply quotient_component_two_thirds H G S T r hrep hedge U.ncard ?_ C
  intro D
  let E : Set S := {x | (G.induce T).connectedComponentMk
    ⟨r x.1, hrep x.1 x.2⟩ = D}
  let rr : S → V := fun x => r x.1
  have hrr : Function.Injective rr := by
    intro x y h
    exact Subtype.ext (hrinj h)
  have hsubset : rr '' E ⊆ (Subtype.val '' D.supp) ∩ (r '' U) := by
    rintro y ⟨x, hx, rfl⟩
    constructor
    · refine ⟨⟨r x.1, hrep x.1 x.2⟩, ?_, rfl⟩
      exact hx
    · exact ⟨x.1, hSU x.2, rfl⟩
  have hcard := Set.ncard_le_ncard hsubset
  rw [Set.ncard_image_of_injective E hrr] at hcard
  exact (Nat.mul_le_mul_left 3 hcard).trans (hseparator D)

/-- Removing all bags whose support meets the separator is a safe overestimate
of removing bags whose selected representative paths meet it. -/
noncomputable def badBags [DecidableEq V] (U : Finset W) (X : Finset V)
    (support : W → Finset V) : Finset W :=
  U.filter fun x => (support x ∩ X).Nonempty

theorem card_badBags_le [Fintype W] [DecidableEq W]
    [DecidableEq V] (U : Finset W) (X : Finset V)
    (support : W → Finset V) (M : ℕ)
    (hinc : ∀ v ∈ X, (U.filter fun x => v ∈ support x).card ≤ M) :
    (badBags U X support).card ≤ M * X.card := by
  let fibers : V → Finset W := fun v => U.filter fun x => v ∈ support x
  have hsub : badBags U X support ⊆ X.biUnion fibers := by
    intro x hx
    have h := Finset.mem_filter.mp hx
    obtain ⟨v, hv⟩ := h.2
    have hvS := (Finset.mem_inter.mp hv).1
    have hvX := (Finset.mem_inter.mp hv).2
    have hxU := h.1
    exact Finset.mem_biUnion.mpr ⟨v, hvX, Finset.mem_filter.mpr ⟨hxU, hvS⟩⟩
  have hcard : (X.biUnion fibers).card ≤ X.card * M := by
    apply Finset.card_biUnion_le_card_mul
    intro v hv
    exact hinc v hv
  exact (Finset.card_le_card hsub).trans (by simpa only [Nat.mul_comm] using hcard)

/-- Connected selected pieces and one connector edge give the surviving
representative route without explicitly constructing a walk. -/
theorem good_edge_reachable_of_pieces [DecidableEq W] [DecidableEq V]
    (U : Finset W) (A X : Finset V) (P : W → Finset V)
    (r : W → V)
    (hrep : ∀ x ∈ U, r x ∈ P x)
    (hPA : ∀ x ∈ U, P x ⊆ A)
    (hconn : ∀ x ∈ U, (G.induce (↑(P x) : Set V)).Connected)
    (hlink : ∀ x y, x ∈ U → y ∈ U → H.Adj x y →
      ∃ a ∈ P x, ∃ b ∈ P y, G.Adj a b)
    (x y : W) (hx : x ∈ U \ badBags U X P)
    (hy : y ∈ U \ badBags U X P) (hxy : H.Adj x y) :
    (G.induce (↑(A \ X) : Set V)).Reachable
      ⟨r x, by
        have hxU := (Finset.mem_sdiff.mp hx).1
        apply Finset.mem_sdiff.mpr
        refine ⟨hPA x hxU (hrep x hxU), ?_⟩
        intro hrX
        exact (Finset.mem_sdiff.mp hx).2 (Finset.mem_filter.mpr
          ⟨hxU, ⟨r x, Finset.mem_inter.mpr ⟨hrep x hxU, hrX⟩⟩⟩)⟩
      ⟨r y, by
        have hyU := (Finset.mem_sdiff.mp hy).1
        apply Finset.mem_sdiff.mpr
        refine ⟨hPA y hyU (hrep y hyU), ?_⟩
        intro hrX
        exact (Finset.mem_sdiff.mp hy).2 (Finset.mem_filter.mpr
          ⟨hyU, ⟨r y, Finset.mem_inter.mpr ⟨hrep y hyU, hrX⟩⟩⟩)⟩ := by
  have hxU := (Finset.mem_sdiff.mp hx).1
  have hyU := (Finset.mem_sdiff.mp hy).1
  have hpx : (↑(P x) : Set V) ⊆ (↑(A \ X) : Set V) := by
    intro v hv
    apply Finset.mem_sdiff.mpr
    refine ⟨hPA x hxU hv, ?_⟩
    intro hvX
    exact (Finset.mem_sdiff.mp hx).2 (Finset.mem_filter.mpr
      ⟨hxU, ⟨v, Finset.mem_inter.mpr ⟨hv, hvX⟩⟩⟩)
  have hpy : (↑(P y) : Set V) ⊆ (↑(A \ X) : Set V) := by
    intro v hv
    apply Finset.mem_sdiff.mpr
    refine ⟨hPA y hyU hv, ?_⟩
    intro hvX
    exact (Finset.mem_sdiff.mp hy).2 (Finset.mem_filter.mpr
      ⟨hyU, ⟨v, Finset.mem_inter.mpr ⟨hv, hvX⟩⟩⟩)
  obtain ⟨a, ha, b, hb, hab⟩ := hlink x y hxU hyU hxy
  have hleft : (G.induce (↑(A \ X) : Set V)).Reachable
      ⟨r x, hpx (hrep x hxU)⟩ ⟨a, hpx ha⟩ := by
    exact ((hconn x hxU) ⟨r x, hrep x hxU⟩ ⟨a, ha⟩).map
      ((G.induceHomOfLE hpx).toHom)
  have hright : (G.induce (↑(A \ X) : Set V)).Reachable
      ⟨b, hpy hb⟩ ⟨r y, hpy (hrep y hyU)⟩ := by
    exact ((hconn y hyU) ⟨b, hb⟩ ⟨r y, hrep y hyU⟩).map
      ((G.induceHomOfLE hpy).toHom)
  have hmid : (G.induce (↑(A \ X) : Set V)).Adj
      ⟨a, hpx ha⟩ ⟨b, hpy hb⟩ := hab
  exact hleft.trans (hmid.reachable.trans hright)

/-- The form used by the manuscript: `P x` is the finite selected route piece
inside the full support of bag `x`; only `P x` needs to avoid the separator. -/
theorem quotient_separator_of_pieces
    [Fintype W] [DecidableEq W] [DecidableEq V]
    (U : Finset W) (A X : Finset V) (P support : W → Finset V)
    (r : W → V) (M : ℕ)
    (hrinj : Function.Injective r)
    (hrep : ∀ x ∈ U, r x ∈ P x)
    (hPA : ∀ x ∈ U, P x ⊆ A)
    (hPsupport : ∀ x ∈ U, P x ⊆ support x)
    (hinc : ∀ v ∈ X, (U.filter fun x => v ∈ support x).card ≤ M)
    (hconn : ∀ x ∈ U, (G.induce (↑(P x) : Set V)).Connected)
    (hlink : ∀ x y, x ∈ U → y ∈ U → H.Adj x y →
      ∃ a ∈ P x, ∃ b ∈ P y, G.Adj a b)
    (hseparator : ∀ D : (G.induce (↑(A \ X) : Set V)).ConnectedComponent,
      3 * ((Subtype.val '' D.supp) ∩ (r '' (↑U : Set W))).ncard ≤ 2 * U.card) :
    (badBags U X P).card ≤ M * X.card ∧
      ∀ C : (H.induce (↑(U \ badBags U X P) : Set W)).ConnectedComponent,
        3 * C.supp.ncard ≤ 2 * U.card := by
  let good := U \ badBags U X P
  have hincP : ∀ v ∈ X, (U.filter fun x => v ∈ P x).card ≤ M := by
    intro v hv
    apply le_trans (Finset.card_le_card ?_) (hinc v hv)
    intro x hx
    obtain ⟨hxU, hvP⟩ := Finset.mem_filter.mp hx
    exact Finset.mem_filter.mpr ⟨hxU, hPsupport x hxU hvP⟩
  have hrepGood : ∀ x ∈ good, r x ∈ A \ X := by
    intro x hx
    obtain ⟨hxU, hxNot⟩ := Finset.mem_sdiff.mp hx
    apply Finset.mem_sdiff.mpr
    refine ⟨hPA x hxU (hrep x hxU), ?_⟩
    intro hrX
    exact hxNot (Finset.mem_filter.mpr
      ⟨hxU, ⟨r x, Finset.mem_inter.mpr ⟨hrep x hxU, hrX⟩⟩⟩)
  have hSU : (↑good : Set W) ⊆ (↑U : Set W) := by
    intro x hx
    exact (Finset.mem_sdiff.mp hx).1
  have hedgeGood : ∀ x y, (hx : x ∈ (↑good : Set W)) →
      (hy : y ∈ (↑good : Set W)) → H.Adj x y →
      (G.induce (↑(A \ X) : Set V)).Reachable
        ⟨r x, hrepGood x hx⟩ ⟨r y, hrepGood y hy⟩ := by
    intro x y hx hy hxy
    exact good_edge_reachable_of_pieces H G U A X P r hrep hPA hconn hlink
      x y hx hy hxy
  refine ⟨card_badBags_le U X P M hincP, ?_⟩
  intro C
  have h := quotient_component_of_joint_balance H G (↑good : Set W)
    (↑(A \ X) : Set V) r (↑U : Set W) hSU hrinj hrepGood
    hedgeGood (by simpa using hseparator) C
  simpa using h

/-- If every distinct pair of bags sharing a vertex is adjacent in `C`,
and each bag has at most `D` neighbors inside `U`, then a vertex belongs
to at most `D + 1` bags of `U`. -/
theorem card_bags_containing_le_succ (C : SimpleGraph W) (support : W → Finset V)
    (U : Finset W) (D : ℕ)
    (hconflict : ∀ w ∈ U, ∀ w' ∈ U, w ≠ w' →
      (support w ∩ support w').Nonempty → C.Adj w w')
    (hdegree : ∀ w ∈ U, (U.filter (C.Adj w)).card ≤ D)
    (v : V) :
    (U.filter fun w => v ∈ support w).card ≤ D + 1 := by
  let S := U.filter fun w => v ∈ support w
  by_cases hS : S.Nonempty
  · obtain ⟨w, hw⟩ := hS
    have hwU : w ∈ U := (Finset.mem_filter.mp hw).1
    have hwv : v ∈ support w := (Finset.mem_filter.mp hw).2
    have hsub : S.erase w ⊆ U.filter (C.Adj w) := by
      intro w' hw'
      have hw'S : w' ∈ S := Finset.mem_of_mem_erase hw'
      have hw'U : w' ∈ U := (Finset.mem_filter.mp hw'S).1
      have hw'v : v ∈ support w' := (Finset.mem_filter.mp hw'S).2
      have hne : w ≠ w' := (Finset.ne_of_mem_erase hw').symm
      apply Finset.mem_filter.mpr
      refine ⟨hw'U, hconflict w hwU w' hw'U hne ?_⟩
      exact ⟨v, Finset.mem_inter.mpr ⟨hwv, hw'v⟩⟩
    have hcard := Finset.card_le_card hsub
    have herase := Finset.card_erase_add_one hw
    dsimp [S] at *
    have hdeg := hdegree w hwU
    omega
  · have : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hS
    simp [S, this]

/-- Global conflict-graph degree gives the same incidence bound. -/
theorem card_bags_containing_le_succ_of_degree [Fintype W]
    (C : SimpleGraph W) (support : W → Finset V)
    (U : Finset W) (D : ℕ)
    (hconflict : ∀ w ∈ U, ∀ w' ∈ U, w ≠ w' →
      (support w ∩ support w').Nonempty → C.Adj w w')
    (hdegree : ∀ w ∈ U, C.degree w ≤ D)
    (v : V) :
    (U.filter fun w => v ∈ support w).card ≤ D + 1 := by
  classical
  apply card_bags_containing_le_succ C support U D hconflict
  · intro w hw
    calc
      (U.filter (C.Adj w)).card ≤ (C.neighborFinset w).card := by
        apply Finset.card_le_card
        intro w' hw'
        simp only [SimpleGraph.neighborFinset_eq_filter, Finset.mem_filter,
          Finset.mem_univ, true_and]
        exact (Finset.mem_filter.mp hw').2
      _ = C.degree w := C.card_neighborFinset_eq_degree w
      _ ≤ D := hdegree w hw

end ryo.QuotientTransfer

end Unit324
section Unit325
-- ryo.QuotientConflict
open scoped Classical

namespace ryo.QuotientConflict

open ryo.QuotientTransfer

variable {W V : Type*} (H : SimpleGraph W) (G : SimpleGraph V)

/-- A degree bound on the bag conflict graph supplies the separator's
support-incidence premise. -/
theorem quotient_separator_of_pieces_of_conflict_degree
    [Fintype W]
    (U : Finset W) (A X : Finset V) (P support : W → Finset V)
    (r : W → V) (C : SimpleGraph W) (D : ℕ)
    (hrinj : Function.Injective r)
    (hrep : ∀ x ∈ U, r x ∈ P x)
    (hPA : ∀ x ∈ U, P x ⊆ A)
    (hPsupport : ∀ x ∈ U, P x ⊆ support x)
    (hconflict : ∀ w ∈ U, ∀ w' ∈ U, w ≠ w' →
      (support w ∩ support w').Nonempty → C.Adj w w')
    (hdegree : ∀ w ∈ U, C.degree w ≤ D)
    (hconn : ∀ x ∈ U, (G.induce (↑(P x) : Set V)).Connected)
    (hlink : ∀ x y, x ∈ U → y ∈ U → H.Adj x y →
      ∃ a ∈ P x, ∃ b ∈ P y, G.Adj a b)
    (hseparator : ∀ E : (G.induce (↑(A \ X) : Set V)).ConnectedComponent,
      3 * ((Subtype.val '' E.supp) ∩ (r '' (↑U : Set W))).ncard ≤ 2 * U.card) :
    (badBags U X P).card ≤ (D + 1) * X.card ∧
      ∀ K : (H.induce (↑(U \ badBags U X P) : Set W)).ConnectedComponent,
        3 * K.supp.ncard ≤ 2 * U.card := by
  classical
  apply quotient_separator_of_pieces H G U A X P support r (D + 1)
    hrinj hrep hPA hPsupport ?_ hconn hlink hseparator
  intro v _
  exact card_bags_containing_le_succ_of_degree C support U D hconflict hdegree v

end ryo.QuotientConflict
end Unit325
section Unit326
-- ryo.TargetFinalSeparatorTransfer
/-! The actual terminal public quotient satisfies every hypothesis of the
generic quotient separator transfer, apart from the planar separator itself. -/
namespace ryo.Planar.TargetFinalSeparatorTransfer

open scoped Classical
open ryo.Planar.TargetFinalSelectedPieces
open ryo.Planar.TargetChoice
open ryo.Planar.TargetFinalMarkedCut
open ryo.QuotientTransfer

theorem public_final_separator_transfer
    {n : ℕ} {g : AtlasA.Graph n}
    (b : PublicBounds) (P : PublicPhysicalData g b)
    (τ : ℝ) (hτ : 0 < τ)
    (U : Finset (Active (finalHeavyCut P.round.state τ))) :
    let X := finalHeavyCut P.round.state τ
    let d := ⌈((2 ^ b.exponent : ℕ) : ℝ) / τ⌉₊
    let G := ryo.PlaneDrawingBridge.graph g
    ∃ Q : Active X → Finset (Fin n), ∃ A : Finset (Fin n),
      A = U.biUnion Q ∧
      A.card ≤ (1 + d * (b.diameter + 1)) * U.card ∧
      (∀ Y : Finset (Fin n),
        (∀ E : (G.induce (↑(A \ Y) : Set (Fin n))).ConnectedComponent,
          3 * ((Subtype.val '' E.supp) ∩
            (activeRep X '' (↑U : Set (Active X)))).ncard ≤
              2 * U.card) →
        (badBags U Y Q).card ≤ (b.degree + 1) * Y.card ∧
        ∀ K : ((activeQuotient X).induce
          (↑(U \ badBags U Y Q) : Set (Active X))).ConnectedComponent,
          3 * K.supp.ncard ≤ 2 * U.card) := by
  classical
  let X := finalHeavyCut P.round.state τ
  let G := ryo.PlaneDrawingBridge.graph g
  obtain ⟨Q, hQ, hlink, hsize, hconf, hdeg⟩ :=
    public_final_selected_pieces b P τ hτ U
  let A : Finset (Fin n) := U.biUnion Q
  refine ⟨Q, A, rfl, hsize, ?_⟩
  intro Y hsep
  have hDiff :
      (@SDiff.sdiff (Finset (Fin n))
        (@Finset.instSDiff (Fin n) (instDecidableEqFin n)) A Y) =
      (@SDiff.sdiff (Finset (Fin n))
        (@Finset.instSDiff (Fin n) (Classical.decEq _)) A Y) := by
    ext v
    simp
  rw [hDiff] at hsep
  have htransfer :=
    ryo.QuotientConflict.quotient_separator_of_pieces_of_conflict_degree
    (activeQuotient X) G U A Y Q (fun x => X.support x.1)
    (activeRep X) (activeConflict X) b.degree
    (activeRep_injective X)
    (fun x hx => (hQ x hx).1)
    (by
      intro x hx v hv
      exact Finset.mem_biUnion.mpr ⟨x, hx, hv⟩)
    (fun x hx => (hQ x hx).2.1)
    (by
      intro x hx y hy hne hmeet
      obtain ⟨v, hv⟩ := hmeet
      have hv' : v ∈ X.support x.1 ∧ v ∈ X.support y.1 := by
        simpa using hv
      exact hconf x y hne ⟨v, hv'.1, hv'.2⟩)
    (fun x hx => hdeg x)
    (fun x hx => (hQ x hx).2.2.1)
    hlink hsep
  have hbad :
      (@badBags (Active X) (Fin n) (Classical.decEq _) U Y Q) =
      (@badBags (Active X) (Fin n) (instDecidableEqFin n) U Y Q) := by
    ext x
    simp only [badBags, Finset.mem_filter]
    constructor
    · rintro ⟨hx, ⟨v, hv⟩⟩
      exact ⟨hx, ⟨v, by simpa only [Finset.mem_inter] using hv⟩⟩
    · rintro ⟨hx, ⟨v, hv⟩⟩
      exact ⟨hx, ⟨v, by simpa only [Finset.mem_inter] using hv⟩⟩
  rw [hbad] at htransfer
  have hUdiff :
      (@SDiff.sdiff (Finset (Active X))
        (@Finset.instSDiff (Active X) (Classical.decEq _))
        U (badBags U Y Q)) =
      (@SDiff.sdiff (Finset (Active X))
        (@Finset.instSDiff (Active X) (inferInstance))
        U (badBags U Y Q)) := by
    ext x
    simp
  rw [hUdiff] at htransfer
  simpa only [X, G] using htransfer

end ryo.Planar.TargetFinalSeparatorTransfer
end Unit326
section Unit327
-- PaperLib.Combinatorics.Network.LayeredFlow
/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Layered Flows and Path Decomposition

A *layered flow* of depth `k` on a finite vertex type `α` is a step-indexed nonnegative real
edge-weight function `w : Fin k → α → α → ℝ` satisfying flow conservation at every intermediate
layer: for each step `j : Fin k` with `j.val + 1 < k` and every vertex `v : α`, the total incoming
weight `∑ u, w j u v` equals the total outgoing weight `∑ x, w ⟨j.val + 1, hj⟩ v x`.

Every layered flow of positive depth has constant total weight across all layers and decomposes as
a finite positively weighted sum of full-length directed paths supported on the positive edges of
`w`, with the path weights summing to the total flow value. As a consequence, any step-indexed
edge-length function admits a positive-support path whose length is at most the flow-weighted
average length.

## Main declarations

* `Combinatorics.Network.IsLayeredFlow`, `Combinatorics.Network.isLayeredFlow_def`,
  `Combinatorics.Network.isLayeredFlow_iff`, `Combinatorics.Network.IsLayeredFlow.nonneg`,
  `Combinatorics.Network.IsLayeredFlow.balance`, `Combinatorics.Network.isLayeredFlow_zero`:
  the layered flow predicate and its basic API.
* `Combinatorics.Network.layeredFlowTotal`, `Combinatorics.Network.layeredFlowTotal_def`,
  `Combinatorics.Network.IsLayeredFlow.layeredFlowTotal_eq`,
  `Combinatorics.Network.IsLayeredFlow.layeredFlowTotal_nonneg`,
  `Combinatorics.Network.IsLayeredFlow.eq_zero_of_layeredFlowTotal_eq_zero`:
  layer totals, layer invariance, nonnegativity, and vanishing characterization.
* `Combinatorics.Network.IsLayeredFlow.exists_pos_path`: existence of a positive-support path when
  the total flow is strictly positive.
* `Combinatorics.Network.IsLayeredFlow.exists_path_decomposition`: exact finite path decomposition
  of any layered flow of positive depth into positively weighted positive-support paths.
* `Combinatorics.Network.sum_mul_pathLength_eq_sum_mul_weight`,
  `Combinatorics.Network.IsLayeredFlow.exists_pos_path_length_le`,
  `Combinatorics.Network.IsLayeredFlow.exists_pos_path_length_le_of_total_eq_one`:
  weighted path-length identity and averaging corollaries.
* `Combinatorics.Network.exists_nontrivial_isLayeredFlow`,
  `Combinatorics.Network.exists_not_isLayeredFlow_balance`,
  `Combinatorics.Network.exists_not_isLayeredFlow_nonneg`:
  nontrivial positive and negative witnesses on `Fin 2`.
-/

section

namespace Combinatorics.Network

open Finset

/-! ### Layered flows and total flow value -/

section Defs

variable {α : Type*} [Fintype α] {k : ℕ}

/-- A step-indexed edge-weight function `w : Fin k → α → α → ℝ` is a *layered flow* if every edge
weight is nonnegative and, at every intermediate layer, the total incoming weight at each vertex
equals its total outgoing weight. -/
def IsLayeredFlow (w : Fin k → α → α → ℝ) : Prop :=
  (∀ (j : Fin k) (u v : α), 0 ≤ w j u v) ∧
    ∀ (j : Fin k) (hj : j.val + 1 < k) (v : α),
      ∑ u : α, w j u v = ∑ x : α, w ⟨j.val + 1, hj⟩ v x

/-- Characterization of `IsLayeredFlow` by nonnegativity and intermediate-layer conservation. -/
@[simp, grind =]
theorem isLayeredFlow_iff (w : Fin k → α → α → ℝ) :
    IsLayeredFlow w ↔
      (∀ (j : Fin k) (u v : α), 0 ≤ w j u v) ∧
        ∀ (j : Fin k) (hj : j.val + 1 < k) (v : α),
          ∑ u : α, w j u v = ∑ x : α, w ⟨j.val + 1, hj⟩ v x :=
  Iff.rfl

/-- Nonnegativity of edge weights in a layered flow. -/
theorem IsLayeredFlow.nonneg {w : Fin k → α → α → ℝ} (hw : IsLayeredFlow w)
    (j : Fin k) (u v : α) : 0 ≤ w j u v :=
  hw.1 j u v

/-- Intermediate-layer flow conservation at vertex `v` between steps `j` and `j + 1`. -/
theorem IsLayeredFlow.balance {w : Fin k → α → α → ℝ} (hw : IsLayeredFlow w)
    (j : Fin k) (hj : j.val + 1 < k) (v : α) :
    ∑ u : α, w j u v = ∑ x : α, w ⟨j.val + 1, hj⟩ v x :=
  hw.2 j hj v

/-- The total flow weight carried across layer `j`. -/
def layeredFlowTotal (w : Fin k → α → α → ℝ) (j : Fin k) : ℝ :=
  ∑ u : α, ∑ v : α, w j u v

/-- Definitional equation for `layeredFlowTotal`. -/
theorem layeredFlowTotal_def (w : Fin k → α → α → ℝ) (j : Fin k) :
    layeredFlowTotal w j = ∑ u : α, ∑ v : α, w j u v :=
  rfl

/-- A layered flow has nonnegative total weight on every layer. -/
theorem IsLayeredFlow.layeredFlowTotal_nonneg {w : Fin k → α → α → ℝ}
    (hw : IsLayeredFlow w) (j : Fin k) : 0 ≤ layeredFlowTotal w j :=
  sum_nonneg fun u _ ↦ sum_nonneg fun v _ ↦ hw.nonneg j u v

/-- Adjacent layers of a layered flow carry equal total flow. -/
private theorem IsLayeredFlow.layeredFlowTotal_succ {w : Fin k → α → α → ℝ}
    (hw : IsLayeredFlow w) (j : Fin k) (hj : j.val + 1 < k) :
    layeredFlowTotal w j = layeredFlowTotal w ⟨j.val + 1, hj⟩ := by
  rw [layeredFlowTotal_def, layeredFlowTotal_def, sum_comm]
  exact sum_congr rfl fun v _ ↦ hw.balance j hj v

/-- Every layer of a layered flow carries the same total flow as layer `0`. -/
private theorem IsLayeredFlow.layeredFlowTotal_eq_zero_layer {w : Fin k → α → α → ℝ}
    (hw : IsLayeredFlow w) (hk : 0 < k) :
    ∀ (n : ℕ) (hn : n < k), layeredFlowTotal w ⟨n, hn⟩ = layeredFlowTotal w ⟨0, hk⟩
  | 0, _ => rfl
  | n + 1, hn => by
    have hn' : n < k := Nat.lt_of_succ_lt hn
    rw [← hw.layeredFlowTotal_succ ⟨n, hn'⟩ hn]
    exact hw.layeredFlowTotal_eq_zero_layer hk n hn'

/-- In a layered flow, the total flow is independent of the layer index. -/
theorem IsLayeredFlow.layeredFlowTotal_eq {w : Fin k → α → α → ℝ}
    (hw : IsLayeredFlow w) (j₁ j₂ : Fin k) :
    layeredFlowTotal w j₁ = layeredFlowTotal w j₂ := by
  have hk : 0 < k := Nat.lt_of_le_of_lt (Nat.zero_le _) j₁.isLt
  rw [hw.layeredFlowTotal_eq_zero_layer hk j₁.val j₁.isLt,
    hw.layeredFlowTotal_eq_zero_layer hk j₂.val j₂.isLt]

/-- If a layered flow has zero total weight on some layer `j₀`, then every edge weight vanishes. -/
theorem IsLayeredFlow.eq_zero_of_layeredFlowTotal_eq_zero {w : Fin k → α → α → ℝ}
    (hw : IsLayeredFlow w) {j₀ : Fin k} (h0 : layeredFlowTotal w j₀ = 0)
    (j : Fin k) (u v : α) : w j u v = 0 := by
  have hj : ∑ a : α, ∑ b : α, w j a b = 0 := by
    rw [← layeredFlowTotal_def, hw.layeredFlowTotal_eq j j₀, h0]
  have hu : ∑ b : α, w j u b = 0 :=
    (sum_eq_zero_iff_of_nonneg fun a _ ↦
      sum_nonneg fun b _ ↦ hw.nonneg j a b).mp hj u (mem_univ u)
  exact (sum_eq_zero_iff_of_nonneg fun b _ ↦ hw.nonneg j u b).mp hu v (mem_univ v)

end Defs

/-! ### Existence of a positive-support path -/

section PosPath

variable {α : Type*} [Fintype α]

/-- Starting from a vertex `v` with positive outgoing weight at step `i`, a layered flow admits a
forward extension of positive-weight steps through all remaining layers. -/
private theorem IsLayeredFlow.exists_pos_tail {k : ℕ} {w : Fin k → α → α → ℝ}
    (hw : IsLayeredFlow w) :
    ∀ (d : ℕ) (i : ℕ) (hi : i + d < k) (v : α),
      0 < ∑ x : α, w ⟨i, by omega⟩ v x →
      ∃ τ : Fin (d + 2) → α,
        τ 0 = v ∧
          ∀ (r : Fin (d + 1)),
            0 < w ⟨i + r.val, by omega⟩ (τ r.castSucc) (τ r.succ)
  | 0, i, hi, v, hpos => by
    have hlt : ∑ _x : α, (0 : ℝ) < ∑ x : α, w ⟨i, hi⟩ v x := by simpa using hpos
    obtain ⟨x, _, hx⟩ := exists_lt_of_sum_lt hlt
    refine ⟨Fin.cons v (fun _ ↦ x), rfl, fun r ↦ ?_⟩
    have hr : r = 0 := Fin.ext (by omega)
    subst hr
    simpa using hx
  | d + 1, i, hi, v, hpos => by
    have hi0 : i < k := by omega
    have hi1 : i + 1 < k := by omega
    have hlt : ∑ _x : α, (0 : ℝ) < ∑ x : α, w ⟨i, hi0⟩ v x := by simpa using hpos
    obtain ⟨x, _, hx⟩ := exists_lt_of_sum_lt hlt
    have hin : 0 < ∑ u : α, w ⟨i, hi0⟩ u x := by
      have hle : w ⟨i, hi0⟩ v x ≤ ∑ u : α, w ⟨i, hi0⟩ u x :=
        single_le_sum (fun u _ ↦ hw.nonneg ⟨i, hi0⟩ u x) (mem_univ v)
      exact lt_of_lt_of_le hx hle
    have hout : 0 < ∑ y : α, w ⟨i + 1, hi1⟩ x y := by
      rwa [← hw.balance ⟨i, hi0⟩ hi1 x]
    obtain ⟨τ, hτ0, hτpos⟩ := hw.exists_pos_tail d (i + 1) (by omega) x hout
    refine ⟨Fin.cons v τ, rfl, fun r ↦ ?_⟩
    refine Fin.cases ?_ ?_ r
    · simpa [hτ0] using hx
    · intro r'
      have h := hτpos r'
      have hidx : (⟨i + 1 + r'.val, by omega⟩ : Fin k) = ⟨i + r'.succ.val, by omega⟩ := by
        ext
        simp [Nat.add_comm, Nat.add_left_comm]
      rw [hidx] at h
      simpa using h

/-- If a layered flow of positive depth has strictly positive total flow, then there exists a path
whose edges all have strictly positive weight. -/
theorem IsLayeredFlow.exists_pos_path {k : ℕ} (hk : 0 < k) {w : Fin k → α → α → ℝ}
    (hw : IsLayeredFlow w) (hpos : 0 < layeredFlowTotal w ⟨0, hk⟩) :
    ∃ γ : Fin (k + 1) → α, ∀ j : Fin k, 0 < w j (γ j.castSucc) (γ j.succ) := by
  obtain ⟨d, rfl⟩ : ∃ d, k = d + 1 := ⟨k - 1, by omega⟩
  have hlt : ∑ _u : α, (0 : ℝ) < ∑ u : α, ∑ v : α, w ⟨0, hk⟩ u v := by
    simpa [layeredFlowTotal_def] using hpos
  obtain ⟨u, _, hu⟩ := exists_lt_of_sum_lt hlt
  obtain ⟨τ, _, hτ⟩ := hw.exists_pos_tail d 0 (by omega) u hu
  refine ⟨τ, fun j ↦ ?_⟩
  have h := hτ j
  have hidx : (⟨0 + j.val, by omega⟩ : Fin (d + 1)) = j := by
    ext
    simp
  rwa [hidx] at h

end PosPath

/-! ### Path decomposition of layered flows -/

section PathDecomposition

variable {α : Type*} [Fintype α]

/-- Single-path indicator edge weight of mass `lam` along path `γ`. -/
private def pathWeight {k : ℕ} [DecidableEq α] (γ : Fin (k + 1) → α) (lam : ℝ)
    (j : Fin k) (u v : α) : ℝ :=
  if γ j.castSucc = u ∧ γ j.succ = v then lam else 0

/-- Subtracting a bottleneck mass `lam` along a positive-support path preserves the layered flow
property. -/
private theorem IsLayeredFlow.sub_pathWeight {k : ℕ} [DecidableEq α] {w : Fin k → α → α → ℝ}
    (hw : IsLayeredFlow w) (γ : Fin (k + 1) → α) {lam : ℝ}
    (hlam : ∀ j : Fin k, lam ≤ w j (γ j.castSucc) (γ j.succ)) :
    IsLayeredFlow (fun j u v ↦ w j u v - pathWeight γ lam j u v) := by
  refine ⟨fun j u v ↦ ?_, fun j hj v ↦ ?_⟩
  · dsimp only [pathWeight]
    split_ifs with h
    · rcases h with ⟨rfl, rfl⟩
      linarith [hlam j]
    · linarith [hw.nonneg j u v]
  · simp only [sum_sub_distrib, hw.balance j hj v]
    congr 1
    have hL : ∑ u : α, pathWeight γ lam j u v = if γ j.succ = v then lam else 0 := by
      unfold pathWeight
      by_cases hv : γ j.succ = v
      · simp [hv]
      · simp [hv]
    have hR :
        ∑ x : α, pathWeight γ lam ⟨j.val + 1, hj⟩ v x = if γ j.succ = v then lam else 0 := by
      unfold pathWeight
      have hcast : (⟨j.val + 1, hj⟩ : Fin k).castSucc = j.succ := by
        ext
        simp
      rw [hcast]
      by_cases hv : γ j.succ = v
      · simp [hv]
      · simp [hv]
    rw [hL, hR]

/-- Total flow on layer `j` decreases by `lam` when subtracting `pathWeight γ lam`. -/
private theorem layeredFlowTotal_sub_pathWeight {k : ℕ} [DecidableEq α]
    (w : Fin k → α → α → ℝ) (γ : Fin (k + 1) → α) (lam : ℝ) (j : Fin k) :
    layeredFlowTotal (fun j' u v ↦ w j' u v - pathWeight γ lam j' u v) j =
      layeredFlowTotal w j - lam := by
  rw [layeredFlowTotal_def, layeredFlowTotal_def]
  simp only [sum_sub_distrib]
  congr 1
  have hsum : ∑ u : α, ∑ v : α, pathWeight γ lam j u v = lam := by
    unfold pathWeight
    trans ∑ u : α, (if γ j.castSucc = u then lam else 0)
    · refine sum_congr rfl fun u _ ↦ ?_
      by_cases hu : γ j.castSucc = u
      · simp [hu]
      · simp [hu]
    · simp
  exact hsum

/-- Auxiliary strong-induction step for layered-flow path decomposition, parameterized by an upper
bound `n` on the cardinality of the positive-edge support. -/
private theorem IsLayeredFlow.exists_path_decomposition_aux {k : ℕ} (hk : 0 < k)
    [DecidableEq α] :
    ∀ (n : ℕ) (w : Fin k → α → α → ℝ),
      IsLayeredFlow w →
      (univ.filter (fun p : Fin k × α × α ↦ 0 < w p.1 p.2.1 p.2.2)).card ≤ n →
      ∃ (m : ℕ) (γ : Fin m → Fin (k + 1) → α) (lam : Fin m → ℝ),
        (∀ r : Fin m, 0 < lam r) ∧
        (∀ r : Fin m, ∀ j : Fin k, 0 < w j (γ r j.castSucc) (γ r j.succ)) ∧
        (∀ (j : Fin k) (u v : α),
          w j u v = ∑ r : Fin m, if γ r j.castSucc = u ∧ γ r j.succ = v then lam r else 0) ∧
        ∑ r : Fin m, lam r = layeredFlowTotal w ⟨0, hk⟩ := by
  intro n
  induction n with
  | zero =>
    intro w hw hcard
    have hempty : univ.filter (fun p : Fin k × α × α ↦ 0 < w p.1 p.2.1 p.2.2) = ∅ :=
      card_eq_zero.mp (Nat.eq_zero_of_le_zero hcard)
    have hzero : ∀ (j : Fin k) (u v : α), w j u v = 0 := by
      intro j u v
      have hnot : ¬ 0 < w j u v := by
        intro hpos
        have hmem :
            (j, u, v) ∈ univ.filter (fun p : Fin k × α × α ↦ 0 < w p.1 p.2.1 p.2.2) := by
          simpa using hpos
        rw [hempty] at hmem
        exact notMem_empty _ hmem
      exact le_antisymm (not_lt.mp hnot) (hw.nonneg j u v)
    refine ⟨0, Fin.elim0, Fin.elim0, fun r ↦ Fin.elim0 r, fun r ↦ Fin.elim0 r, ?_, ?_⟩
    · intro j u v
      simp [hzero j u v]
    · simp [layeredFlowTotal_def, hzero]
  | succ n ih =>
    intro w hw hcard
    by_cases htot : layeredFlowTotal w ⟨0, hk⟩ = 0
    · have hzero : ∀ (j : Fin k) (u v : α), w j u v = 0 :=
        hw.eq_zero_of_layeredFlowTotal_eq_zero htot
      refine ⟨0, Fin.elim0, Fin.elim0, fun r ↦ Fin.elim0 r, fun r ↦ Fin.elim0 r, ?_, ?_⟩
      · intro j u v
        simp [hzero j u v]
      · simp [htot]
    · have hpos : 0 < layeredFlowTotal w ⟨0, hk⟩ :=
        lt_of_le_of_ne (hw.layeredFlowTotal_nonneg ⟨0, hk⟩) (Ne.symm htot)
      obtain ⟨γ₀, hγ₀⟩ := hw.exists_pos_path hk hpos
      have hne : (univ : Finset (Fin k)).Nonempty := ⟨⟨0, hk⟩, mem_univ _⟩
      obtain ⟨jmin, _, hjmin⟩ :=
        exists_min_image (univ : Finset (Fin k)) (fun j ↦ w j (γ₀ j.castSucc) (γ₀ j.succ)) hne
      set lam₀ : ℝ := w jmin (γ₀ jmin.castSucc) (γ₀ jmin.succ)
      have hlam₀_pos : 0 < lam₀ := hγ₀ jmin
      have hlam₀_le : ∀ j : Fin k, lam₀ ≤ w j (γ₀ j.castSucc) (γ₀ j.succ) :=
        fun j ↦ hjmin j (mem_univ j)
      set w' : Fin k → α → α → ℝ := fun j u v ↦ w j u v - pathWeight γ₀ lam₀ j u v
      have hw' : IsLayeredFlow w' := hw.sub_pathWeight γ₀ hlam₀_le
      have hsub :
          univ.filter (fun p : Fin k × α × α ↦ 0 < w' p.1 p.2.1 p.2.2) ⊂
            univ.filter (fun p : Fin k × α × α ↦ 0 < w p.1 p.2.1 p.2.2) := by
        rw [ssubset_iff_subset_ne]
        refine ⟨?_, ?_⟩
        · intro p hp
          simp only [mem_filter, mem_univ, true_and] at hp ⊢
          have hp_nonneg : 0 ≤ pathWeight γ₀ lam₀ p.1 p.2.1 p.2.2 := by
            unfold pathWeight
            split_ifs
            · exact le_of_lt hlam₀_pos
            · exact le_rfl
          linarith
        · intro heq
          have hmem :
              (jmin, γ₀ jmin.castSucc, γ₀ jmin.succ) ∈
                univ.filter (fun p : Fin k × α × α ↦ 0 < w p.1 p.2.1 p.2.2) := by
            simpa using hγ₀ jmin
          rw [← heq] at hmem
          simp only [mem_filter, mem_univ, true_and, w', pathWeight, and_self, ↓reduceIte,
            lam₀, sub_self, lt_self_iff_false] at hmem
      have hcard' :
          (univ.filter (fun p : Fin k × α × α ↦ 0 < w' p.1 p.2.1 p.2.2)).card ≤ n := by
        have hlt := card_lt_card hsub
        omega
      obtain ⟨m, γ', lam', hlam'_pos, hγ'_pos, hw'_eq, hsum'⟩ := ih w' hw' hcard'
      refine ⟨m + 1, Fin.cons γ₀ γ', Fin.cons lam₀ lam', ?_, ?_, ?_, ?_⟩
      · intro r
        exact Fin.cases hlam₀_pos hlam'_pos r
      · intro r j
        refine Fin.cases (hγ₀ j) (fun r' ↦ ?_) r
        simp only [Fin.cons_succ]
        have hpos' : 0 < w' j (γ' r' j.castSucc) (γ' r' j.succ) := hγ'_pos r' j
        have hpw : 0 ≤ pathWeight γ₀ lam₀ j (γ' r' j.castSucc) (γ' r' j.succ) := by
          unfold pathWeight
          split_ifs
          · exact le_of_lt hlam₀_pos
          · exact le_rfl
        dsimp only [w'] at hpos'
        linarith
      · intro j u v
        rw [Fin.sum_univ_succ]
        simp only [Fin.cons_zero, Fin.cons_succ]
        have hrec := hw'_eq j u v
        dsimp only [w', pathWeight] at hrec
        linarith
      · rw [Fin.sum_univ_succ]
        simp only [Fin.cons_zero, Fin.cons_succ]
        rw [hsum']
        have htot' : layeredFlowTotal w' ⟨0, hk⟩ = layeredFlowTotal w ⟨0, hk⟩ - lam₀ :=
          layeredFlowTotal_sub_pathWeight w γ₀ lam₀ ⟨0, hk⟩
        linarith

/-- **Path Decomposition Theorem for Layered Flows**: every layered flow `w` of positive depth `k`
on a finite vertex type `α` admits a finite decomposition into positively weighted full-length
paths supported on the positive edges of `w`, whose weights sum to the total flow of `w`. -/
theorem IsLayeredFlow.exists_path_decomposition {k : ℕ} (hk : 0 < k)
    {w : Fin k → α → α → ℝ} (hw : IsLayeredFlow w) :
    ∃ (m : ℕ) (γ : Fin m → Fin (k + 1) → α) (lam : Fin m → ℝ),
      (∀ r : Fin m, 0 < lam r) ∧
      (∀ r : Fin m, ∀ j : Fin k, 0 < w j (γ r j.castSucc) (γ r j.succ)) ∧
      (∀ (j : Fin k) (u v : α),
        w j u v = ∑ r : Fin m,
          @ite ℝ (γ r j.castSucc = u ∧ γ r j.succ = v) (Classical.propDecidable _) (lam r) 0) ∧
      ∑ r : Fin m, lam r = layeredFlowTotal w ⟨0, hk⟩ := by
  classical
  have h := IsLayeredFlow.exists_path_decomposition_aux (α := α) hk
    (univ.filter (fun p : Fin k × α × α ↦ 0 < w p.1 p.2.1 p.2.2)).card w hw le_rfl
  obtain ⟨m, γ, lam, h1, h2, h3, h4⟩ := h
  refine ⟨m, γ, lam, h1, h2, fun j u v ↦ ?_, h4⟩
  rw [h3 j u v]
  exact sum_congr rfl fun r _ ↦ by split_ifs <;> rfl

end PathDecomposition

/-! ### Weighted path-length identity and averaging corollaries -/

section PathLength

variable {α : Type*} [Fintype α]

/-- If edge weights `w` decompose as a weighted sum of paths `(γ r, lam r)`, then the
weight-averaged total path length equals the inner product of the step-indexed length function
`len` with `w`. -/
theorem sum_mul_pathLength_eq_sum_mul_weight {k m : ℕ}
    (len w : Fin k → α → α → ℝ) (γ : Fin m → Fin (k + 1) → α) (lam : Fin m → ℝ)
    (hw : ∀ (j : Fin k) (u v : α),
      w j u v = ∑ r : Fin m,
        @ite ℝ (γ r j.castSucc = u ∧ γ r j.succ = v) (Classical.propDecidable _) (lam r) 0) :
    ∑ r : Fin m, lam r * (∑ j : Fin k, len j (γ r j.castSucc) (γ r j.succ)) =
      ∑ j : Fin k, ∑ u : α, ∑ v : α, len j u v * w j u v := by
  classical
  calc
    ∑ r : Fin m, lam r * (∑ j : Fin k, len j (γ r j.castSucc) (γ r j.succ))
        = ∑ r : Fin m, ∑ j : Fin k, lam r * len j (γ r j.castSucc) (γ r j.succ) := by
          refine sum_congr rfl fun r _ ↦ mul_sum _ _ _
    _ = ∑ j : Fin k, ∑ r : Fin m, lam r * len j (γ r j.castSucc) (γ r j.succ) := sum_comm
    _ = ∑ j : Fin k, ∑ u : α, ∑ v : α, len j u v * w j u v := by
          refine sum_congr rfl fun j _ ↦ ?_
          have hwj : ∀ u v : α,
              w j u v =
                ∑ r : Fin m, if γ r j.castSucc = u ∧ γ r j.succ = v then lam r else 0 := by
            intro u v
            rw [hw j u v]
            exact sum_congr rfl fun r _ ↦ by split_ifs <;> rfl
          simp_rw [hwj, mul_sum]
          trans ∑ r : Fin m, ∑ u : α, ∑ v : α,
            len j u v * (if γ r j.castSucc = u ∧ γ r j.succ = v then lam r else 0)
          · refine sum_congr rfl fun r _ ↦ ?_
            symm
            trans ∑ u : α, (if γ r j.castSucc = u then
                len j u (γ r j.succ) * lam r else 0)
            · refine sum_congr rfl fun u _ ↦ ?_
              by_cases hu : γ r j.castSucc = u
              · simp [hu]
              · simp [hu]
            · simp [mul_comm]
          · rw [sum_comm]
            refine sum_congr rfl fun u _ ↦ sum_comm

/-- **Averaging Corollary for Layered Flows**: for any layered flow `w` of positive depth with
strictly positive total weight and any step-indexed edge-length function `len`, there exists a
positive-support path whose length scaled by the total flow is at most the `w`-weighted total edge
length. -/
theorem IsLayeredFlow.exists_pos_path_length_le {k : ℕ} (hk : 0 < k)
    {w : Fin k → α → α → ℝ} (hw : IsLayeredFlow w)
    (hpos : 0 < layeredFlowTotal w ⟨0, hk⟩) (len : Fin k → α → α → ℝ) :
    ∃ γ : Fin (k + 1) → α,
      (∀ j : Fin k, 0 < w j (γ j.castSucc) (γ j.succ)) ∧
        layeredFlowTotal w ⟨0, hk⟩ * (∑ j : Fin k, len j (γ j.castSucc) (γ j.succ)) ≤
          ∑ j : Fin k, ∑ u : α, ∑ v : α, len j u v * w j u v := by
  obtain ⟨m, γ, lam, hlam_pos, hγ_pos, hw_eq, hsum_lam⟩ := hw.exists_path_decomposition hk
  have hm : 0 < m := by
    by_contra hm0
    have hm' : m = 0 := Nat.eq_zero_of_not_pos hm0
    subst hm'
    simp at hsum_lam
    linarith
  have hne : (univ : Finset (Fin m)).Nonempty := ⟨⟨0, hm⟩, mem_univ _⟩
  obtain ⟨r₀, _, hr₀⟩ :=
    exists_min_image (univ : Finset (Fin m))
      (fun r ↦ ∑ j : Fin k, len j (γ r j.castSucc) (γ r j.succ)) hne
  refine ⟨γ r₀, hγ_pos r₀, ?_⟩
  rw [← hsum_lam, sum_mul, ← sum_mul_pathLength_eq_sum_mul_weight len w γ lam hw_eq]
  exact sum_le_sum fun r _ ↦
    mul_le_mul_of_nonneg_left (hr₀ r (mem_univ r)) (le_of_lt (hlam_pos r))

/-- Unit-total specialization of `IsLayeredFlow.exists_pos_path_length_le`: when the total flow
equals `1`, there exists a positive-support path whose length is at most the `w`-weighted sum of
edge lengths. -/
theorem IsLayeredFlow.exists_pos_path_length_le_of_total_eq_one {k : ℕ} (hk : 0 < k)
    {w : Fin k → α → α → ℝ} (hw : IsLayeredFlow w)
    (h1 : layeredFlowTotal w ⟨0, hk⟩ = 1) (len : Fin k → α → α → ℝ) :
    ∃ γ : Fin (k + 1) → α,
      (∀ j : Fin k, 0 < w j (γ j.castSucc) (γ j.succ)) ∧
        ∑ j : Fin k, len j (γ j.castSucc) (γ j.succ) ≤
          ∑ j : Fin k, ∑ u : α, ∑ v : α, len j u v * w j u v := by
  obtain ⟨γ, hγ, hle⟩ := hw.exists_pos_path_length_le hk (by linarith) len
  exact ⟨γ, hγ, by simpa [h1] using hle⟩

end PathLength

/-! ### Nontrivial positive and negative witnesses -/

section Witnesses

end Witnesses

end Combinatorics.Network

end
end Unit327
section Unit328
-- ryo.FiniteTransport433
/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the TauCeti LICENSE.
Adaptation to Lean 4.33.1 and finite real weight vectors by the ryo formalization project.
-/

/-! Finite transport duality in an upper-bound form.
Adapted from `TauCeti/MeasureTheory/OptimalTransport/Finite/Duality.lean`,
including its simplex, Lagrangian, and Sion minimax proofs. No measure imports. -/
namespace ryo.FiniteTransport433
open scoped BigOperators
open Set
variable {ι κ : Type*} [Fintype ι] [Fintype κ]

def IsWeightVec (a : ι → ℝ) : Prop := (∀ i, 0 ≤ a i) ∧ ∑ i, a i = 1

def IsDiscreteCoupling (a : ι → ℝ) (b : κ → ℝ) (P : ι → κ → ℝ) : Prop :=
  (∀ i j, 0 ≤ P i j) ∧ (∀ i, ∑ j, P i j = a i) ∧ (∀ j, ∑ i, P i j = b j)

theorem product_coupling {a : ι → ℝ} {b : κ → ℝ}
    (ha : IsWeightVec a) (hb : IsWeightVec b) :
    IsDiscreteCoupling a b (fun i j => a i * b j) := by
  refine ⟨fun i j => mul_nonneg (ha.1 i) (hb.1 j), ?_, ?_⟩
  · intro i
    simp [← Finset.mul_sum, hb.2]
  · intro j
    simp [← Finset.sum_mul, ha.2]

private def RealPlans (a : ι → ℝ) (b : κ → ℝ) : Set (ι × κ → ℝ) :=
  {f | (∀ q, 0 ≤ f q) ∧ (∀ i, ∑ j, f (i,j) = a i) ∧
    (∀ j, ∑ i, f (i,j) = b j)}

private theorem mem_realPlans_iff {a : ι → ℝ} {b : κ → ℝ} (f : ι × κ → ℝ) :
    f ∈ RealPlans a b ↔ IsDiscreteCoupling a b (fun i j => f (i,j)) := by
  unfold RealPlans IsDiscreteCoupling
  constructor
  · rintro ⟨h0, h1, h2⟩
    exact ⟨fun i j => h0 (i,j), h1, h2⟩
  · rintro ⟨h0, h1, h2⟩
    exact ⟨fun q => h0 q.1 q.2, h1, h2⟩

private def stdSimplexSet : Set (ι × κ → ℝ) :=
  {f | (∀ q, 0 ≤ f q) ∧ ∑ q, f q = 1}

private theorem realPlans_subset_stdSimplex {a : ι → ℝ} {b : κ → ℝ}
    (ha : IsWeightVec a) : RealPlans a b ⊆ stdSimplexSet := by
  intro f hf
  refine ⟨hf.1, ?_⟩
  rw [Fintype.sum_prod_type]
  simpa only [hf.2.1] using ha.2

private theorem isCompact_stdSimplexSet : IsCompact (stdSimplexSet (ι := ι) (κ := κ)) := by
  change IsCompact (stdSimplex ℝ (ι × κ))
  exact isCompact_stdSimplex ℝ (ι × κ)

private theorem isClosed_realPlans (a : ι → ℝ) (b : κ → ℝ) :
    IsClosed (RealPlans a b) := by
  have h1 : IsClosed {f : ι × κ → ℝ | ∀ q, 0 ≤ f q} := by
    simpa only [Set.ofPred_forall] using
      isClosed_iInter fun q => isClosed_le continuous_const (continuous_apply q)
  have h2 : IsClosed {f : ι × κ → ℝ | ∀ i, ∑ j, f (i,j) = a i} := by
    simpa only [Set.ofPred_forall] using isClosed_iInter fun i =>
      isClosed_eq (continuous_finsetSum _ fun j _ => continuous_apply (i,j)) continuous_const
  have h3 : IsClosed {f : ι × κ → ℝ | ∀ j, ∑ i, f (i,j) = b j} := by
    simpa only [Set.ofPred_forall] using isClosed_iInter fun j =>
      isClosed_eq (continuous_finsetSum _ fun i _ => continuous_apply (i,j)) continuous_const
  exact h1.inter (h2.inter h3)

theorem isCompact_realPlans {a : ι → ℝ} {b : κ → ℝ} (ha : IsWeightVec a) :
    IsCompact (RealPlans a b) :=
  IsCompact.of_isClosed_subset isCompact_stdSimplexSet (isClosed_realPlans a b)
    (realPlans_subset_stdSimplex ha)

theorem realPlans_nonempty {a : ι → ℝ} {b : κ → ℝ}
    (ha : IsWeightVec a) (hb : IsWeightVec b) : (RealPlans a b).Nonempty := by
  refine ⟨fun q => a q.1 * b q.2, ?_⟩
  exact (mem_realPlans_iff _).mpr (product_coupling ha hb)

private def costFun (c : ι × κ → ℝ) (f : ι × κ → ℝ) : ℝ :=
  ∑ q, c q * f q

private theorem continuous_costFun (c : ι × κ → ℝ) : Continuous (costFun c) := by
  refine continuous_finsetSum _ fun q _ => ?_
  exact continuous_const.mul (continuous_apply q)

theorem exists_optimal_coupling {a : ι → ℝ} {b : κ → ℝ}
    (ha : IsWeightVec a) (hb : IsWeightVec b) (c : ι × κ → ℝ) :
    ∃ P : ι → κ → ℝ, IsDiscreteCoupling a b P ∧
      ∀ Q : ι → κ → ℝ, IsDiscreteCoupling a b Q →
        (∑ q : ι × κ, c q * P q.1 q.2) ≤
          ∑ q : ι × κ, c q * Q q.1 q.2 := by
  obtain ⟨f, hf, hmin⟩ := (isCompact_realPlans ha).exists_isMinOn
    (realPlans_nonempty ha hb) (continuous_costFun c).continuousOn
  refine ⟨fun i j => f (i,j), (mem_realPlans_iff f).mp hf, ?_⟩
  intro Q hQ
  exact hmin ((mem_realPlans_iff _).mpr hQ)

private theorem sum_fst_mul (φ : ι → ℝ) (f : ι × κ → ℝ) :
    ∑ q, φ q.1 * f q = ∑ i, φ i * ∑ j, f (i, j) := by
  rw [Fintype.sum_prod_type]
  simp [Finset.mul_sum]

private theorem sum_snd_mul (ψ : κ → ℝ) (f : ι × κ → ℝ) :
    ∑ q, ψ q.2 * f q = ∑ j, ψ j * ∑ i, f (i, j) := by
  rw [Fintype.sum_prod_type_right]
  simp [Finset.mul_sum]

private theorem sum_gap_mul (c : ι × κ → ℝ) (φ : ι → ℝ) (ψ : κ → ℝ) (f : ι × κ → ℝ) :
    ∑ q, (c q - φ q.1 - ψ q.2) * f q
      = costFun c f - (∑ i, φ i * ∑ j, f (i, j)) - ∑ j, ψ j * ∑ i, f (i, j) := by
  simp only [sub_mul, Finset.sum_sub_distrib, sum_fst_mul, sum_snd_mul, costFun]

private theorem convex_stdSimplexSet : Convex ℝ (stdSimplexSet (ι := ι) (κ := κ)) := by
  intro f hf g hg a b ha hb hab
  refine ⟨fun q ↦ add_nonneg (smul_nonneg ha (hf.1 q)) (smul_nonneg hb (hg.1 q)), ?_⟩
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum,
    hf.2, hg.2, mul_one, hab]

private def lagrangian (c : ι × κ → ℝ) (w : ι → ℝ) (v : κ → ℝ) (f : ι × κ → ℝ)
    (p : (ι → ℝ) × (κ → ℝ)) : ℝ :=
  ∑ q, (c q - p.1 q.1 - p.2 q.2) * f q + ((∑ i, w i * p.1 i) + ∑ j, v j * p.2 j)

private theorem lagrangian_eq (c : ι × κ → ℝ) (w : ι → ℝ) (v : κ → ℝ) (f : ι × κ → ℝ)
    (p : (ι → ℝ) × (κ → ℝ)) :
    lagrangian c w v f p = costFun c f + (∑ i, p.1 i * (w i - ∑ j, f (i, j)))
      + ∑ j, p.2 j * (v j - ∑ i, f (i, j)) := by
  rw [lagrangian, sum_gap_mul]
  simp only [mul_sub, Finset.sum_sub_distrib, mul_comm]
  ring

private theorem lagrangian_affine_left (c : ι × κ → ℝ) (w : ι → ℝ) (v : κ → ℝ)
    (f f' : ι × κ → ℝ) (p : (ι → ℝ) × (κ → ℝ)) (a b : ℝ) (hab : a + b = 1) :
    lagrangian c w v (a • f + b • f') p
      = a • lagrangian c w v f p + b • lagrangian c w v f' p := by
  simp only [lagrangian, smul_eq_mul]
  have hterm : ∀ q,
      (c q - p.1 q.1 - p.2 q.2) * ((a • f + b • f') q)
        = a * ((c q - p.1 q.1 - p.2 q.2) * f q)
          + b * ((c q - p.1 q.1 - p.2 q.2) * f' q) := by
    intro q
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  rw [Finset.sum_congr rfl fun q _ ↦ hterm q,
    Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  obtain rfl : a = 1 - b := by linarith
  ring

private theorem lagrangian_affine_right (c : ι × κ → ℝ) (w : ι → ℝ) (v : κ → ℝ) (f : ι × κ → ℝ)
    (p p' : (ι → ℝ) × (κ → ℝ)) (a b : ℝ) (hab : a + b = 1) :
    lagrangian c w v f (a • p + b • p')
      = a • lagrangian c w v f p + b • lagrangian c w v f p' := by
  rw [lagrangian_eq, lagrangian_eq, lagrangian_eq]
  simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul]
  have hfst : ∀ i,
      (a * p.1 i + b * p'.1 i) * (w i - ∑ j, f (i, j))
        = a * (p.1 i * (w i - ∑ j, f (i, j)))
          + b * (p'.1 i * (w i - ∑ j, f (i, j))) := by
    intro i
    ring
  have hsnd : ∀ j,
      (a * p.2 j + b * p'.2 j) * (v j - ∑ i, f (i, j))
        = a * (p.2 j * (v j - ∑ i, f (i, j)))
          + b * (p'.2 j * (v j - ∑ i, f (i, j))) := by
    intro j
    ring
  rw [Finset.sum_congr rfl fun i _ ↦ hfst i,
    Finset.sum_congr rfl fun j _ ↦ hsnd j,
    Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    ← Finset.mul_sum, ← Finset.mul_sum]
  obtain rfl : a = 1 - b := by linarith
  ring

private theorem continuous_lagrangian_left (c : ι × κ → ℝ) (w : ι → ℝ) (v : κ → ℝ)
    (p : (ι → ℝ) × (κ → ℝ)) : Continuous fun f ↦ lagrangian c w v f p := by
  simp only [lagrangian]
  exact (continuous_finsetSum _ fun q _ ↦ continuous_const.mul (continuous_apply q)).add
    continuous_const

private theorem continuous_lagrangian_right (c : ι × κ → ℝ) (w : ι → ℝ) (v : κ → ℝ)
    (f : ι × κ → ℝ) : Continuous fun p : (ι → ℝ) × (κ → ℝ) ↦ lagrangian c w v f p := by
  simp only [lagrangian]
  refine (continuous_finsetSum _ fun q _ ↦ ?_).add ((continuous_finsetSum _ fun i _ ↦
    continuous_const.mul ((continuous_apply i).comp continuous_fst)).add
    (continuous_finsetSum _ fun j _ ↦
      continuous_const.mul ((continuous_apply j).comp continuous_snd)))
  exact ((continuous_const.sub ((continuous_apply q.1).comp continuous_fst)).sub
    ((continuous_apply q.2).comp continuous_snd)).mul continuous_const

variable {f : ι × κ → ℝ} {w : ι → ℝ} {v : κ → ℝ}

private theorem iSup_lagrangian_of_mem (c : ι × κ → ℝ) (hf : f ∈ RealPlans w v) :
    ⨆ p : (ι → ℝ) × (κ → ℝ), ((lagrangian c w v f p : ℝ) : EReal)
      = ((costFun c f : ℝ) : EReal) := by
  have hconst : ∀ p : (ι → ℝ) × (κ → ℝ), lagrangian c w v f p = costFun c f := fun p ↦ by
    rw [lagrangian_eq]
    simp [hf.2.1, hf.2.2]
  simp only [hconst]
  exact iSup_const

private theorem iSup_lagrangian_of_notMem (c : ι × κ → ℝ) (hf : f ∈ stdSimplexSet)
    (hnot : f ∉ RealPlans w v) :
    ⨆ p : (ι → ℝ) × (κ → ℝ), ((lagrangian c w v f p : ℝ) : EReal) = ⊤ := by
  classical
  refine (EReal.eq_top_iff_forall_lt _).2 fun y ↦ ?_
  suffices h : ∃ p : (ι → ℝ) × (κ → ℝ), y < lagrangian c w v f p by
    obtain ⟨p, hp⟩ := h
    exact lt_of_lt_of_le (EReal.coe_lt_coe_iff.2 hp)
      (le_iSup (fun p ↦ ((lagrangian c w v f p : ℝ) : EReal)) p)
  rw [RealPlans, Set.mem_ofPred_eq] at hnot
  by_cases hrow : ∀ i, ∑ j, f (i, j) = w i
  · obtain ⟨j₀, hj₀⟩ := not_forall.1 fun hcol ↦ hnot ⟨hf.1, hrow, hcol⟩
    have hd : v j₀ - ∑ i, f (i, j₀) ≠ 0 := sub_ne_zero.2 (Ne.symm hj₀)
    refine ⟨(fun _ ↦ 0, fun j ↦ if j = j₀ then
      (y + 1 - costFun c f) / (v j₀ - ∑ i, f (i, j₀)) else 0), ?_⟩
    rw [lagrangian_eq]
    have hz : ∑ i, (0 : ℝ) * (w i - ∑ j, f (i, j)) = 0 := by simp
    have hs : ∀ t : ℝ, ∑ j, (if j = j₀ then t else 0) * (v j - ∑ i, f (i, j))
        = t * (v j₀ - ∑ i, f (i, j₀)) := fun t ↦ by
      simp [ite_mul, Finset.sum_ite_eq']
    rw [hz, hs, add_zero, div_mul_eq_mul_div, mul_div_assoc, div_self hd, mul_one]
    linarith
  · obtain ⟨i₀, hi₀⟩ := not_forall.1 hrow
    have hd : w i₀ - ∑ j, f (i₀, j) ≠ 0 := sub_ne_zero.2 (Ne.symm hi₀)
    refine ⟨(fun i ↦ if i = i₀ then
      (y + 1 - costFun c f) / (w i₀ - ∑ j, f (i₀, j)) else 0, fun _ ↦ 0), ?_⟩
    rw [lagrangian_eq]
    have hz : ∑ j, (0 : ℝ) * (v j - ∑ i, f (i, j)) = 0 := by simp
    have hs : ∀ t : ℝ, ∑ i, (if i = i₀ then t else 0) * (w i - ∑ j, f (i, j))
        = t * (w i₀ - ∑ j, f (i₀, j)) := fun t ↦ by
      simp [ite_mul, Finset.sum_ite_eq']
    rw [hz, hs, add_zero, div_mul_eq_mul_div, mul_div_assoc, div_self hd, mul_one]
    linarith

private theorem iInf_lagrangian (c : ι × κ → ℝ) (w : ι → ℝ) (v : κ → ℝ)
    (p : (ι → ℝ) × (κ → ℝ)) (q₀ : ι × κ)
    (hq₀ : ∀ q, c q₀ - p.1 q₀.1 - p.2 q₀.2 ≤ c q - p.1 q.1 - p.2 q.2) :
    ⨅ f ∈ stdSimplexSet, ((lagrangian c w v f p : ℝ) : EReal)
      = ((((∑ i, w i * p.1 i) + ∑ j, v j * p.2 j) + (c q₀ - p.1 q₀.1 - p.2 q₀.2) : ℝ) : EReal) := by
  classical
  refine le_antisymm ?_ (le_iInf₂ fun f hf ↦ ?_)
  · have hmem : (fun q ↦ if q = q₀ then (1 : ℝ) else 0) ∈ stdSimplexSet := by
      refine ⟨fun q ↦ by positivity, ?_⟩
      simp
    refine (biInf_le _ hmem).trans (le_of_eq ?_)
    rw [EReal.coe_eq_coe_iff, lagrangian, Finset.sum_eq_single q₀ (fun b _ hb ↦ by simp [hb])
      (by simp)]
    simp [add_comm]
  · rw [EReal.coe_le_coe_iff, lagrangian]
    have hcalc : c q₀ - p.1 q₀.1 - p.2 q₀.2 ≤ ∑ q, (c q - p.1 q.1 - p.2 q.2) * f q :=
      calc c q₀ - p.1 q₀.1 - p.2 q₀.2
          = ∑ q, (c q₀ - p.1 q₀.1 - p.2 q₀.2) * f q := by
            rw [← Finset.mul_sum, hf.2, mul_one]
        _ ≤ ∑ q, (c q - p.1 q.1 - p.2 q.2) * f q :=
            Finset.sum_le_sum fun q _ ↦ mul_le_mul_of_nonneg_right (hq₀ q) (hf.1 q)
    linarith

/-- The finite transport Lagrangian has equal minimax values. -/
theorem lagrangian_minimax {w : ι → ℝ} {v : κ → ℝ}
    (hw : IsWeightVec w) (hv : IsWeightVec v) (c : ι × κ → ℝ) :
    (⨅ f ∈ stdSimplexSet, ⨆ p ∈ (Set.univ : Set ((ι → ℝ) × (κ → ℝ))),
       ((lagrangian c w v f p : ℝ) : EReal)) =
    ⨆ p ∈ (Set.univ : Set ((ι → ℝ) × (κ → ℝ))), ⨅ f ∈ stdSimplexSet,
       ((lagrangian c w v f p : ℝ) : EReal) := by
  refine Sion.minimax'
    (ne_X := (realPlans_nonempty hw hv).mono (realPlans_subset_stdSimplex hw))
    (cX := convex_stdSimplexSet) (kX := isCompact_stdSimplexSet)
    (cY := convex_univ) (hfy := fun p _ ↦ ?_) (hfy' := fun p _ ↦ ?_)
    (hfx := fun f _ ↦ ?_) (hfx' := fun f _ ↦ ?_)
  · exact (continuous_coe_real_ereal.comp
      (continuous_lagrangian_left c w v p)).lowerSemicontinuous.lowerSemicontinuousOn _
  · exact (show ConvexOn ℝ stdSimplexSet (fun f ↦ lagrangian c w v f p) from
      ⟨convex_stdSimplexSet, fun x _ y _ a b _ _ hab ↦
        le_of_eq (lagrangian_affine_left c w v x y p a b hab)⟩).quasiconvexOn.monotone_comp
      (g := Real.toEReal) EReal.coe_strictMono.monotone
  · exact (continuous_coe_real_ereal.comp
      (continuous_lagrangian_right c w v f)).upperSemicontinuous.upperSemicontinuousOn _
  · exact (show ConcaveOn ℝ Set.univ (fun p ↦ lagrangian c w v f p) from
      ⟨convex_univ, fun x _ y _ a b _ _ hab ↦
        le_of_eq (lagrangian_affine_right c w v f x y a b hab).symm⟩).quasiconcaveOn.monotone_comp
      (g := Real.toEReal) EReal.coe_strictMono.monotone

/-- Strong finite duality in the exact upper-bound form needed for a transport inequality.
No maximizing dual potentials are required. -/
theorem optimal_cost_le_of_dual_bound [Nonempty ι] [Nonempty κ]
    {w : ι → ℝ} {v : κ → ℝ} (hw : IsWeightVec w) (hv : IsWeightVec v)
    (c : ι × κ → ℝ) (B : ℝ)
    (hB : ∀ φ : ι → ℝ, ∀ ψ : κ → ℝ,
      (∀ i j, φ i + ψ j ≤ c (i,j)) →
      (∑ i, w i * φ i) + (∑ j, v j * ψ j) ≤ B) :
    ∃ P : ι → κ → ℝ, IsDiscreteCoupling w v P ∧
      (∀ Q : ι → κ → ℝ, IsDiscreteCoupling w v Q →
        (∑ q : ι × κ, c q * P q.1 q.2) ≤ ∑ q : ι × κ, c q * Q q.1 q.2) ∧
      (∑ q : ι × κ, c q * P q.1 q.2) ≤ B := by
  obtain ⟨P, hP, hPmin⟩ := exists_optimal_coupling hw hv c
  refine ⟨P, hP, hPmin, ?_⟩
  have key := lagrangian_minimax hw hv c
  simp only [iSup_univ] at key
  have h1 : (((∑ q : ι × κ, c q * P q.1 q.2) : ℝ) : EReal) ≤
      ⨅ f ∈ stdSimplexSet, ⨆ p : (ι → ℝ) × (κ → ℝ),
        ((lagrangian c w v f p : ℝ) : EReal) := by
    refine le_iInf₂ fun f hf ↦ ?_
    by_cases hmem : f ∈ RealPlans w v
    · rw [iSup_lagrangian_of_mem c hmem, EReal.coe_le_coe_iff]
      exact hPmin (fun i j ↦ f (i,j)) ((mem_realPlans_iff f).mp hmem)
    · rw [iSup_lagrangian_of_notMem c hf hmem]
      exact le_top
  have h2 : (⨆ p : (ι → ℝ) × (κ → ℝ), ⨅ f ∈ stdSimplexSet,
      ((lagrangian c w v f p : ℝ) : EReal)) ≤ (B : EReal) := by
    refine iSup_le fun p ↦ ?_
    obtain ⟨q₀, hq₀⟩ := Finite.exists_min fun q ↦ c q - p.1 q.1 - p.2 q.2
    rw [iInf_lagrangian c w v p q₀ hq₀, EReal.coe_le_coe_iff]
    let δ := c q₀ - p.1 q₀.1 - p.2 q₀.2
    have hshift : ∀ i j, (p.1 i + δ) + p.2 j ≤ c (i,j) := by
      intro i j
      have := hq₀ (i,j)
      dsimp [δ]
      linarith
    have hb := hB (fun i ↦ p.1 i + δ) p.2 hshift
    have hsum : (∑ i, w i * (p.1 i + δ)) = (∑ i, w i * p.1 i) + δ := by
      simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hw.2]
      ring
    rw [hsum] at hb
    dsimp [δ] at hb
    linarith
  rw [key] at h1
  exact EReal.coe_le_coe_iff.mp (h1.trans h2)

end ryo.FiniteTransport433
end Unit328
section Unit329
-- ryo.DiscreteCoupling433
/-
Adapted from formal-papers/PaperLib/MeasureTheory/OptimalTransport/DiscreteCoupling.lean.
Copyright (c) the formal-papers contributors.
Released under Apache 2.0; see formal-papers/LICENSE.
Lean 4.33.1 dependency-minimal interface by the ryo formalization project.
-/

namespace MeasureTheory
open scoped BigOperators
variable {ι κ : Type*} [Fintype ι] [Fintype κ]

abbrev IsWeightVec (w : ι → ℝ) : Prop := ryo.FiniteTransport433.IsWeightVec w

@[simp] theorem isWeightVec_iff (w : ι → ℝ) :
    IsWeightVec w ↔ (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1 := Iff.rfl

theorem IsWeightVec.sum_eq_one {w : ι → ℝ} (hw : IsWeightVec w) : ∑ i, w i = 1 := hw.2

abbrev IsDiscreteCoupling (w : ι → ℝ) (v : κ → ℝ) (P : ι → κ → ℝ) : Prop :=
  ryo.FiniteTransport433.IsDiscreteCoupling w v P

theorem IsDiscreteCoupling.nonneg {w : ι → ℝ} {v : κ → ℝ} {P : ι → κ → ℝ}
    (hP : IsDiscreteCoupling w v P) (i : ι) (j : κ) : 0 ≤ P i j := hP.1 i j

theorem IsDiscreteCoupling.sum_snd {w : ι → ℝ} {v : κ → ℝ} {P : ι → κ → ℝ}
    (hP : IsDiscreteCoupling w v P) (i : ι) : ∑ j, P i j = w i := hP.2.1 i

theorem IsDiscreteCoupling.sum_fst {w : ι → ℝ} {v : κ → ℝ} {P : ι → κ → ℝ}
    (hP : IsDiscreteCoupling w v P) (j : κ) : ∑ i, P i j = v j := hP.2.2 j

end MeasureTheory
end Unit329
section Unit330
-- ryo.GraphVariance433
/-
Adapted from formal-papers/PaperLib/Combinatorics/SimpleGraph/GraphTransport.lean.
Copyright (c) the formal-papers contributors.
Released under Apache 2.0; see formal-papers/LICENSE.
Lean 4.33.1 compatibility edits by the ryo formalization project.
-/

/-!
# Vertex expansion and Lipschitz variance

This Lean 4.33.1 adaptation contains external-neighborhood and vertex-expansion definitions,
and bounds the variance of edge-1-Lipschitz functions under vertex expansion. Finite
transport duality and its graph-distance consequence are in separate ryo modules.
-/

section

open scoped BigOperators ENNReal

namespace SimpleGraph

/-! ### 1. External Neighborhood and Vertex Expansion -/

section ExternalNeighbor

variable {V : Type*} (G : SimpleGraph V)

/-- The **external neighborhood** of a vertex set `W` in `G`: all vertices outside `W` that are
adjacent in `G` to at least one vertex of `W`. -/
def externalNeighborSet (W : Set V) : Set V :=
  {v | v ∉ W ∧ ∃ u ∈ W, G.Adj u v}

/-- Membership characterization for `SimpleGraph.externalNeighborSet`. -/
@[simp, grind =]
theorem mem_externalNeighborSet_iff {W : Set V} {v : V} :
    v ∈ G.externalNeighborSet W ↔ v ∉ W ∧ ∃ u ∈ W, G.Adj u v :=
  Iff.rfl

end ExternalNeighbor

section ExternalNeighborFinset

variable {V : Type*} [Fintype V] (G : SimpleGraph V)

/-- The **external neighborhood finset** of a finite vertex set `W` in a finite graph `G`: all
vertices outside `W` that have a neighbor in `W`. Defined via `classical` so callers need not
supply `DecidableEq V` or `DecidableRel G.Adj`. -/
noncomputable def externalNeighborFinset (W : Finset V) : Finset V :=
  @Finset.filter V (fun v ↦ v ∉ W ∧ ∃ u ∈ W, G.Adj u v) (Classical.decPred _) Finset.univ

/-- Membership characterization for `SimpleGraph.externalNeighborFinset`. -/
@[simp, grind =]
theorem mem_externalNeighborFinset_iff {W : Finset V} {v : V} :
    v ∈ G.externalNeighborFinset W ↔ v ∉ W ∧ ∃ u ∈ W, G.Adj u v := by
  simp [externalNeighborFinset]

/-- Coercion of `SimpleGraph.externalNeighborFinset` to `Set V` agrees with
`SimpleGraph.externalNeighborSet`. -/
@[simp, grind =]
theorem coe_externalNeighborFinset (W : Finset V) :
    (G.externalNeighborFinset W : Set V) = G.externalNeighborSet (W : Set V) := by
  ext v
  simp

/-- A finset `W` is disjoint from its external neighborhood `G.externalNeighborFinset W`. -/
theorem disjoint_externalNeighborFinset (W : Finset V) :
    Disjoint W (G.externalNeighborFinset W) :=
  Finset.disjoint_left.2 fun _ hv hmem ↦ ((G.mem_externalNeighborFinset_iff).1 hmem).1 hv

/-- The cardinality of `W ∪ G.externalNeighborFinset W` equals `W.card` plus the cardinality of
the external neighborhood of `W`. -/
theorem card_union_externalNeighborFinset [DecidableEq V] (W : Finset V) :
    (W ∪ G.externalNeighborFinset W).card = W.card + (G.externalNeighborFinset W).card :=
  Finset.card_union_of_disjoint (G.disjoint_externalNeighborFinset W)

/-- If every neighbor of a vertex in `W₁` lies in `W₂`, then
`G.externalNeighborFinset W₁ ⊆ W₂ \ W₁`. -/
theorem externalNeighborFinset_subset_sdiff [DecidableEq V] {W₁ W₂ : Finset V}
    (h : ∀ u ∈ W₁, ∀ v, G.Adj u v → v ∈ W₂) :
    G.externalNeighborFinset W₁ ⊆ W₂ \ W₁ := by
  intro v hv
  obtain ⟨hv1, u, hu, huv⟩ := (G.mem_externalNeighborFinset_iff).1 hv
  exact Finset.mem_sdiff.2 ⟨h u hu v huv, hv1⟩

/-- A finite graph `G` **has vertex expansion with parameter `ℓ`** if every nonempty vertex subset
`W` of size at most `|V| / 2` satisfies `|W| / ℓ < |N_G(W)|`. -/
def HasVertexExpansion (ℓ : ℝ) : Prop :=
  ∀ W : Finset V, W.Nonempty → (W.card : ℝ) ≤ (Fintype.card V : ℝ) / 2 →
    (W.card : ℝ) / ℓ < ((G.externalNeighborFinset W).card : ℝ)

/-- Characterization of `SimpleGraph.HasVertexExpansion`. -/
@[simp, grind =]
theorem hasVertexExpansion_iff (ℓ : ℝ) :
    G.HasVertexExpansion ℓ ↔
      ∀ W : Finset V, W.Nonempty → (W.card : ℝ) ≤ (Fintype.card V : ℝ) / 2 →
        (W.card : ℝ) / ℓ < ((G.externalNeighborFinset W).card : ℝ) :=
  Iff.rfl

end ExternalNeighborFinset

/-! ### 2. 1-Lipschitz Functions, Medians, and Variance Bound -/

section LipschitzVariance

variable {V : Type*} (G : SimpleGraph V)

/-- Every real-valued function `f` on a nonempty finite type `V` admits a median `m : ℝ` such that
at most `|V| / 2` vertices satisfy `m < f v` and at most `|V| / 2` vertices satisfy `f v < m`. -/
theorem exists_median [Fintype V] [Nonempty V] (f : V → ℝ) :
    ∃ m : ℝ,
      ((Set.ncard {v : V | m < f v} : ℝ) ≤ (Fintype.card V : ℝ) / 2) ∧
      ((Set.ncard {v : V | f v < m} : ℝ) ≤ (Fintype.card V : ℝ) / 2) := by
  classical
  let s : Finset ℝ := Finset.univ.image f
  have hs_ne : s.Nonempty := Finset.univ_nonempty.image f
  let A : Finset ℝ := s.filter fun x ↦
    ((Finset.univ.filter fun v ↦ f v < x).card : ℝ) ≤ (Fintype.card V : ℝ) / 2
  have hmin_mem : s.min' hs_ne ∈ A := by
    refine Finset.mem_filter.2 ⟨Finset.min'_mem s hs_ne, ?_⟩
    have hemp : (Finset.univ.filter fun v ↦ f v < s.min' hs_ne) = ∅ := by
      refine Finset.filter_eq_empty_iff.2 fun v _ ↦ not_lt.2 ?_
      exact Finset.min'_le s (f v) (Finset.mem_image_of_mem f (Finset.mem_univ v))
    rw [hemp, Finset.card_empty, Nat.cast_zero]
    positivity
  have hA_ne : A.Nonempty := ⟨s.min' hs_ne, hmin_mem⟩
  let m : ℝ := A.max' hA_ne
  have hm_mem : m ∈ A := Finset.max'_mem A hA_ne
  have hm_low_fin : ((Finset.univ.filter fun v ↦ f v < m).card : ℝ) ≤ (Fintype.card V : ℝ) / 2 :=
    (Finset.mem_filter.1 hm_mem).2
  have hm_high_fin :
      ((Finset.univ.filter fun v ↦ m < f v).card : ℝ) ≤ (Fintype.card V : ℝ) / 2 := by
    let B : Finset ℝ := s.filter fun x ↦ m < x
    by_cases hB : B.Nonempty
    · let m' : ℝ := B.min' hB
      have hm'_mem : m' ∈ B := Finset.min'_mem B hB
      have hm'_s : m' ∈ s := (Finset.mem_filter.1 hm'_mem).1
      have hm_lt_m' : m < m' := (Finset.mem_filter.1 hm'_mem).2
      have hm'_notA : m' ∉ A := fun h ↦ not_lt_of_ge (Finset.le_max' A m' h) hm_lt_m'
      have hm'_gt : (Fintype.card V : ℝ) / 2 <
          ((Finset.univ.filter fun v ↦ f v < m').card : ℝ) := by
        by_contra hle
        exact hm'_notA (Finset.mem_filter.2 ⟨hm'_s, not_lt.1 hle⟩)
      have hdisj : Disjoint (Finset.univ.filter fun v ↦ f v < m')
          (Finset.univ.filter fun v ↦ m < f v) := by
        refine Finset.disjoint_filter.2 fun v _ hlt hgt ↦ ?_
        have hfv_B : f v ∈ B := Finset.mem_filter.2
          ⟨Finset.mem_image_of_mem f (Finset.mem_univ v), hgt⟩
        exact not_lt_of_ge (Finset.min'_le B (f v) hfv_B) hlt
      have hcard_le : (Finset.univ.filter fun v ↦ f v < m').card +
          (Finset.univ.filter fun v ↦ m < f v).card ≤ Fintype.card V := by
        rw [← Finset.card_union_of_disjoint hdisj]
        exact Finset.card_le_univ _
      have hcard_leR : ((Finset.univ.filter fun v ↦ f v < m').card : ℝ) +
          ((Finset.univ.filter fun v ↦ m < f v).card : ℝ) ≤ (Fintype.card V : ℝ) := by
        exact_mod_cast hcard_le
      linarith
    · have hemp : (Finset.univ.filter fun v ↦ m < f v) = ∅ := by
        refine Finset.filter_eq_empty_iff.2 fun v _ hgt ↦ hB ⟨f v, Finset.mem_filter.2
          ⟨Finset.mem_image_of_mem f (Finset.mem_univ v), hgt⟩⟩
      rw [hemp, Finset.card_empty, Nat.cast_zero]
      positivity
  refine ⟨m, ?_, ?_⟩
  · have hEq : ({v : V | m < f v} : Set V) =
        ((Finset.univ.filter fun v ↦ m < f v : Finset V) : Set V) := by
      ext v; simp
    rw [hEq, Set.ncard_coe_finset]
    exact hm_high_fin
  · have hEq : ({v : V | f v < m} : Set V) =
        ((Finset.univ.filter fun v ↦ f v < m : Finset V) : Set V) := by
      ext v; simp
    rw [hEq, Set.ncard_coe_finset]
    exact hm_low_fin

private lemma upper_tail_bound [Fintype V] {ℓ : ℝ} (hℓ : 0 < ℓ)
    (hexp : G.HasVertexExpansion ℓ) {f : V → ℝ}
    (hf : ∀ x y, G.Adj x y → |f x - f y| ≤ 1) {m : ℝ}
    (hm : (Set.ncard {v : V | m < f v} : ℝ) ≤ (Fintype.card V : ℝ) / 2) :
    ∀ j : ℕ, ({v : V | m + (j : ℝ) < f v}.ncard : ℝ) ≤
      ((Fintype.card V : ℝ) / 2) * (ℓ / (ℓ + 1)) ^ j := by
  classical
  have hncard : ∀ c : ℝ, ({v : V | c < f v}.ncard : ℝ) =
      ((Finset.univ.filter fun v ↦ c < f v).card : ℝ) := fun c ↦ by
    have hEq : ({v : V | c < f v} : Set V) =
        ((Finset.univ.filter fun v ↦ c < f v : Finset V) : Set V) := by ext v; simp
    rw [hEq, Set.ncard_coe_finset]
  intro j
  rw [hncard]
  induction j with
  | zero =>
    simpa [hncard] using hm
  | succ j ih =>
    let Uj : Finset V := Finset.univ.filter fun v ↦ m + (j : ℝ) < f v
    let Uj1 : Finset V := Finset.univ.filter fun v ↦ m + ((j + 1 : ℕ) : ℝ) < f v
    have hstep : (Uj1.card : ℝ) ≤ (ℓ / (ℓ + 1)) * (Uj.card : ℝ) := by
      by_cases hne : Uj1.Nonempty
      · have hsub : Uj1 ⊆ Uj := by
          intro v hv
          simp only [Uj1, Uj, Finset.mem_filter, Finset.mem_univ, true_and, Nat.cast_add,
            Nat.cast_one] at hv ⊢
          linarith
        have hsub0 : Uj1 ⊆ Finset.univ.filter fun v ↦ m < f v := by
          intro v hv
          simp only [Uj1, Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
          have hj : (0 : ℝ) ≤ ((j + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
          linarith
        have hle_half : (Uj1.card : ℝ) ≤ (Fintype.card V : ℝ) / 2 :=
          (Nat.cast_le.2 (Finset.card_le_card hsub0)).trans (by rwa [hncard] at hm)
        have hnbr : G.externalNeighborFinset Uj1 ⊆ Uj \ Uj1 := by
          refine G.externalNeighborFinset_subset_sdiff fun u hu v huv ↦ ?_
          simp only [Uj1, Uj, Finset.mem_filter, Finset.mem_univ, true_and, Nat.cast_add,
            Nat.cast_one] at hu ⊢
          have habs := abs_le.1 (hf u v huv)
          linarith
        have hunion : Uj1 ∪ G.externalNeighborFinset Uj1 ⊆ Uj :=
          Finset.union_subset hsub (hnbr.trans Finset.sdiff_subset)
        have hcard_union : (Uj1.card : ℝ) + ((G.externalNeighborFinset Uj1).card : ℝ) ≤
            (Uj.card : ℝ) := by
          have hc : Uj1.card + (G.externalNeighborFinset Uj1).card ≤ Uj.card := by
            rw [← G.card_union_externalNeighborFinset Uj1]
            exact Finset.card_le_card hunion
          exact_mod_cast hc
        have hexp' : (Uj1.card : ℝ) / ℓ < ((G.externalNeighborFinset Uj1).card : ℝ) :=
          hexp Uj1 hne hle_half
        have hℓ1 : 0 < ℓ + 1 := by linarith
        have h1 : (Uj1.card : ℝ) + (Uj1.card : ℝ) / ℓ ≤ (Uj.card : ℝ) := by linarith
        have hmul : (Uj1.card : ℝ) * (ℓ + 1) ≤ (Uj.card : ℝ) * ℓ := by
          have h2 : ((Uj1.card : ℝ) + (Uj1.card : ℝ) / ℓ) * ℓ ≤ (Uj.card : ℝ) * ℓ :=
            mul_le_mul_of_nonneg_right h1 hℓ.le
          have h3 : ((Uj1.card : ℝ) + (Uj1.card : ℝ) / ℓ) * ℓ = (Uj1.card : ℝ) * (ℓ + 1) := by
            field_simp [hℓ.ne']
          linarith
        rw [div_mul_eq_mul_div, le_div_iff₀ hℓ1]
        linarith
      · rw [Finset.not_nonempty_iff_eq_empty.1 hne, Finset.card_empty, Nat.cast_zero]
        positivity
    calc (Uj1.card : ℝ) ≤ (ℓ / (ℓ + 1)) * (Uj.card : ℝ) := hstep
      _ ≤ (ℓ / (ℓ + 1)) * (((Fintype.card V : ℝ) / 2) * (ℓ / (ℓ + 1)) ^ j) := by
          gcongr
      _ = ((Fintype.card V : ℝ) / 2) * (ℓ / (ℓ + 1)) ^ (j + 1) := by
          rw [pow_succ']
          ring

private lemma sum_sq_sub_median_le [Fintype V] {ℓ : ℝ} (hℓ : 1 ≤ ℓ)
    (hexp : G.HasVertexExpansion ℓ) {f : V → ℝ}
    (hf : ∀ x y, G.Adj x y → |f x - f y| ≤ 1) :
    ∃ m : ℝ, ∑ v : V, (f v - m) ^ 2 ≤ 6 * (Fintype.card V : ℝ) * ℓ ^ 2 := by
  classical
  by_cases hne : Nonempty V
  · obtain ⟨m, hm_high, hm_low⟩ := exists_median f
    have hℓpos : 0 < ℓ := by linarith
    have hℓ1pos : 0 < ℓ + 1 := by linarith
    have hupper := G.upper_tail_bound hℓpos hexp hf hm_high
    have hneg_lip : ∀ x y, G.Adj x y → |(-f x) - (-f y)| ≤ 1 := fun x y hxy ↦ by
      have : (-f x) - (-f y) = -(f x - f y) := by ring
      rw [this, abs_neg]
      exact hf x y hxy
    have hneg_med : ({v : V | -m < -f v}.ncard : ℝ) ≤ (Fintype.card V : ℝ) / 2 := by
      have hset : ({v : V | -m < -f v} : Set V) = {v : V | f v < m} := by
        ext v; simp [neg_lt_neg_iff]
      rwa [hset]
    have hlower_raw := G.upper_tail_bound hℓpos hexp hneg_lip hneg_med
    have htail : ∀ j : ℕ, ((Finset.univ.filter fun v ↦ (j : ℝ) < |f v - m|).card : ℝ) ≤
        (Fintype.card V : ℝ) * (ℓ / (ℓ + 1)) ^ j := by
      intro j
      have hsub : (Finset.univ.filter fun v ↦ (j : ℝ) < |f v - m|) ⊆
          (Finset.univ.filter fun v ↦ m + (j : ℝ) < f v) ∪
            (Finset.univ.filter fun v ↦ -m + (j : ℝ) < -f v) := by
        intro v hv
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union] at hv ⊢
        rcases lt_abs.1 hv with h1 | h2
        · exact Or.inl (by linarith)
        · exact Or.inr (by linarith)
      have hcard : ((Finset.univ.filter fun v ↦ (j : ℝ) < |f v - m|).card : ℝ) ≤
          ((Finset.univ.filter fun v ↦ m + (j : ℝ) < f v).card : ℝ) +
            ((Finset.univ.filter fun v ↦ -m + (j : ℝ) < -f v).card : ℝ) := by
        have hc : (Finset.univ.filter fun v ↦ (j : ℝ) < |f v - m|).card ≤
            (Finset.univ.filter fun v ↦ m + (j : ℝ) < f v).card +
              (Finset.univ.filter fun v ↦ -m + (j : ℝ) < -f v).card :=
          (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
        exact_mod_cast hc
      have hu_eq : ({v : V | m + (j : ℝ) < f v}.ncard : ℝ) =
          ((Finset.univ.filter fun v ↦ m + (j : ℝ) < f v).card : ℝ) := by
        have hEq : ({v : V | m + (j : ℝ) < f v} : Set V) =
            ((Finset.univ.filter fun v ↦ m + (j : ℝ) < f v : Finset V) : Set V) := by ext v; simp
        rw [hEq, Set.ncard_coe_finset]
      have hl_eq : ({v : V | -m + (j : ℝ) < -f v}.ncard : ℝ) =
          ((Finset.univ.filter fun v ↦ -m + (j : ℝ) < -f v).card : ℝ) := by
        have hEq : ({v : V | -m + (j : ℝ) < -f v} : Set V) =
            ((Finset.univ.filter fun v ↦ -m + (j : ℝ) < -f v : Finset V) : Set V) := by ext v; simp
        rw [hEq, Set.ncard_coe_finset]
      linarith [hu_eq ▸ hupper j, hl_eq ▸ hlower_raw j]
    let r : V → ℕ := fun v ↦ Nat.ceil |f v - m|
    let M : ℕ := Finset.univ.sup r
    have hr_le : ∀ v : V, r v ≤ M := fun v ↦ Finset.le_sup (Finset.mem_univ v)
    have hsq_id : ∀ n : ℕ, ((n : ℝ) ^ 2) = ∑ j ∈ Finset.range n, (2 * (j : ℝ) + 1) := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        rw [Finset.sum_range_succ, ← ih]
        push_cast
        ring
    have hr_lt_iff : ∀ (v : V) (j : ℕ), j < r v ↔ (j : ℝ) < |f v - m| := fun v j ↦ by
      simp only [r, Nat.lt_ceil]
    have hsum_sq_le_r : ∑ v : V, (f v - m) ^ 2 ≤ ∑ v : V, (r v : ℝ) ^ 2 := by
      refine Finset.sum_le_sum fun v _ ↦ ?_
      have habs : |f v - m| ≤ (r v : ℝ) := Nat.le_ceil |f v - m|
      calc (f v - m) ^ 2 = |f v - m| ^ 2 := (sq_abs _).symm
        _ ≤ (r v : ℝ) ^ 2 := by gcongr
    have hdouble : ∑ v : V, (r v : ℝ) ^ 2 =
        ∑ j ∈ Finset.range M,
          (2 * (j : ℝ) + 1) * ((Finset.univ.filter fun v ↦ (j : ℝ) < |f v - m|).card : ℝ) := by
      calc ∑ v : V, (r v : ℝ) ^ 2
          = ∑ v : V, ∑ j ∈ Finset.range (r v), (2 * (j : ℝ) + 1) :=
            Finset.sum_congr rfl fun v _ ↦ hsq_id (r v)
        _ = ∑ v : V, ∑ j ∈ Finset.range M,
              if (j : ℝ) < |f v - m| then (2 * (j : ℝ) + 1) else 0 := by
            refine Finset.sum_congr rfl fun v _ ↦ ?_
            rw [← Finset.sum_filter]
            refine Finset.sum_congr ?_ fun _ _ ↦ rfl
            ext j
            simp only [Finset.mem_range, Finset.mem_filter]
            exact ⟨fun hj ↦ ⟨lt_of_lt_of_le hj (hr_le v), (hr_lt_iff v j).1 hj⟩,
              fun h ↦ (hr_lt_iff v j).2 h.2⟩
        _ = ∑ j ∈ Finset.range M, ∑ v : V,
              if (j : ℝ) < |f v - m| then (2 * (j : ℝ) + 1) else 0 := Finset.sum_comm
        _ = ∑ j ∈ Finset.range M,
              (2 * (j : ℝ) + 1) * ((Finset.univ.filter fun v ↦ (j : ℝ) < |f v - m|).card : ℝ) := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
    let t : ℝ := ℓ / (ℓ + 1)
    have ht_nonneg : 0 ≤ t := by positivity
    have ht_lt_one : t < 1 := (div_lt_one hℓ1pos).2 (by linarith)
    have ht_abs : ‖t‖ < 1 := by rwa [Real.norm_eq_abs, abs_of_nonneg ht_nonneg]
    have hsum1 : HasSum (fun j : ℕ ↦ t ^ j) (1 - t)⁻¹ :=
      hasSum_geometric_of_lt_one ht_nonneg ht_lt_one
    have hsum2 : HasSum (fun j : ℕ ↦ (j : ℝ) * t ^ j) (t / (1 - t) ^ 2) :=
      hasSum_coe_mul_geometric_of_norm_lt_one ht_abs
    have hsum_comb : HasSum (fun j : ℕ ↦ (2 * (j : ℝ) + 1) * t ^ j)
        (2 * (t / (1 - t) ^ 2) + (1 - t)⁻¹) := by
      have h2 := hsum2.mul_left 2
      have hadd := h2.add hsum1
      convert hadd using 1 <;> try rfl
      ext j
      ring
    have hfin_le : ∑ j ∈ Finset.range M, (2 * (j : ℝ) + 1) * t ^ j ≤
        2 * (t / (1 - t) ^ 2) + (1 - t)⁻¹ :=
      sum_le_hasSum (Finset.range M) (fun j _ ↦ by positivity) hsum_comb
    have h1mt : 1 - t = 1 / (ℓ + 1) := by
      dsimp only [t]
      field_simp [hℓ1pos.ne']
      ring
    have hval : 2 * (t / (1 - t) ^ 2) + (1 - t)⁻¹ = (2 * ℓ + 1) * (ℓ + 1) := by
      rw [h1mt]
      dsimp only [t]
      field_simp [hℓ1pos.ne']
    have hpoly : (2 * ℓ + 1) * (ℓ + 1) ≤ 6 * ℓ ^ 2 := by nlinarith
    refine ⟨m, ?_⟩
    calc ∑ v : V, (f v - m) ^ 2
        ≤ ∑ v : V, (r v : ℝ) ^ 2 := hsum_sq_le_r
      _ = ∑ j ∈ Finset.range M,
            (2 * (j : ℝ) + 1) * ((Finset.univ.filter fun v ↦ (j : ℝ) < |f v - m|).card : ℝ) :=
          hdouble
      _ ≤ ∑ j ∈ Finset.range M,
            (2 * (j : ℝ) + 1) * ((Fintype.card V : ℝ) * t ^ j) := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          exact mul_le_mul_of_nonneg_left (htail j) (by positivity)
      _ = (Fintype.card V : ℝ) * ∑ j ∈ Finset.range M, (2 * (j : ℝ) + 1) * t ^ j := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ by ring
      _ ≤ (Fintype.card V : ℝ) * (2 * (t / (1 - t) ^ 2) + (1 - t)⁻¹) := by
          gcongr
      _ = (Fintype.card V : ℝ) * ((2 * ℓ + 1) * (ℓ + 1)) := by rw [hval]
      _ ≤ (Fintype.card V : ℝ) * (6 * ℓ ^ 2) := by gcongr
      _ = 6 * (Fintype.card V : ℝ) * ℓ ^ 2 := by ring
  · rw [not_nonempty_iff] at hne
    exact ⟨0, by simp⟩

/-- **1-Lipschitz variance bound under vertex expansion.** If `G` is a finite graph with
`G.HasVertexExpansion ℓ` (`1 ≤ ℓ`) and `f : V → ℝ` is `1`-Lipschitz along edges with zero sum,
then `∑ v, (f v) ^ 2 ≤ 6 * |V| * ℓ ^ 2`. -/
theorem sum_sq_le_of_hasVertexExpansion [Fintype V] {ℓ : ℝ} (hℓ : 1 ≤ ℓ)
    (hexp : G.HasVertexExpansion ℓ) {f : V → ℝ}
    (hf : ∀ x y, G.Adj x y → |f x - f y| ≤ 1) (hsum : ∑ v, f v = 0) :
    ∑ v, (f v) ^ 2 ≤ 6 * (Fintype.card V : ℝ) * ℓ ^ 2 := by
  obtain ⟨m, hm⟩ := G.sum_sq_sub_median_le hℓ hexp hf
  have hexpand : ∑ v : V, (f v - m) ^ 2 = ∑ v : V, (f v) ^ 2 + (Fintype.card V : ℝ) * m ^ 2 := by
    have hterm : ∀ v : V, (f v - m) ^ 2 = (f v) ^ 2 - 2 * m * f v + m ^ 2 := fun v ↦ by ring
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hsum,
      mul_zero, sub_zero, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hnonneg : 0 ≤ (Fintype.card V : ℝ) * m ^ 2 := by positivity
  linarith

/-- **Centered 1-Lipschitz variance bound under vertex expansion.** For any edge-`1`-Lipschitz
function `f : V → ℝ` on a finite graph `G` with `G.HasVertexExpansion ℓ` (`1 ≤ ℓ`), subtracting
the mean `μ = (∑ y, f y) / |V|` satisfies `∑ v, (f v - μ) ^ 2 ≤ 6 * |V| * ℓ ^ 2`. -/
theorem sum_sub_mean_sq_le_of_hasVertexExpansion [Fintype V] {ℓ : ℝ} (hℓ : 1 ≤ ℓ)
    (hexp : G.HasVertexExpansion ℓ) {f : V → ℝ}
    (hf : ∀ x y, G.Adj x y → |f x - f y| ≤ 1) :
    ∑ v, (f v - (∑ y, f y) / (Fintype.card V : ℝ)) ^ 2 ≤ 6 * (Fintype.card V : ℝ) * ℓ ^ 2 := by
  by_cases hne : Nonempty V
  · let μ : ℝ := (∑ y, f y) / (Fintype.card V : ℝ)
    let g : V → ℝ := fun v ↦ f v - μ
    have hg_lip : ∀ x y, G.Adj x y → |g x - g y| ≤ 1 := fun x y hxy ↦ by
      have : g x - g y = f x - f y := by dsimp only [g]; ring
      rw [this]
      exact hf x y hxy
    have hcard_ne : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
    have hg_sum : ∑ v, g v = 0 := by
      simp only [g, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, μ]
      field_simp [hcard_ne]
      ring
    exact G.sum_sq_le_of_hasVertexExpansion hℓ hexp hg_lip hg_sum
  · rw [not_nonempty_iff] at hne
    simp

end LipschitzVariance

end SimpleGraph
end
end Unit330
section Unit331
-- ryo.GraphFiniteTransport433
/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the PaperLib LICENSE.
Adapted to the ryo finite transport bridge for Lean 4.33.1.
-/

/-! Graph-distance specialization of finite transport duality. -/
namespace ryo.GraphFiniteTransport433
open scoped BigOperators
open ryo.FiniteTransport433

variable {V : Type*} [Fintype V] (G : SimpleGraph V)

/-- A universal upper bound on edge-Lipschitz functionals bounds the cheapest
shortest-path transport plan. -/
theorem exists_transport_cost_le_of_lipschitz_bound [Nonempty V]
    (hconn : G.Connected) {a b : V → ℝ}
    (ha : IsWeightVec a) (hb : IsWeightVec b) (B : ℝ)
    (hbound : ∀ f : V → ℝ, (∀ x y, G.Adj x y → |f x - f y| ≤ 1) →
      (∑ x, f x * (a x - b x)) ≤ B) :
    ∃ P : V → V → ℝ, IsDiscreteCoupling a b P ∧
      (∀ Q : V → V → ℝ, IsDiscreteCoupling a b Q →
        (∑ q : V × V, (G.dist q.1 q.2 : ℝ) * P q.1 q.2) ≤
        ∑ q : V × V, (G.dist q.1 q.2 : ℝ) * Q q.1 q.2) ∧
      (∑ q : V × V, (G.dist q.1 q.2 : ℝ) * P q.1 q.2) ≤ B := by
  apply optimal_cost_le_of_dual_bound ha hb (fun q => (G.dist q.1 q.2 : ℝ)) B
  intro φ ψ hfeas
  have hne : (Finset.univ : Finset V).Nonempty := Finset.univ_nonempty
  let f : V → ℝ := fun x => Finset.univ.inf' hne fun y => (G.dist x y : ℝ) - ψ y
  have hf_lip : ∀ x y, G.Adj x y → |f x - f y| ≤ 1 := by
    have hsub : ∀ p q : V, G.Adj p q → f p - f q ≤ 1 := by
      intro p q hpq
      rw [sub_le_iff_le_add]
      obtain ⟨y₀, _, hy₀⟩ := Finset.exists_mem_eq_inf' hne
        (fun y : V => (G.dist q y : ℝ) - ψ y)
      dsimp only [f]
      rw [hy₀]
      refine (Finset.inf'_le (fun y : V => (G.dist p y : ℝ) - ψ y)
        (Finset.mem_univ y₀)).trans ?_
      have htri : G.dist p y₀ ≤ G.dist p q + G.dist q y₀ := hconn.dist_triangle
      rw [SimpleGraph.dist_eq_one_iff_adj.mpr hpq] at htri
      have htriR : (G.dist p y₀ : ℝ) ≤ 1 + (G.dist q y₀ : ℝ) := by exact_mod_cast htri
      linarith
    intro x y hxy
    exact abs_le.mpr ⟨by linarith [hsub y x hxy.symm], hsub x y hxy⟩
  have hφ_le : ∀ x : V, φ x ≤ f x := by
    intro x
    exact Finset.le_inf' hne _ fun y _ => by linarith [hfeas x y]
  have hf_le_negψ : ∀ y : V, f y ≤ -ψ y := by
    intro y
    have hle := Finset.inf'_le
      (fun z : V => (G.dist y z : ℝ) - ψ z) (Finset.mem_univ y)
    simpa only [SimpleGraph.dist_self, Nat.cast_zero, zero_sub] using hle
  have h1 : (∑ x, a x * φ x) ≤ ∑ x, f x * a x := by
    apply Finset.sum_le_sum
    intro x _
    rw [mul_comm (f x)]
    exact mul_le_mul_of_nonneg_left (hφ_le x) (ha.1 x)
  have h2 : (∑ y, b y * ψ y) ≤ -(∑ y, f y * b y) := by
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_le_sum
    intro y _
    rw [mul_comm (f y), ← mul_neg]
    exact mul_le_mul_of_nonneg_left (by linarith [hf_le_negψ y]) (hb.1 y)
  have hsplit : (∑ x, f x * (a x - b x)) =
      (∑ x, f x * a x) - ∑ y, f y * b y := by
    simp only [mul_sub, Finset.sum_sub_distrib]
  linarith [hbound f hf_lip]

/-- The exact Cauchy–Schwarz form used by the balanced-separator hitting-set proof. -/
theorem exists_transport_cost_le_of_lipschitz_variance [Nonempty V]
    (hconn : G.Connected) {a b : V → ℝ}
    (ha : IsWeightVec a) (hb : IsWeightVec b) {ℓ : ℝ} (hℓ : 1 ≤ ℓ)
    (hvar : ∀ f : V → ℝ, (∀ x y, G.Adj x y → |f x - f y| ≤ 1) →
      (∑ x, (f x - (∑ y, f y) / (Fintype.card V : ℝ)) ^ 2) ≤
        6 * (Fintype.card V : ℝ) * ℓ ^ 2) :
    ∃ P : V → V → ℝ, IsDiscreteCoupling a b P ∧
      (∀ Q : V → V → ℝ, IsDiscreteCoupling a b Q →
        (∑ q : V × V, (G.dist q.1 q.2 : ℝ) * P q.1 q.2) ≤
        ∑ q : V × V, (G.dist q.1 q.2 : ℝ) * Q q.1 q.2) ∧
      (∑ q : V × V, (G.dist q.1 q.2 : ℝ) * P q.1 q.2) ≤
        Real.sqrt (6 * (Fintype.card V : ℝ)) * ℓ *
          Real.sqrt (∑ x, (a x - b x) ^ 2) := by
  apply exists_transport_cost_le_of_lipschitz_bound G hconn ha hb _
  intro f hf_lip
  let μ : ℝ := (∑ y, f y) / (Fintype.card V : ℝ)
  have hdiff_sum : ∑ x, (a x - b x) = 0 := by
    rw [Finset.sum_sub_distrib, ha.2, hb.2, sub_self]
  have hshift : ∑ x, f x * (a x - b x) = ∑ x, (f x - μ) * (a x - b x) := by
    have hterm : ∀ x, (f x - μ) * (a x - b x) =
        f x * (a x - b x) - μ * (a x - b x) := fun x => by ring
    simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum, hdiff_sum,
      mul_zero, sub_zero]
  rw [hshift]
  have hcs : (∑ x, (f x - μ) * (a x - b x)) ^ 2 ≤
      (∑ x, (f x - μ) ^ 2) * (∑ x, (a x - b x) ^ 2) :=
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun x => f x - μ)
      (fun x => a x - b x)
  have hvariance : ∑ x, (f x - μ) ^ 2 ≤
      6 * (Fintype.card V : ℝ) * ℓ ^ 2 := hvar f hf_lip
  have hsq_nonneg : 0 ≤ ∑ x, (a x - b x) ^ 2 :=
    Finset.sum_nonneg fun x _ => sq_nonneg _
  have hprod : (∑ x, (f x - μ) * (a x - b x)) ^ 2 ≤
      (Real.sqrt (6 * (Fintype.card V : ℝ)) * ℓ *
        Real.sqrt (∑ x, (a x - b x) ^ 2)) ^ 2 := by
    calc
      _ ≤ (∑ x, (f x - μ) ^ 2) * (∑ x, (a x - b x) ^ 2) := hcs
      _ ≤ (6 * (Fintype.card V : ℝ) * ℓ ^ 2) *
          (∑ x, (a x - b x) ^ 2) := mul_le_mul_of_nonneg_right hvariance hsq_nonneg
      _ = _ := by
        rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt hsq_nonneg]
  have hrhs_nonneg : 0 ≤ Real.sqrt (6 * (Fintype.card V : ℝ)) * ℓ *
      Real.sqrt (∑ x, (a x - b x) ^ 2) := by positivity
  exact (le_abs_self _).trans (abs_le_of_sq_le_sq hprod hrhs_nonneg)

end ryo.GraphFiniteTransport433
end Unit331
section Unit332
-- ryo.GraphExpansionTransport433
/-! Transport bound under vertex expansion, for the balanced-separator hitting set. -/
namespace ryo.GraphExpansionTransport433
open scoped BigOperators
open ryo.FiniteTransport433

variable {V : Type*} [Fintype V] (G : SimpleGraph V)

/-- Exact coupling form of the PaperLib graph transport expansion bound. -/
theorem exists_transport_cost_le_of_hasVertexExpansion [Nonempty V]
    (hconn : G.Connected) {ℓ : ℝ} (hℓ : 1 ≤ ℓ)
    (hexp : G.HasVertexExpansion ℓ) {a b : V → ℝ}
    (ha : IsWeightVec a) (hb : IsWeightVec b) :
    ∃ P : V → V → ℝ, IsDiscreteCoupling a b P ∧
      (∀ Q : V → V → ℝ, IsDiscreteCoupling a b Q →
        (∑ q : V × V, (G.dist q.1 q.2 : ℝ) * P q.1 q.2) ≤
        ∑ q : V × V, (G.dist q.1 q.2 : ℝ) * Q q.1 q.2) ∧
      (∑ q : V × V, (G.dist q.1 q.2 : ℝ) * P q.1 q.2) ≤
        Real.sqrt (6 * (Fintype.card V : ℝ)) * ℓ *
          Real.sqrt (∑ x, (a x - b x) ^ 2) := by
  apply GraphFiniteTransport433.exists_transport_cost_le_of_lipschitz_variance
    G hconn ha hb hℓ
  intro f hf
  exact G.sum_sub_mean_sq_le_of_hasVertexExpansion hℓ hexp hf

end ryo.GraphExpansionTransport433
end Unit332
section Unit333
-- ryo.GraphTransportCompat433
/-
Adapted from formal-papers/PaperLib/Combinatorics/SimpleGraph/GraphTransport.lean.
Copyright (c) the formal-papers contributors.
Released under Apache 2.0; see formal-papers/LICENSE.
Lean 4.33.1 dependency-minimal interface by the ryo formalization project.
-/

namespace SimpleGraph
open scoped BigOperators
variable {V : Type*} [Fintype V] (G : SimpleGraph V)

noncomputable def graphTransportDist (a b : V → ℝ) : ℝ :=
  sInf {r : ℝ | ∃ P : V → V → ℝ, MeasureTheory.IsDiscreteCoupling a b P ∧
    r = ∑ x, ∑ y, (G.dist x y : ℝ) * P x y}

theorem graphTransportDist_def (a b : V → ℝ) :
    G.graphTransportDist a b =
      sInf {r : ℝ | ∃ P : V → V → ℝ, MeasureTheory.IsDiscreteCoupling a b P ∧
        r = ∑ x, ∑ y, (G.dist x y : ℝ) * P x y} := rfl

theorem exists_isDiscreteCoupling_graphTransportDist_eq {a b : V → ℝ}
    (ha : MeasureTheory.IsWeightVec a) (hb : MeasureTheory.IsWeightVec b) :
    ∃ P : V → V → ℝ, MeasureTheory.IsDiscreteCoupling a b P ∧
      ∑ x, ∑ y, (G.dist x y : ℝ) * P x y = G.graphTransportDist a b := by
  obtain ⟨P,hP,hmin⟩ := ryo.FiniteTransport433.exists_optimal_coupling ha hb
    (fun q : V × V => (G.dist q.1 q.2 : ℝ))
  have hleast : IsLeast {r : ℝ | ∃ Q : V → V → ℝ,
      MeasureTheory.IsDiscreteCoupling a b Q ∧
      r = ∑ x, ∑ y, (G.dist x y : ℝ) * Q x y}
      (∑ x, ∑ y, (G.dist x y : ℝ) * P x y) := by
    refine ⟨⟨P,hP,rfl⟩,?_⟩
    rintro r ⟨Q,hQ,rfl⟩
    simpa only [Fintype.sum_prod_type] using hmin Q hQ
  refine ⟨P,hP,?_⟩
  rw [graphTransportDist_def, hleast.csInf_eq]

theorem graphTransportDist_le_of_hasVertexExpansion [Nonempty V]
    (hconn : G.Connected) {ℓ : ℝ} (hℓ : 1 ≤ ℓ)
    (hexp : G.HasVertexExpansion ℓ) {a b : V → ℝ}
    (ha : MeasureTheory.IsWeightVec a) (hb : MeasureTheory.IsWeightVec b) :
    G.graphTransportDist a b ≤
      Real.sqrt (6 * (Fintype.card V : ℝ)) * ℓ *
        Real.sqrt (∑ x, (a x - b x) ^ 2) := by
  obtain ⟨P,hP,_,hbound⟩ :=
    ryo.GraphExpansionTransport433.exists_transport_cost_le_of_hasVertexExpansion
      G hconn hℓ hexp ha hb
  rw [graphTransportDist_def]
  have hbelow : BddBelow {r : ℝ | ∃ Q : V → V → ℝ,
      MeasureTheory.IsDiscreteCoupling a b Q ∧
      r = ∑ x, ∑ y, (G.dist x y : ℝ) * Q x y} := by
    refine ⟨0, ?_⟩
    rintro r ⟨Q,hQ,rfl⟩
    exact Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ =>
      mul_nonneg (Nat.cast_nonneg _) (hQ.nonneg x y)
  have hle := csInf_le hbelow ⟨P,hP,rfl⟩
  have hbound' : (∑ x, ∑ y, (G.dist x y : ℝ) * P x y) ≤
      Real.sqrt (6 * (Fintype.card V : ℝ)) * ℓ *
        Real.sqrt (∑ x, (a x - b x) ^ 2) := by
    simpa only [Fintype.sum_prod_type] using hbound
  exact hle.trans hbound'

end SimpleGraph
end Unit333
section Unit334
-- PaperLib.Combinatorics.SimpleGraph.BalancedSeparator.HittingSet
/- Adapted from formal-papers PaperLib HittingSet. Copyright (c) 2026 The PaperLib contributors.
Released under Apache 2.0; see formal-papers/LICENSE. -/

/-!
# Connected hitting sets via graph transport and layered flows

This Lean 4.33.1 adaptation proves the connected hitting-set dichotomy required by the
Alon–Seymour–Thomas separator construction. Upstream non-vacuity examples are omitted.
-/

section

open scoped BigOperators

namespace SimpleGraph

/-! ### 1. Uniform Target Weight Vectors -/

section TargetWeights

variable {V : Type*}

/-- The uniform weight vector supported on a subset `A` of `V`, assigning weight `1 / |A|` to
vertices in `A` and `0` outside `A`. -/
noncomputable def uniformSetWeight (A : Set V) (x : V) : ℝ :=
  @ite ℝ (x ∈ A) (Classical.propDecidable _) (1 / (A.ncard : ℝ)) 0

/-- Definitional equation for `SimpleGraph.uniformSetWeight`. -/
theorem uniformSetWeight_def (A : Set V) (x : V) :
    uniformSetWeight A x = @ite ℝ (x ∈ A) (Classical.propDecidable _) (1 / (A.ncard : ℝ)) 0 :=
  rfl

@[simp, grind =]
theorem uniformSetWeight_of_mem {A : Set V} {x : V} (hx : x ∈ A) :
    uniformSetWeight A x = 1 / (A.ncard : ℝ) := by
  simp only [uniformSetWeight_def, hx, ↓reduceIte]

@[simp, grind =]
theorem uniformSetWeight_of_notMem {A : Set V} {x : V} (hx : x ∉ A) :
    uniformSetWeight A x = 0 := by
  simp only [uniformSetWeight_def, hx, ↓reduceIte]

/-- Nonnegativity of `SimpleGraph.uniformSetWeight`. -/
theorem uniformSetWeight_nonneg (A : Set V) (x : V) : 0 ≤ uniformSetWeight A x := by
  rw [uniformSetWeight_def]
  split_ifs <;> positivity

@[simp, grind =]
theorem uniformSetWeight_pos_iff [Finite V] {A : Set V} {x : V} :
    0 < uniformSetWeight A x ↔ x ∈ A := by
  by_cases hx : x ∈ A
  · rw [uniformSetWeight_of_mem hx]
    have hpos : 0 < A.ncard := (Set.ncard_pos (Set.toFinite A)).2 ⟨x, hx⟩
    exact ⟨fun _ ↦ hx, fun _ ↦ by positivity⟩
  · rw [uniformSetWeight_of_notMem hx]
    simp [hx]

/-- The uniform weight vector on any nonempty subset of a finite type is a weight vector. -/
theorem isWeightVec_uniformSetWeight [Fintype V] {A : Set V} (hA : A.Nonempty) :
    MeasureTheory.IsWeightVec (uniformSetWeight A) := by
  classical
  rw [MeasureTheory.isWeightVec_iff]
  refine ⟨uniformSetWeight_nonneg A, ?_⟩
  have hpos : (0 : ℝ) < (A.ncard : ℝ) := Nat.cast_pos.2 ((Set.ncard_pos (Set.toFinite A)).2 hA)
  have hcard : (Finset.univ.filter fun x : V ↦ x ∈ A).card = A.ncard := by
    rw [← Set.ncard_coe_finset]; congr 1; ext x; simp
  calc ∑ x : V, uniformSetWeight A x
      = ∑ x : V, if x ∈ A then (1 / (A.ncard : ℝ)) else 0 :=
        Finset.sum_congr rfl fun x _ ↦ by by_cases hx : x ∈ A <;> simp [hx]
    _ = ((Finset.univ.filter fun x : V ↦ x ∈ A).card : ℝ) * (1 / (A.ncard : ℝ)) := by
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    _ = 1 := by rw [hcard]; field_simp [hpos.ne']

/-- The sum of squares of `SimpleGraph.uniformSetWeight A` over `V` equals `1 / |A|` when `A`
is nonempty. -/
theorem sum_uniformSetWeight_sq [Fintype V] {A : Set V} (hA : A.Nonempty) :
    ∑ x : V, (uniformSetWeight A x) ^ 2 = 1 / (A.ncard : ℝ) := by
  classical
  have hpos : (0 : ℝ) < (A.ncard : ℝ) := Nat.cast_pos.2 ((Set.ncard_pos (Set.toFinite A)).2 hA)
  have hcard : (Finset.univ.filter fun x : V ↦ x ∈ A).card = A.ncard := by
    rw [← Set.ncard_coe_finset]; congr 1; ext x; simp
  calc ∑ x : V, (uniformSetWeight A x) ^ 2
      = ∑ x : V, if x ∈ A then (1 / (A.ncard : ℝ)) ^ 2 else 0 :=
        Finset.sum_congr rfl fun x _ ↦ by by_cases hx : x ∈ A <;> simp [hx]
    _ = ((Finset.univ.filter fun x : V ↦ x ∈ A).card : ℝ) * (1 / (A.ncard : ℝ)) ^ 2 := by
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    _ = 1 / (A.ncard : ℝ) := by rw [hcard]; field_simp [hpos.ne']

/-- The average `a_S(x) = (∑ i ∈ S, uniformSetWeight (A i) x) / |S|` of the uniform target
weight vectors over a finset `S` of indices in `Fin h`. -/
noncomputable def subsetAvgWeight {h : ℕ} (A : Fin h → Set V) (S : Finset (Fin h)) (x : V) : ℝ :=
  (∑ i ∈ S, uniformSetWeight (A i) x) / (S.card : ℝ)

/-- Definitional equation for `SimpleGraph.subsetAvgWeight`. -/
theorem subsetAvgWeight_def {h : ℕ} (A : Fin h → Set V) (S : Finset (Fin h)) (x : V) :
    subsetAvgWeight A S x = (∑ i ∈ S, uniformSetWeight (A i) x) / (S.card : ℝ) :=
  rfl

/-- Nonnegativity of `SimpleGraph.subsetAvgWeight`. -/
theorem subsetAvgWeight_nonneg {h : ℕ} (A : Fin h → Set V) (S : Finset (Fin h)) (x : V) :
    0 ≤ subsetAvgWeight A S x :=
  div_nonneg (Finset.sum_nonneg fun i _ ↦ uniformSetWeight_nonneg (A i) x) (Nat.cast_nonneg _)

@[simp, grind =]
theorem subsetAvgWeight_singleton {h : ℕ} (A : Fin h → Set V) (i : Fin h) (x : V) :
    subsetAvgWeight A {i} x = uniformSetWeight (A i) x := by
  simp [subsetAvgWeight_def]

/-- The subset average `SimpleGraph.subsetAvgWeight A S` is a weight vector whenever `S` is
nonempty and every `A i` for `i ∈ S` is nonempty. -/
theorem isWeightVec_subsetAvgWeight [Fintype V] {h : ℕ} {A : Fin h → Set V} {S : Finset (Fin h)}
    (hS : S.Nonempty) (hA : ∀ i ∈ S, (A i).Nonempty) :
    MeasureTheory.IsWeightVec (subsetAvgWeight A S) := by
  rw [MeasureTheory.isWeightVec_iff]
  refine ⟨subsetAvgWeight_nonneg A S, ?_⟩
  have hSpos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.2 (Finset.card_pos.2 hS)
  calc ∑ x : V, subsetAvgWeight A S x
      = (∑ i ∈ S, ∑ x : V, uniformSetWeight (A i) x) / (S.card : ℝ) := by
        simp only [subsetAvgWeight_def, Finset.sum_div]; rw [Finset.sum_comm]
    _ = (∑ _i ∈ S, (1 : ℝ)) / (S.card : ℝ) := by
        congr 1; exact Finset.sum_congr rfl fun i hi ↦
          (isWeightVec_uniformSetWeight (hA i hi)).sum_eq_one
    _ = 1 := by simp [hSpos.ne']

end TargetWeights

/-! ### 2. Average Shortest-Path Transport Bound -/

section AverageTransport

private lemma card_filter_card_eq (h q : ℕ) :
    ((Finset.univ : Finset (Finset (Fin h))).filter fun S ↦ S.card = q).card = Nat.choose h q := by
  have heq : ((Finset.univ : Finset (Finset (Fin h))).filter fun S ↦ S.card = q) =
      Finset.powersetCard q (Finset.univ : Finset (Fin h)) := by
    ext S; simp [Finset.mem_powersetCard]
  rw [heq, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

private lemma card_filter_card_eq_subset {h q : ℕ} (t : Finset (Fin h)) (ht : t.card ≤ q) :
    ((Finset.univ : Finset (Finset (Fin h))).filter fun S ↦ S.card = q ∧ t ⊆ S).card =
      Nat.choose (h - t.card) (q - t.card) := by
  have hbij :
      ((Finset.univ : Finset (Finset (Fin h))).filter fun S ↦ S.card = q ∧ t ⊆ S).card =
        (Finset.powersetCard (q - t.card) tᶜ).card := by
    refine Finset.card_bij (fun S _ ↦ S \ t) ?_ ?_ ?_
    · intro S hS
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_powersetCard] at hS ⊢
      refine ⟨fun x hx ↦ Finset.mem_compl.2 (Finset.mem_sdiff.1 hx).2, ?_⟩
      rw [Finset.card_sdiff_of_subset hS.2, hS.1]
    · intro S₁ hS₁ S₂ hS₂ heq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS₁ hS₂
      rw [← Finset.sdiff_union_of_subset hS₁.2, ← Finset.sdiff_union_of_subset hS₂.2, heq]
    · intro U hU
      rw [Finset.mem_powersetCard] at hU
      have hdisj : Disjoint U t :=
        Finset.disjoint_left.2 fun x hxU ↦ Finset.mem_compl.1 (hU.1 hxU)
      refine ⟨U ∪ t, ?_, Finset.union_sdiff_cancel_right hdisj⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨?_, Finset.subset_union_right⟩
      rw [Finset.card_union_of_disjoint hdisj, hU.2]; omega
  rw [hbij, Finset.card_powersetCard, Finset.card_compl, Fintype.card_fin]

private lemma card_filter_card_eq_mem {h q : ℕ} (hq1 : 1 ≤ q) (hq2 : q ≤ h) (i : Fin h) :
    (((Finset.univ : Finset (Finset (Fin h))).filter fun S ↦ S.card = q ∧ i ∈ S).card : ℝ) =
      (q : ℝ) / (h : ℝ) * (Nat.choose h q : ℝ) := by
  have hcard :
      ((Finset.univ : Finset (Finset (Fin h))).filter fun S ↦ S.card = q ∧ i ∈ S).card =
        Nat.choose (h - 1) (q - 1) := by
    have h := card_filter_card_eq_subset (q := q) ({i} : Finset (Fin h)) (by simpa using hq1)
    simpa [Finset.singleton_subset_iff] using h
  have hmulN : h * Nat.choose (h - 1) (q - 1) = q * Nat.choose h q := by
    have hsucc := Nat.add_one_mul_choose_eq (h - 1) (q - 1)
    have h1 : h - 1 + 1 = h := by omega
    have h2 : q - 1 + 1 = q := by omega
    rw [h1, h2] at hsucc; linarith
  have hmulR : (h : ℝ) * (Nat.choose (h - 1) (q - 1) : ℝ) = (q : ℝ) * (Nat.choose h q : ℝ) := by
    exact_mod_cast hmulN
  have hh0 : (h : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  rw [hcard]; field_simp [hh0]; linarith

private lemma card_filter_card_eq_mem_mem {h q : ℕ} (hh : 3 ≤ h) (hq1 : 1 ≤ q) (hq2 : q ≤ h)
    {i j : Fin h} (hij : i ≠ j) :
    (((Finset.univ : Finset (Finset (Fin h))).filter
        fun S ↦ S.card = q ∧ i ∈ S ∧ j ∈ S).card : ℝ) =
      (q : ℝ) * ((q : ℝ) - 1) / ((h : ℝ) * ((h : ℝ) - 1)) * (Nat.choose h q : ℝ) := by
  by_cases hqeq : q = 1
  · subst hqeq
    have hemp : ((Finset.univ : Finset (Finset (Fin h))).filter
        fun S ↦ S.card = 1 ∧ i ∈ S ∧ j ∈ S) = ∅ := by
      refine Finset.filter_eq_empty_iff.2 fun S _ hS ↦ ?_
      obtain ⟨x, rfl⟩ := Finset.card_eq_one.1 hS.1
      exact hij ((Finset.mem_singleton.1 hS.2.1).trans (Finset.mem_singleton.1 hS.2.2).symm)
    rw [hemp, Finset.card_empty]; norm_num
  · have hpair : ({i, j} : Finset (Fin h)).card = 2 := Finset.card_pair hij
    have hcard :
        ((Finset.univ : Finset (Finset (Fin h))).filter
            fun S ↦ S.card = q ∧ i ∈ S ∧ j ∈ S).card =
          Nat.choose (h - 2) (q - 2) := by
      have h := card_filter_card_eq_subset (q := q) ({i, j} : Finset (Fin h)) (by omega)
      rw [hpair] at h
      simpa [Finset.insert_subset_iff] using h
    have hmul1 : h * Nat.choose (h - 1) (q - 1) = q * Nat.choose h q := by
      have hsucc := Nat.add_one_mul_choose_eq (h - 1) (q - 1)
      have h1 : h - 1 + 1 = h := by omega
      have h2 : q - 1 + 1 = q := by omega
      rw [h1, h2] at hsucc; linarith
    have hmul2 : (h - 1) * Nat.choose (h - 2) (q - 2) = (q - 1) * Nat.choose (h - 1) (q - 1) := by
      have hsucc := Nat.add_one_mul_choose_eq (h - 2) (q - 2)
      have h1 : h - 2 + 1 = h - 1 := by omega
      have h2 : q - 2 + 1 = q - 1 := by omega
      rw [h1, h2] at hsucc; linarith
    have hmulN : h * (h - 1) * Nat.choose (h - 2) (q - 2) = q * (q - 1) * Nat.choose h q := by
      calc h * (h - 1) * Nat.choose (h - 2) (q - 2)
          = h * ((h - 1) * Nat.choose (h - 2) (q - 2)) := by ring
        _ = (q - 1) * (h * Nat.choose (h - 1) (q - 1)) := by rw [hmul2]; ring
        _ = q * (q - 1) * Nat.choose h q := by rw [hmul1]; ring
    have hmulR : (h : ℝ) * ((h : ℝ) - 1) * (Nat.choose (h - 2) (q - 2) : ℝ) =
        (q : ℝ) * ((q : ℝ) - 1) * (Nat.choose h q : ℝ) := by
      have hc : ((h * (h - 1) * Nat.choose (h - 2) (q - 2) : ℕ) : ℝ) =
          ((q * (q - 1) * Nat.choose h q : ℕ) : ℝ) := by exact_mod_cast hmulN
      simp only [Nat.cast_mul] at hc
      rw [Nat.cast_sub (by omega : 1 ≤ h), Nat.cast_sub (by omega : 1 ≤ q)] at hc
      simpa using hc
    have hh0 : (h : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    have hh1 : (h : ℝ) - 1 ≠ 0 := by
      have : (3 : ℝ) ≤ (h : ℝ) := by exact_mod_cast hh
      linarith
    rw [hcard]; field_simp [hh0, hh1]; linarith

private lemma subset_sum_sq_average {V : Type*} [Fintype V] {h q : ℕ} (hh : 3 ≤ h)
    (hq1 : 1 ≤ q) (hq2 : q ≤ h - 1) (b : Fin h → V → ℝ) (hb : ∀ x : V, ∑ i : Fin h, b i x = 0) :
    (1 / (Nat.choose h q : ℝ)) *
      ∑ S ∈ (Finset.univ : Finset (Finset (Fin h))).filter (fun S ↦ S.card = q),
        ∑ x : V, (∑ i ∈ S, b i x) ^ 2 =
      ((q : ℝ) * ((h : ℝ) - (q : ℝ)) / ((h : ℝ) * ((h : ℝ) - 1))) *
        ∑ i : Fin h, ∑ x : V, (b i x) ^ 2 := by
  let Ω : Finset (Finset (Fin h)) :=
    (Finset.univ : Finset (Finset (Fin h))).filter fun S ↦ S.card = q
  have hcho_pos : (0 : ℝ) < (Nat.choose h q : ℝ) := Nat.cast_pos.2 (Nat.choose_pos (by omega))
  have hh_pos : (0 : ℝ) < (h : ℝ) := Nat.cast_pos.2 (by omega)
  have hh1_pos : (0 : ℝ) < (h : ℝ) - 1 := by
    have : (3 : ℝ) ≤ (h : ℝ) := by exact_mod_cast hh
    linarith
  have hsq_split : ∀ (S : Finset (Fin h)) (x : V),
      (∑ i ∈ S, b i x) ^ 2 =
        (∑ i ∈ S, (b i x) ^ 2) + ∑ i ∈ S, ∑ j ∈ S.erase i, b i x * b j x := fun S x ↦ by
    rw [sq, Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [← Finset.add_sum_erase S (fun j ↦ b j x) hi, mul_add, sq, Finset.mul_sum]
  have hoff_diag : ∑ i : Fin h, ∑ j ∈ (Finset.univ : Finset (Fin h)).erase i,
      ∑ x : V, b i x * b j x = -(∑ i : Fin h, ∑ x : V, (b i x) ^ 2) := by
    have h0 : ∑ x : V, (∑ i : Fin h, b i x) ^ 2 = 0 := by simp [hb]
    simp_rw [hsq_split Finset.univ, Finset.sum_add_distrib] at h0
    rw [Finset.sum_comm (f := fun x i ↦ (b i x) ^ 2),
      Finset.sum_comm (f := fun x i ↦ ∑ j ∈ Finset.univ.erase i, b i x * b j x)] at h0
    have hswap : ∑ i : Fin h, ∑ x : V, ∑ j ∈ (Finset.univ : Finset (Fin h)).erase i, b i x * b j x =
        ∑ i : Fin h, ∑ j ∈ (Finset.univ : Finset (Fin h)).erase i, ∑ x : V, b i x * b j x :=
      Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    linarith
  have hdiag_sum :
      ∑ S ∈ Ω, ∑ i ∈ S, ∑ x : V, (b i x) ^ 2 =
        ((q : ℝ) / (h : ℝ) * (Nat.choose h q : ℝ)) * ∑ i : Fin h, ∑ x : V, (b i x) ^ 2 := by
    calc ∑ S ∈ Ω, ∑ i ∈ S, ∑ x : V, (b i x) ^ 2
        = ∑ i : Fin h, ∑ S ∈ Ω, if i ∈ S then ∑ x : V, (b i x) ^ 2 else 0 := by
          rw [← Finset.sum_comm]
          exact Finset.sum_congr rfl fun S _ ↦ by
            rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
      _ = ∑ i : Fin h, ((q : ℝ) / (h : ℝ) * (Nat.choose h q : ℝ)) * ∑ x : V, (b i x) ^ 2 := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul,
            show Ω.filter (fun S ↦ i ∈ S) = Finset.univ.filter (fun S ↦ S.card = q ∧ i ∈ S) by
              ext S; simp [Ω],
            card_filter_card_eq_mem hq1 (by omega) i]
      _ = ((q : ℝ) / (h : ℝ) * (Nat.choose h q : ℝ)) * ∑ i : Fin h, ∑ x : V, (b i x) ^ 2 :=
          (Finset.mul_sum _ _ _).symm
  have hoff_sum :
      ∑ S ∈ Ω, ∑ i ∈ S, ∑ j ∈ S.erase i, ∑ x : V, b i x * b j x =
        ((q : ℝ) * ((q : ℝ) - 1) / ((h : ℝ) * ((h : ℝ) - 1)) * (Nat.choose h q : ℝ)) *
          ∑ i : Fin h, ∑ j ∈ (Finset.univ : Finset (Fin h)).erase i,
            ∑ x : V, b i x * b j x := by
    have hstep1 :
        ∑ S ∈ Ω, ∑ i ∈ S, ∑ j ∈ S.erase i, ∑ x : V, b i x * b j x =
          ∑ i : Fin h, ∑ j ∈ (Finset.univ : Finset (Fin h)).erase i, ∑ S ∈ Ω,
            if i ∈ S ∧ j ∈ S then ∑ x : V, b i x * b j x else 0 := by
      have hinner : ∀ S ∈ Ω, ∑ i ∈ S, ∑ j ∈ S.erase i, ∑ x : V, b i x * b j x =
          ∑ i : Fin h, ∑ j ∈ (Finset.univ : Finset (Fin h)).erase i,
            if i ∈ S ∧ j ∈ S then ∑ x : V, b i x * b j x else 0 := fun S _ ↦ by
        rw [← Finset.univ_inter S, ← Finset.filter_mem_eq_inter, Finset.sum_filter]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        by_cases hi : i ∈ S
        · simp only [hi, ↓reduceIte, ← Finset.sum_filter]
          refine Finset.sum_congr ?_ fun _ _ ↦ rfl
          ext j; simp [hi, and_comm]
        · simp [hi]
      rw [Finset.sum_congr rfl hinner, Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    rw [hstep1, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul,
      show Ω.filter (fun S ↦ i ∈ S ∧ j ∈ S) =
        Finset.univ.filter (fun S ↦ S.card = q ∧ i ∈ S ∧ j ∈ S) by ext S; simp [Ω],
      card_filter_card_eq_mem_mem hh hq1 (by omega) (Finset.mem_erase.1 hj).1.symm]
  have htotal :
      ∑ S ∈ Ω, ∑ x : V, (∑ i ∈ S, b i x) ^ 2 =
        (∑ S ∈ Ω, ∑ i ∈ S, ∑ x : V, (b i x) ^ 2) +
          ∑ S ∈ Ω, ∑ i ∈ S, ∑ j ∈ S.erase i, ∑ x : V, b i x * b j x := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    simp_rw [hsq_split S, Finset.sum_add_distrib]
    congr 1
    · exact Finset.sum_comm
    · rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
  rw [htotal, hdiag_sum, hoff_sum, hoff_diag]
  field_simp [hcho_pos.ne', hh_pos.ne', hh1_pos.ne']
  ring

private lemma centered_target_sum_sq_le {V : Type*} [Fintype V] [Nonempty V] {h : ℕ} (hh : 3 ≤ h)
    (A : Fin h → Set V)
    (hA : ∀ i : Fin h, (Fintype.card V : ℝ) / (h : ℝ) ≤ ((A i).ncard : ℝ)) :
    let barA : V → ℝ := fun x ↦ (∑ i : Fin h, uniformSetWeight (A i) x) / (h : ℝ)
    (∀ x : V, ∑ i : Fin h, (uniformSetWeight (A i) x - barA x) = 0) ∧
    ∑ i : Fin h, ∑ x : V, (uniformSetWeight (A i) x - barA x) ^ 2 ≤
      (h : ℝ) * ((h : ℝ) - 1) / (Fintype.card V : ℝ) := by
  have hNpos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.2 Fintype.card_pos
  have hhpos : (0 : ℝ) < (h : ℝ) := Nat.cast_pos.2 (by omega)
  have hAne : ∀ i : Fin h, (A i).Nonempty := fun i ↦
    (Set.ncard_pos (Set.toFinite (A i))).1
      (Nat.cast_pos.1 (lt_of_lt_of_le (div_pos hNpos hhpos) (hA i)))
  let barA : V → ℝ := fun x ↦ (∑ i : Fin h, uniformSetWeight (A i) x) / (h : ℝ)
  refine ⟨fun x ↦ ?_, ?_⟩
  · simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    change ∑ i : Fin h, uniformSetWeight (A i) x -
      (h : ℝ) * ((∑ i : Fin h, uniformSetWeight (A i) x) / (h : ℝ)) = 0
    field_simp [hhpos.ne']; ring
  · have hbarA_sum : ∑ x : V, barA x = 1 := by
      calc ∑ x : V, barA x
          = (∑ i : Fin h, ∑ x : V, uniformSetWeight (A i) x) / (h : ℝ) := by
            simp only [barA, Finset.sum_div]; rw [Finset.sum_comm]
        _ = (∑ _i : Fin h, (1 : ℝ)) / (h : ℝ) := by
            congr 1; exact Finset.sum_congr rfl fun i _ ↦
              (isWeightVec_uniformSetWeight (hAne i)).sum_eq_one
        _ = 1 := by simp [hhpos.ne']
    have hbarA_sq : 1 / (Fintype.card V : ℝ) ≤ ∑ x : V, (barA x) ^ 2 := by
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset V) (fun _ ↦ (1 : ℝ)) barA
      simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
        hbarA_sum] at hcs
      rw [div_le_iff₀ hNpos]; linarith
    have ha_sq_le : ∀ i : Fin h,
        ∑ x : V, (uniformSetWeight (A i) x) ^ 2 ≤ (h : ℝ) / (Fintype.card V : ℝ) := fun i ↦ by
      rw [sum_uniformSetWeight_sq (hAne i)]
      have hpos : (0 : ℝ) < ((A i).ncard : ℝ) := lt_of_lt_of_le (div_pos hNpos hhpos) (hA i)
      rw [div_le_div_iff₀ hpos hNpos]
      have hmul := mul_le_mul_of_nonneg_left (hA i) hhpos.le
      rw [mul_div_cancel₀ _ hhpos.ne'] at hmul; linarith
    have hexp : ∑ i : Fin h, ∑ x : V, (uniformSetWeight (A i) x - barA x) ^ 2 =
        (∑ i : Fin h, ∑ x : V, (uniformSetWeight (A i) x) ^ 2) -
          (h : ℝ) * ∑ x : V, (barA x) ^ 2 := by
      have hterm : ∀ i x, (uniformSetWeight (A i) x - barA x) ^ 2 =
          (uniformSetWeight (A i) x) ^ 2 - 2 * barA x * uniformSetWeight (A i) x + (barA x) ^ 2 :=
        fun _ _ ↦ by ring
      simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib]
      have hmid : ∑ i : Fin h, ∑ x : V, 2 * barA x * uniformSetWeight (A i) x =
          2 * (h : ℝ) * ∑ x : V, (barA x) ^ 2 := by
        rw [Finset.sum_comm, Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [← Finset.mul_sum, show ∑ i : Fin h, uniformSetWeight (A i) x = (h : ℝ) * barA x by
          dsimp only [barA]; field_simp [hhpos.ne']]
        ring
      rw [hmid, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    have hsum_a : ∑ i : Fin h, ∑ x : V, (uniformSetWeight (A i) x) ^ 2 ≤
        (h : ℝ) * ((h : ℝ) / (Fintype.card V : ℝ)) := by
      calc ∑ i : Fin h, ∑ x : V, (uniformSetWeight (A i) x) ^ 2
          ≤ ∑ _i : Fin h, ((h : ℝ) / (Fintype.card V : ℝ)) :=
            Finset.sum_le_sum fun i _ ↦ ha_sq_le i
        _ = (h : ℝ) * ((h : ℝ) / (Fintype.card V : ℝ)) := by simp
    have hsub_ge := mul_le_mul_of_nonneg_left hbarA_sq hhpos.le
    rw [hexp]; linarith [show (h : ℝ) * ((h : ℝ) / (Fintype.card V : ℝ)) -
      (h : ℝ) * (1 / (Fintype.card V : ℝ)) = (h : ℝ) * ((h : ℝ) - 1) / (Fintype.card V : ℝ) by
      ring]

/-- **Average shortest-path transport bound under vertex expansion.** Given a connected finite
graph `H` with `H.HasVertexExpansion ℓ` (`1 ≤ ℓ`) and `h ≥ 3` vertex subsets `A 0, ..., A (h - 1)`
each of size at least `|V| / h`, the average shortest-path transport distance
`H.graphTransportDist (subsetAvgWeight A Sᶜ) (subsetAvgWeight A S)` over all `q`-element subsets
`S` of `Fin h` (`1 ≤ q ≤ h - 1`) is at most `√6 * h * ℓ / √(q * (h - q))`. -/
theorem average_graphTransportDist_le {V : Type*} [Fintype V]
    (H : SimpleGraph V) (hconn : H.Connected)
    {h : ℕ} (hh : 3 ≤ h) {ℓ : ℝ} (hℓ : 1 ≤ ℓ) (hexp : H.HasVertexExpansion ℓ)
    (A : Fin h → Set V)
    (hA : ∀ i : Fin h, (Fintype.card V : ℝ) / (h : ℝ) ≤ ((A i).ncard : ℝ))
    {q : ℕ} (hq1 : 1 ≤ q) (hq2 : q ≤ h - 1) :
    (1 / (Nat.choose h q : ℝ)) *
      ∑ S ∈ (Finset.univ : Finset (Finset (Fin h))).filter (fun S ↦ S.card = q),
        H.graphTransportDist (subsetAvgWeight A Sᶜ) (subsetAvgWeight A S) ≤
      Real.sqrt 6 * (h : ℝ) * ℓ / Real.sqrt ((q : ℝ) * ((h : ℝ) - (q : ℝ))) := by
  have : Nonempty V := hconn.nonempty
  have hNpos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.2 Fintype.card_pos
  have hhpos : (0 : ℝ) < (h : ℝ) := Nat.cast_pos.2 (by omega)
  have hh1pos : (0 : ℝ) < (h : ℝ) - 1 := by
    have : (3 : ℝ) ≤ (h : ℝ) := by exact_mod_cast hh
    linarith
  have hqpos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.2 (by omega)
  have hhqpos : (0 : ℝ) < (h : ℝ) - (q : ℝ) := by
    have hcast : (q : ℝ) ≤ ((h - 1 : ℕ) : ℝ) := by exact_mod_cast hq2
    rw [Nat.cast_sub (by omega : 1 ≤ h), Nat.cast_one] at hcast; linarith
  have hcho_pos : (0 : ℝ) < (Nat.choose h q : ℝ) := Nat.cast_pos.2 (Nat.choose_pos (by omega))
  have hAne : ∀ i : Fin h, (A i).Nonempty := fun i ↦
    (Set.ncard_pos (Set.toFinite (A i))).1
      (Nat.cast_pos.1 (lt_of_lt_of_le (div_pos hNpos hhpos) (hA i)))
  let barA : V → ℝ := fun x ↦ (∑ i : Fin h, uniformSetWeight (A i) x) / (h : ℝ)
  let b : Fin h → V → ℝ := fun i x ↦ uniformSetWeight (A i) x - barA x
  obtain ⟨hb_sum, hcentered⟩ := centered_target_sum_sq_le hh A hA
  let Ω : Finset (Finset (Fin h)) :=
    (Finset.univ : Finset (Finset (Fin h))).filter fun S ↦ S.card = q
  have hdiff_id : ∀ S ∈ Ω, ∀ x : V,
      subsetAvgWeight A Sᶜ x - subsetAvgWeight A S x =
        -((h : ℝ) / ((q : ℝ) * ((h : ℝ) - (q : ℝ)))) * ∑ i ∈ S, b i x := fun S hS x ↦ by
    have hScard : S.card = q := (Finset.mem_filter.1 hS).2
    have hSccardR : ((Sᶜ).card : ℝ) = (h : ℝ) - (q : ℝ) := by
      rw [Finset.card_compl, Fintype.card_fin, hScard, Nat.cast_sub (by omega : q ≤ h)]
    have hSsum : ∑ i ∈ S, uniformSetWeight (A i) x = (∑ i ∈ S, b i x) + (q : ℝ) * barA x := by
      rw [Finset.sum_congr rfl fun i _ ↦ (sub_add_cancel (uniformSetWeight (A i) x) (barA x)).symm,
        Finset.sum_add_distrib, Finset.sum_const, hScard, nsmul_eq_mul]
    have hScsum : ∑ i ∈ Sᶜ, uniformSetWeight (A i) x =
        -(∑ i ∈ S, b i x) + ((h : ℝ) - (q : ℝ)) * barA x := by
      have hcompl : ∑ i ∈ Sᶜ, b i x = -(∑ i ∈ S, b i x) := by
        have htot := Finset.sum_add_sum_compl S (fun i ↦ b i x)
        rw [hb_sum x] at htot; linarith
      rw [Finset.sum_congr rfl fun i _ ↦ (sub_add_cancel (uniformSetWeight (A i) x) (barA x)).symm,
        Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, hSccardR, hcompl]
    rw [subsetAvgWeight_def, subsetAvgWeight_def, hScard, hSccardR, hSsum, hScsum]
    field_simp [hqpos.ne', hhqpos.ne']; ring
  have hsq_avg :
      (1 / (Nat.choose h q : ℝ)) *
        ∑ S ∈ Ω, ∑ x : V, (subsetAvgWeight A Sᶜ x - subsetAvgWeight A S x) ^ 2 ≤
        (h : ℝ) ^ 2 / ((Fintype.card V : ℝ) * (q : ℝ) * ((h : ℝ) - (q : ℝ))) := by
    have hrew : ∑ S ∈ Ω, ∑ x : V, (subsetAvgWeight A Sᶜ x - subsetAvgWeight A S x) ^ 2 =
        ((h : ℝ) / ((q : ℝ) * ((h : ℝ) - (q : ℝ)))) ^ 2 *
          ∑ S ∈ Ω, ∑ x : V, (∑ i ∈ S, b i x) ^ 2 := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun S hS ↦ ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [hdiff_id S hS x]; ring
    rw [hrew, ← mul_assoc, mul_comm (1 / (Nat.choose h q : ℝ)), mul_assoc,
      subset_sum_sq_average hh hq1 hq2 b hb_sum]
    calc ((h : ℝ) / ((q : ℝ) * ((h : ℝ) - (q : ℝ)))) ^ 2 *
            (((q : ℝ) * ((h : ℝ) - (q : ℝ)) / ((h : ℝ) * ((h : ℝ) - 1))) *
              ∑ i : Fin h, ∑ x : V, (b i x) ^ 2)
        ≤ ((h : ℝ) / ((q : ℝ) * ((h : ℝ) - (q : ℝ)))) ^ 2 *
            (((q : ℝ) * ((h : ℝ) - (q : ℝ)) / ((h : ℝ) * ((h : ℝ) - 1))) *
              ((h : ℝ) * ((h : ℝ) - 1) / (Fintype.card V : ℝ))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hcentered (by positivity))
            (by positivity)
      _ = (h : ℝ) ^ 2 / ((Fintype.card V : ℝ) * (q : ℝ) * ((h : ℝ) - (q : ℝ))) := by
          field_simp [hqpos.ne', hhqpos.ne', hhpos.ne', hh1pos.ne', hNpos.ne']
  have hpointwise : ∀ S ∈ Ω,
      H.graphTransportDist (subsetAvgWeight A Sᶜ) (subsetAvgWeight A S) ≤
        Real.sqrt (6 * (Fintype.card V : ℝ)) * ℓ *
          Real.sqrt (∑ x : V, (subsetAvgWeight A Sᶜ x - subsetAvgWeight A S x) ^ 2) := fun S hS ↦ by
    have hScard : S.card = q := (Finset.mem_filter.1 hS).2
    exact H.graphTransportDist_le_of_hasVertexExpansion hconn hℓ hexp
      (isWeightVec_subsetAvgWeight
        (Finset.card_pos.1 (by rw [Finset.card_compl, Fintype.card_fin, hScard]; omega))
        fun i _ ↦ hAne i)
      (isWeightVec_subsetAvgWeight (Finset.card_pos.1 (by omega)) fun i _ ↦ hAne i)
  have hcs_S :
      (1 / (Nat.choose h q : ℝ)) *
        ∑ S ∈ Ω, Real.sqrt (∑ x : V, (subsetAvgWeight A Sᶜ x - subsetAvgWeight A S x) ^ 2) ≤
        Real.sqrt ((1 / (Nat.choose h q : ℝ)) *
          ∑ S ∈ Ω, ∑ x : V, (subsetAvgWeight A Sᶜ x - subsetAvgWeight A S x) ^ 2) := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq Ω (fun _ ↦ (1 : ℝ))
      (fun S ↦ Real.sqrt (∑ x : V, (subsetAvgWeight A Sᶜ x - subsetAvgWeight A S x) ^ 2))
    simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at hcs
    rw [Finset.sum_congr rfl (fun S _ ↦ Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)),
      card_filter_card_eq] at hcs
    refine Real.le_sqrt_of_sq_le ?_
    calc ((1 / (Nat.choose h q : ℝ)) *
            ∑ S ∈ Ω, Real.sqrt (∑ x : V,
              (subsetAvgWeight A Sᶜ x - subsetAvgWeight A S x) ^ 2)) ^ 2
        ≤ (1 / (Nat.choose h q : ℝ)) ^ 2 *
            ((Nat.choose h q : ℝ) *
              ∑ S ∈ Ω, ∑ x : V, (subsetAvgWeight A Sᶜ x - subsetAvgWeight A S x) ^ 2) := by
          rw [mul_pow]; exact mul_le_mul_of_nonneg_left hcs (by positivity)
      _ = (1 / (Nat.choose h q : ℝ)) *
            ∑ S ∈ Ω, ∑ x : V, (subsetAvgWeight A Sᶜ x - subsetAvgWeight A S x) ^ 2 := by
          field_simp [hcho_pos.ne']
  calc (1 / (Nat.choose h q : ℝ)) *
          ∑ S ∈ Ω, H.graphTransportDist (subsetAvgWeight A Sᶜ) (subsetAvgWeight A S)
      ≤ Real.sqrt (6 * (Fintype.card V : ℝ)) * ℓ *
          ((1 / (Nat.choose h q : ℝ)) *
            ∑ S ∈ Ω,
              Real.sqrt (∑ x : V, (subsetAvgWeight A Sᶜ x - subsetAvgWeight A S x) ^ 2)) := by
        have h := mul_le_mul_of_nonneg_left (Finset.sum_le_sum hpointwise)
          (by positivity : 0 ≤ 1 / (Nat.choose h q : ℝ))
        rw [← Finset.mul_sum] at h; linarith
    _ ≤ Real.sqrt (6 * (Fintype.card V : ℝ)) * ℓ *
          Real.sqrt ((h : ℝ) ^ 2 / ((Fintype.card V : ℝ) * (q : ℝ) * ((h : ℝ) - (q : ℝ)))) :=
        mul_le_mul_of_nonneg_left (hcs_S.trans (Real.sqrt_le_sqrt hsq_avg)) (by positivity)
    _ = Real.sqrt 6 * (h : ℝ) * ℓ / Real.sqrt ((q : ℝ) * ((h : ℝ) - (q : ℝ))) := by
        rw [Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 6),
          Real.sqrt_div (by positivity : (0 : ℝ) ≤ (h : ℝ) ^ 2),
          Real.sqrt_sq hhpos.le, mul_assoc (Fintype.card V : ℝ), Real.sqrt_mul hNpos.le]
        have hNrt : Real.sqrt (Fintype.card V : ℝ) ≠ 0 := (Real.sqrt_pos.2 hNpos).ne'
        have hqrt : Real.sqrt ((q : ℝ) * ((h : ℝ) - (q : ℝ))) ≠ 0 :=
          (Real.sqrt_pos.2 (mul_pos hqpos hhqpos)).ne'
        field_simp [hNrt, hqrt]

end AverageTransport

/-! ### 3. Layered Transport Flow, Balance, and Path Decomposition -/

section LayeredTransportFlow

variable {V : Type*}

/-- Vertex weight `ω(S, x) = subsetAvgWeight A Sᶜ x / Nat.choose h |S|` in the layered transport
network. -/
noncomputable def hittingNodeWeight {h : ℕ} (A : Fin h → Set V)
    (S : Finset (Fin h)) (x : V) : ℝ :=
  subsetAvgWeight A Sᶜ x / (Nat.choose h S.card : ℝ)

/-- Definitional equation for `SimpleGraph.hittingNodeWeight`. -/
theorem hittingNodeWeight_def {h : ℕ} (A : Fin h → Set V) (S : Finset (Fin h)) (x : V) :
    hittingNodeWeight A S x = subsetAvgWeight A Sᶜ x / (Nat.choose h S.card : ℝ) :=
  rfl

/-- Edge weight `w_{S, i}(x, y)` in the layered transport network, defined as
`P S x y * uniformSetWeight (A i) y / (Nat.choose h |S| * ∑ j ∈ S, uniformSetWeight (A j) y)`
when `∑ j ∈ S, uniformSetWeight (A j) y > 0`, and `0` otherwise. -/
noncomputable def hittingEdgeWeight {h : ℕ} (A : Fin h → Set V)
    (P : Finset (Fin h) → V → V → ℝ) (S : Finset (Fin h)) (i : Fin h) (x y : V) : ℝ :=
  @ite ℝ (0 < ∑ j ∈ S, uniformSetWeight (A j) y) (Classical.propDecidable _)
    (P S x y * uniformSetWeight (A i) y /
      ((Nat.choose h S.card : ℝ) * ∑ j ∈ S, uniformSetWeight (A j) y))
    0

/-- Definitional equation for `SimpleGraph.hittingEdgeWeight`. -/
theorem hittingEdgeWeight_def {h : ℕ} (A : Fin h → Set V) (P : Finset (Fin h) → V → V → ℝ)
    (S : Finset (Fin h)) (i : Fin h) (x y : V) :
    hittingEdgeWeight A P S i x y =
      @ite ℝ (0 < ∑ j ∈ S, uniformSetWeight (A j) y) (Classical.propDecidable _)
        (P S x y * uniformSetWeight (A i) y /
          ((Nat.choose h S.card : ℝ) * ∑ j ∈ S, uniformSetWeight (A j) y))
        0 :=
  rfl

/-- The depth-`(h - 1)` layered flow on `Finset (Fin h) × V` constructed from target sets `A`
and coupling matrices `P`. At step `j : Fin (h - 1)`, an edge from `(S, x)` in layer
`q = h - 1 - j` to `(R, y)` in layer `q - 1` with `R ⊆ S` and `|R| + 1 = |S|` (so `S \ R = {i}`
for a unique `i ∈ S`) carries weight `hittingEdgeWeight A P S i x y`; all other pairs carry
weight `0`. -/
noncomputable def hittingLayeredFlow {h : ℕ} (A : Fin h → Set V)
    (P : Finset (Fin h) → V → V → ℝ) (j : Fin (h - 1))
    (u v : Finset (Fin h) × V) : ℝ :=
  @ite ℝ (u.1.card = h - 1 - j.val ∧ v.1 ⊆ u.1 ∧ v.1.card + 1 = u.1.card)
    (Classical.propDecidable _)
    (∑ i ∈ u.1 \ v.1, hittingEdgeWeight A P u.1 i u.2 v.2)
    0

/-- Definitional equation for `SimpleGraph.hittingLayeredFlow`. -/
theorem hittingLayeredFlow_def {h : ℕ} (A : Fin h → Set V) (P : Finset (Fin h) → V → V → ℝ)
    (j : Fin (h - 1)) (u v : Finset (Fin h) × V) :
    hittingLayeredFlow A P j u v =
      @ite ℝ (u.1.card = h - 1 - j.val ∧ v.1 ⊆ u.1 ∧ v.1.card + 1 = u.1.card)
        (Classical.propDecidable _)
        (∑ i ∈ u.1 \ v.1, hittingEdgeWeight A P u.1 i u.2 v.2)
        0 :=
  rfl

private lemma hittingLayeredFlow_erase {h : ℕ} (A : Fin h → Set V)
    (P : Finset (Fin h) → V → V → ℝ) (j : Fin (h - 1)) {S : Finset (Fin h)}
    (hS : S.card = h - 1 - j.val) {i : Fin h} (hi : i ∈ S) (x y : V) :
    hittingLayeredFlow A P j (S, x) (S.erase i, y) = hittingEdgeWeight A P S i x y := by
  have hcard : (S.erase i).card + 1 = S.card := by
    rw [Finset.card_erase_of_mem hi]; have := Finset.card_pos.2 ⟨i, hi⟩; omega
  have hsdiff : S \ S.erase i = {i} := by
    ext k
    simp only [Finset.mem_sdiff, Finset.mem_erase, Finset.mem_singleton, not_and]
    exact ⟨fun hk ↦ by by_contra hne; exact hk.2 hne hk.1,
      fun hk ↦ by subst hk; exact ⟨hi, fun h _ ↦ h rfl⟩⟩
  have hc : S.card = h - 1 - j.val ∧ S.erase i ⊆ S ∧ (S.erase i).card + 1 = S.card :=
    ⟨hS, Finset.erase_subset i S, hcard⟩
  simp only [hittingLayeredFlow_def, hc, and_self, ↓reduceIte, hsdiff, Finset.sum_singleton]

private lemma sum_hittingEdgeWeight_index [Fintype V] {h : ℕ} {A : Fin h → Set V}
    {P : Finset (Fin h) → V → V → ℝ} {S : Finset (Fin h)}
    (hP : MeasureTheory.IsDiscreteCoupling
      (subsetAvgWeight A Sᶜ) (subsetAvgWeight A S) (P S)) (x y : V) :
    ∑ i ∈ S, hittingEdgeWeight A P S i x y = P S x y / (Nat.choose h S.card : ℝ) := by
  have hsum_nn : 0 ≤ ∑ j ∈ S, uniformSetWeight (A j) y :=
    Finset.sum_nonneg fun j _ ↦ uniformSetWeight_nonneg (A j) y
  by_cases hpos : 0 < ∑ j ∈ S, uniformSetWeight (A j) y
  · have hterm : ∀ i ∈ S, hittingEdgeWeight A P S i x y =
        (P S x y / ((Nat.choose h S.card : ℝ) * ∑ j ∈ S, uniformSetWeight (A j) y)) *
          uniformSetWeight (A i) y := fun i _ ↦ by
      simp only [hittingEdgeWeight_def, hpos, ↓reduceIte]; ring
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
    have hcho_ne : (Nat.choose h S.card : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.2 (Nat.choose_pos (by simpa using S.card_le_univ)).ne'
    field_simp [hcho_ne, hpos.ne']
  · have hzero : ∑ j ∈ S, uniformSetWeight (A j) y = 0 := le_antisymm (not_lt.1 hpos) hsum_nn
    have hP0 : P S x y = 0 := by
      have hcol : ∑ x' : V, P S x' y = 0 := by
        rw [hP.sum_fst y, subsetAvgWeight_def, hzero, zero_div]
      exact (Finset.sum_eq_zero_iff_of_nonneg fun x' _ ↦ hP.nonneg x' y).1 hcol x
        (Finset.mem_univ x)
    have hlhs : ∑ i ∈ S, hittingEdgeWeight A P S i x y = 0 :=
      Finset.sum_eq_zero fun _ _ ↦ by simp only [hittingEdgeWeight_def, hpos, ↓reduceIte]
    rw [hlhs, hP0, zero_div]

private lemma sum_hittingLayeredFlow_fst_eq [Fintype V] {h : ℕ} {A : Fin h → Set V}
    {P : Finset (Fin h) → V → V → ℝ}
    (hP : ∀ S : Finset (Fin h), S.Nonempty → Sᶜ.Nonempty →
      MeasureTheory.IsDiscreteCoupling (subsetAvgWeight A Sᶜ) (subsetAvgWeight A S) (P S))
    (j : Fin (h - 1)) {S : Finset (Fin h)} (hS : S.card = h - 1 - j.val) (x y : V) :
    ∑ R : Finset (Fin h), hittingLayeredFlow A P j (S, x) (R, y) =
      P S x y / (Nat.choose h S.card : ℝ) := by
  have hSne : S.Nonempty := Finset.card_pos.1 (by omega)
  have hScne : Sᶜ.Nonempty := Finset.card_pos.1 (by
    rw [Finset.card_compl, Fintype.card_fin, hS]; omega)
  let T : Finset (Finset (Fin h)) := Finset.univ.filter fun R ↦ R ⊆ S ∧ R.card + 1 = S.card
  have hfilt : ∑ R : Finset (Fin h), hittingLayeredFlow A P j (S, x) (R, y) =
      ∑ R ∈ T, hittingLayeredFlow A P j (S, x) (R, y) := by
    rw [← Finset.sum_subset (Finset.subset_univ T)]
    intro R _ hRT
    have hnot : ¬ (S.card = h - 1 - j.val ∧ R ⊆ S ∧ R.card + 1 = S.card) :=
      fun ⟨_, h1, h2⟩ ↦ hRT (Finset.mem_filter.2 ⟨Finset.mem_univ R, h1, h2⟩)
    simp only [hittingLayeredFlow_def, hnot, ↓reduceIte]
  rw [hfilt, ← sum_hittingEdgeWeight_index (hP S hSne hScne) x y]
  symm
  refine Finset.sum_bij (fun i _ ↦ S.erase i) ?_ ?_ ?_ ?_
  · intro i hi
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, Finset.erase_subset i S, ?_⟩
    rw [Finset.card_erase_of_mem hi]; have := Finset.card_pos.2 ⟨i, hi⟩; omega
  · intro i₁ hi₁ i₂ hi₂ heq
    by_contra hne
    have hmem : i₁ ∈ S.erase i₂ := Finset.mem_erase.2 ⟨hne, hi₁⟩
    rw [← heq] at hmem; exact (Finset.mem_erase.1 hmem).1 rfl
  · intro R hR
    simp only [T, Finset.mem_filter, Finset.mem_univ, true_and] at hR
    have hsdiff_card : (S \ R).card = 1 := by rw [Finset.card_sdiff_of_subset hR.1]; omega
    obtain ⟨i, hi⟩ := Finset.card_eq_one.1 hsdiff_card
    have hiS : i ∈ S := (Finset.mem_sdiff.1 (hi ▸ Finset.mem_singleton_self i)).1
    refine ⟨i, hiS, ?_⟩
    ext k; simp only [Finset.mem_erase]
    exact ⟨fun ⟨hkne, hkS⟩ ↦ by
      by_contra hkR; exact hkne (Finset.mem_singleton.1 (hi ▸ Finset.mem_sdiff.2 ⟨hkS, hkR⟩)),
      fun hkR ↦ ⟨fun hki ↦ (Finset.mem_sdiff.1 (hi ▸ Finset.mem_singleton_self i)).2 (hki ▸ hkR),
        hR.1 hkR⟩⟩
  · intro i hi; exact (hittingLayeredFlow_erase A P j hS hi x y).symm

private lemma sum_hittingEdgeWeight_fst [Fintype V] {h : ℕ} {A : Fin h → Set V}
    {P : Finset (Fin h) → V → V → ℝ} {S : Finset (Fin h)} {i : Fin h}
    (hi : i ∈ S) (hP : MeasureTheory.IsDiscreteCoupling
      (subsetAvgWeight A Sᶜ) (subsetAvgWeight A S) (P S)) (y : V) :
    ∑ x : V, hittingEdgeWeight A P S i x y =
      uniformSetWeight (A i) y / ((S.card : ℝ) * (Nat.choose h S.card : ℝ)) := by
  have hsum_nn : 0 ≤ ∑ j ∈ S, uniformSetWeight (A j) y :=
    Finset.sum_nonneg fun j _ ↦ uniformSetWeight_nonneg (A j) y
  by_cases hpos : 0 < ∑ j ∈ S, uniformSetWeight (A j) y
  · have hterm : ∀ x : V, hittingEdgeWeight A P S i x y =
        (uniformSetWeight (A i) y /
          ((Nat.choose h S.card : ℝ) * ∑ j ∈ S, uniformSetWeight (A j) y)) * P S x y := fun x ↦ by
      simp only [hittingEdgeWeight_def, hpos, ↓reduceIte]; ring
    simp_rw [hterm]
    rw [← Finset.mul_sum, hP.sum_fst y, subsetAvgWeight_def]
    have hScard_ne : (S.card : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Finset.card_pos.2 ⟨i, hi⟩).ne'
    have hcho_ne : (Nat.choose h S.card : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.2 (Nat.choose_pos (by simpa using S.card_le_univ)).ne'
    field_simp [hScard_ne, hcho_ne, hpos.ne']
  · have hzero : ∑ j ∈ S, uniformSetWeight (A j) y = 0 := le_antisymm (not_lt.1 hpos) hsum_nn
    have hai0 : uniformSetWeight (A i) y = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ uniformSetWeight_nonneg (A j) y).1 hzero i hi
    have hlhs : ∑ x : V, hittingEdgeWeight A P S i x y = 0 :=
      Finset.sum_eq_zero fun _ _ ↦ by simp only [hittingEdgeWeight_def, hpos, ↓reduceIte]
    rw [hlhs, hai0, zero_div]

private lemma hittingLayeredFlow_outgoing_eq_zero [Fintype V] {h : ℕ} (A : Fin h → Set V)
    (P : Finset (Fin h) → V → V → ℝ) (j : Fin (h - 1)) {S : Finset (Fin h)}
    (hS : S.card ≠ h - 1 - j.val) (x : V) :
    ∑ v : Finset (Fin h) × V, hittingLayeredFlow A P j (S, x) v = 0 :=
  Finset.sum_eq_zero fun v _ ↦ by
    have hnot : ¬ (S.card = h - 1 - j.val ∧ v.1 ⊆ S ∧ v.1.card + 1 = S.card) :=
      fun hc ↦ hS hc.1
    simp only [hittingLayeredFlow_def, hnot, ↓reduceIte]

private lemma hittingLayeredFlow_incoming_eq_zero [Fintype V] {h : ℕ} (A : Fin h → Set V)
    (P : Finset (Fin h) → V → V → ℝ) (j : Fin (h - 1)) {R : Finset (Fin h)}
    (hR : R.card ≠ h - 2 - j.val) (y : V) :
    ∑ u : Finset (Fin h) × V, hittingLayeredFlow A P j u (R, y) = 0 :=
  Finset.sum_eq_zero fun u _ ↦ by
    have hj := j.isLt
    have hnot : ¬ (u.1.card = h - 1 - j.val ∧ R ⊆ u.1 ∧ R.card + 1 = u.1.card) :=
      fun ⟨hu1, _, hu3⟩ ↦ hR (by omega)
    simp only [hittingLayeredFlow_def, hnot, ↓reduceIte]

/-- **Outgoing flow balance** in the layered transport network: for every vertex `(S, x)` in
layer `q = h - 1 - j`, its total outgoing edge weight at step `j` equals
`hittingNodeWeight A S x`. -/
theorem hittingLayeredFlow_outgoing_eq [Fintype V] {h : ℕ} {A : Fin h → Set V}
    {P : Finset (Fin h) → V → V → ℝ}
    (hP : ∀ S : Finset (Fin h), S.Nonempty → Sᶜ.Nonempty →
      MeasureTheory.IsDiscreteCoupling (subsetAvgWeight A Sᶜ) (subsetAvgWeight A S) (P S))
    (j : Fin (h - 1)) {S : Finset (Fin h)} (hS : S.card = h - 1 - j.val) (x : V) :
    ∑ v : Finset (Fin h) × V, hittingLayeredFlow A P j (S, x) v =
      hittingNodeWeight A S x := by
  have hSne : S.Nonempty := Finset.card_pos.1 (by omega)
  have hScne : Sᶜ.Nonempty := Finset.card_pos.1 (by
    rw [Finset.card_compl, Fintype.card_fin, hS]; omega)
  rw [Fintype.sum_prod_type_right]
  calc ∑ y : V, ∑ R : Finset (Fin h), hittingLayeredFlow A P j (S, x) (R, y)
      = ∑ y : V, P S x y / (Nat.choose h S.card : ℝ) :=
        Finset.sum_congr rfl fun y _ ↦ sum_hittingLayeredFlow_fst_eq hP j hS x y
    _ = (∑ y : V, P S x y) / (Nat.choose h S.card : ℝ) := (Finset.sum_div _ _ _).symm
    _ = hittingNodeWeight A S x := by rw [(hP S hSne hScne).sum_snd x, hittingNodeWeight_def]

/-- **Incoming flow balance** in the layered transport network: for every vertex `(R, y)` in
layer `q - 1 = h - 2 - j`, its total incoming edge weight at step `j` equals
`hittingNodeWeight A R y`. -/
theorem hittingLayeredFlow_incoming_eq [Fintype V] {h : ℕ} {A : Fin h → Set V}
    {P : Finset (Fin h) → V → V → ℝ}
    (hP : ∀ S : Finset (Fin h), S.Nonempty → Sᶜ.Nonempty →
      MeasureTheory.IsDiscreteCoupling (subsetAvgWeight A Sᶜ) (subsetAvgWeight A S) (P S))
    (j : Fin (h - 1)) {R : Finset (Fin h)} (hR : R.card = h - 2 - j.val) (y : V) :
    ∑ u : Finset (Fin h) × V, hittingLayeredFlow A P j u (R, y) =
      hittingNodeWeight A R y := by
  let q : ℕ := h - 1 - j.val
  have hj := j.isLt
  have hq1 : 1 ≤ q := by omega
  have hqle : q ≤ h - 1 := by omega
  have hRcard : R.card = q - 1 := by omega
  rw [Fintype.sum_prod_type]
  let T : Finset (Finset (Fin h)) :=
    Finset.univ.filter fun S ↦ S.card = q ∧ R ⊆ S ∧ R.card + 1 = S.card
  have hfilt : ∑ S : Finset (Fin h), ∑ x : V, hittingLayeredFlow A P j (S, x) (R, y) =
      ∑ S ∈ T, ∑ x : V, hittingLayeredFlow A P j (S, x) (R, y) := by
    rw [← Finset.sum_subset (Finset.subset_univ T)]
    intro S _ hST
    refine Finset.sum_eq_zero fun x _ ↦ ?_
    have hnot : ¬ (S.card = h - 1 - j.val ∧ R ⊆ S ∧ R.card + 1 = S.card) :=
      fun hc ↦ hST (Finset.mem_filter.2 ⟨Finset.mem_univ S, hc⟩)
    rw [hittingLayeredFlow_def]
    split_ifs with hc
    exacts [absurd hc hnot, rfl]
  have hbij : ∑ S ∈ T, ∑ x : V, hittingLayeredFlow A P j (S, x) (R, y) =
      ∑ i ∈ Rᶜ, ∑ x : V, hittingEdgeWeight A P (insert i R) i x y := by
    symm
    refine Finset.sum_bij (fun i _ ↦ insert i R) ?_ ?_ ?_ ?_
    · intro i hi
      have hiR : i ∉ R := Finset.mem_compl.1 hi
      refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_, Finset.subset_insert i R,
        Finset.card_insert_of_notMem hiR |>.symm⟩
      rw [Finset.card_insert_of_notMem hiR]; omega
    · intro i₁ hi₁ i₂ hi₂ heq
      rcases Finset.mem_insert.1 (heq ▸ Finset.mem_insert_self i₁ R) with rfl | hmemR
      · rfl
      · exact absurd hmemR (Finset.mem_compl.1 hi₁)
    · intro S hS
      simp only [T, Finset.mem_filter, Finset.mem_univ, true_and] at hS
      have hsdiff_card : (S \ R).card = 1 := by rw [Finset.card_sdiff_of_subset hS.2.1]; omega
      obtain ⟨i, hi⟩ := Finset.card_eq_one.1 hsdiff_card
      have hiS : i ∈ S := (Finset.mem_sdiff.1 (hi ▸ Finset.mem_singleton_self i)).1
      have hiR : i ∉ R := (Finset.mem_sdiff.1 (hi ▸ Finset.mem_singleton_self i)).2
      refine ⟨i, Finset.mem_compl.2 hiR, ?_⟩
      ext k; simp only [Finset.mem_insert]
      exact ⟨by rintro (rfl | hkR); exacts [hiS, hS.2.1 hkR], fun hkS ↦
        if hkR : k ∈ R then Or.inr hkR
        else Or.inl (Finset.mem_singleton.1 (hi ▸ Finset.mem_sdiff.2 ⟨hkS, hkR⟩))⟩
    · intro i hi
      have hiR : i ∉ R := Finset.mem_compl.1 hi
      have hcard : (insert i R).card = h - 1 - j.val := by
        rw [Finset.card_insert_of_notMem hiR]; omega
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      simpa only [Finset.erase_insert hiR] using
        (hittingLayeredFlow_erase A P j hcard (Finset.mem_insert_self i R) x y).symm
  rw [hfilt, hbij]
  have hterm : ∀ i ∈ Rᶜ, ∑ x : V, hittingEdgeWeight A P (insert i R) i x y =
      uniformSetWeight (A i) y / ((q : ℝ) * (Nat.choose h q : ℝ)) := fun i hi ↦ by
    have hiR : i ∉ R := Finset.mem_compl.1 hi
    have hcard : (insert i R).card = q := by rw [Finset.card_insert_of_notMem hiR]; omega
    have hcne : (insert i R)ᶜ.Nonempty := Finset.card_pos.1 (by
      rw [Finset.card_compl, Fintype.card_fin, hcard]; omega)
    rw [sum_hittingEdgeWeight_fst (Finset.mem_insert_self i R)
      (hP (insert i R) ⟨i, Finset.mem_insert_self i R⟩ hcne) y, hcard]
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_div]
  have hRccard : (Rᶜ).card = h - (q - 1) := by rw [Finset.card_compl, Fintype.card_fin, hRcard]
  have hcho_idN : Nat.choose h q * q = Nat.choose h (q - 1) * (h - (q - 1)) := by
    have h := Nat.choose_succ_right_eq h (q - 1)
    have hqeq : q - 1 + 1 = q := by omega
    rwa [hqeq] at h
  have hcho_idR : (Nat.choose h q : ℝ) * (q : ℝ) =
      (Nat.choose h (q - 1) : ℝ) * ((Rᶜ).card : ℝ) := by
    rw [hRccard]; exact_mod_cast hcho_idN
  have hqpos : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have hcho_q : (Nat.choose h q : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.choose_pos (by omega)).ne'
  have hcho_q1 : (Nat.choose h (q - 1) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.2 (Nat.choose_pos (by omega)).ne'
  have hRccard_ne : ((Rᶜ).card : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  rw [hittingNodeWeight_def, subsetAvgWeight_def, hRcard]
  field_simp [hqpos, hcho_q, hcho_q1, hRccard_ne]
  have hsym : (q : ℝ) * (Nat.choose h q : ℝ) = ((Rᶜ).card : ℝ) * (Nat.choose h (q - 1) : ℝ) := by
    linarith [mul_comm (Nat.choose h q : ℝ) (q : ℝ),
      mul_comm (Nat.choose h (q - 1) : ℝ) ((Rᶜ).card : ℝ)]
  calc (∑ i ∈ Rᶜ, uniformSetWeight (A i) y) * ((Rᶜ).card : ℝ) * (Nat.choose h (q - 1) : ℝ)
      = (∑ i ∈ Rᶜ, uniformSetWeight (A i) y) * (((Rᶜ).card : ℝ) * (Nat.choose h (q - 1) : ℝ)) := by
        ring
    _ = (∑ i ∈ Rᶜ, uniformSetWeight (A i) y) * ((q : ℝ) * (Nat.choose h q : ℝ)) := by rw [← hsym]
    _ = (∑ i ∈ Rᶜ, uniformSetWeight (A i) y) * (q : ℝ) * (Nat.choose h q : ℝ) := by ring

/-- The depth-`(h - 1)` layered edge-weight function `SimpleGraph.hittingLayeredFlow A P` is a
`Combinatorics.Network.IsLayeredFlow` whenever `P S` is a discrete coupling of
`subsetAvgWeight A Sᶜ` and `subsetAvgWeight A S` for every nonempty proper subset `S`. -/
theorem isLayeredFlow_hittingLayeredFlow [Fintype V] {h : ℕ} {A : Fin h → Set V}
    {P : Finset (Fin h) → V → V → ℝ}
    (hP : ∀ S : Finset (Fin h), S.Nonempty → Sᶜ.Nonempty →
      MeasureTheory.IsDiscreteCoupling (subsetAvgWeight A Sᶜ) (subsetAvgWeight A S) (P S)) :
    Combinatorics.Network.IsLayeredFlow (hittingLayeredFlow A P) := by
  rw [Combinatorics.Network.isLayeredFlow_iff]
  refine ⟨fun j u v ↦ ?_, fun j hj v ↦ ?_⟩
  · rw [hittingLayeredFlow_def]
    split_ifs with hc
    · refine Finset.sum_nonneg fun i _ ↦ ?_
      rw [hittingEdgeWeight_def]
      split_ifs with hpos
      · have hSne : u.1.Nonempty := Finset.card_pos.1 (by omega)
        have hScne : u.1ᶜ.Nonempty := Finset.card_pos.1 (by
          rw [Finset.card_compl, Fintype.card_fin, hc.1]; omega)
        exact div_nonneg
          (mul_nonneg ((hP u.1 hSne hScne).nonneg u.2 v.2) (uniformSetWeight_nonneg (A i) v.2))
          (mul_nonneg (Nat.cast_nonneg _) hpos.le)
      · exact le_rfl
    · exact le_rfl
  · rcases v with ⟨R, y⟩
    have hsucc : (⟨j.val + 1, hj⟩ : Fin (h - 1)).val = j.val + 1 := rfl
    by_cases hR : R.card = h - 2 - j.val
    · rw [hittingLayeredFlow_incoming_eq hP j hR y,
        hittingLayeredFlow_outgoing_eq hP ⟨j.val + 1, hj⟩ (by rw [hsucc, hR]; omega) y]
    · rw [hittingLayeredFlow_incoming_eq_zero A P j hR y,
        hittingLayeredFlow_outgoing_eq_zero A P ⟨j.val + 1, hj⟩ (by rw [hsucc]; omega) y]

/-- The total flow across layer `0` (and hence every layer) of `SimpleGraph.hittingLayeredFlow A P`
equals `1`. -/
theorem layeredFlowTotal_hittingLayeredFlow_eq_one [Fintype V] {h : ℕ} (hh : 3 ≤ h)
    {A : Fin h → Set V} (hA : ∀ i : Fin h, (A i).Nonempty)
    {P : Finset (Fin h) → V → V → ℝ}
    (hP : ∀ S : Finset (Fin h), S.Nonempty → Sᶜ.Nonempty →
      MeasureTheory.IsDiscreteCoupling (subsetAvgWeight A Sᶜ) (subsetAvgWeight A S) (P S)) :
    Combinatorics.Network.layeredFlowTotal (hittingLayeredFlow A P) ⟨0, by omega⟩ = 1 := by
  rw [Combinatorics.Network.layeredFlowTotal_def, Fintype.sum_prod_type]
  let T : Finset (Finset (Fin h)) := Finset.univ.filter fun S ↦ S.card = h - 1
  have hfilt : ∑ S : Finset (Fin h), ∑ x : V, ∑ v : Finset (Fin h) × V,
        hittingLayeredFlow A P ⟨0, by omega⟩ (S, x) v =
      ∑ S ∈ T, ∑ x : V, hittingNodeWeight A S x := by
    rw [← Finset.sum_subset (Finset.subset_univ T)]
    · exact Finset.sum_congr rfl fun S hS ↦ Finset.sum_congr rfl fun x _ ↦
        hittingLayeredFlow_outgoing_eq hP ⟨0, by omega⟩ (by simpa [T] using hS) x
    · intro S _ hST
      exact Finset.sum_eq_zero fun x _ ↦
        hittingLayeredFlow_outgoing_eq_zero A P ⟨0, by omega⟩ (by simpa [T] using hST) x
  have hbij : ∑ S ∈ T, ∑ x : V, hittingNodeWeight A S x =
      ∑ i : Fin h, ∑ x : V, uniformSetWeight (A i) x / (h : ℝ) := by
    symm
    refine Finset.sum_bij (fun i _ ↦ ({i} : Finset (Fin h))ᶜ) ?_ ?_ ?_ ?_
    · intro i _; simp [T, Finset.card_compl]
    · intro i₁ _ i₂ _ heq
      simpa using congrArg compl heq
    · intro S hS
      have hScard : S.card = h - 1 := (Finset.mem_filter.1 hS).2
      obtain ⟨i, hi⟩ := Finset.card_eq_one.1
        (show (Sᶜ).card = 1 by rw [Finset.card_compl, Fintype.card_fin, hScard]; omega)
      exact ⟨i, Finset.mem_univ i, by rw [← hi, compl_compl]⟩
    · intro i _
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      have hcho : Nat.choose h (h - 1) = h := by
        rw [← Nat.choose_symm (by omega : h - 1 ≤ h), show h - (h - 1) = 1 by omega,
          Nat.choose_one_right]
      simp [hittingNodeWeight_def, Finset.card_compl, hcho]
  rw [hfilt, hbij]
  have hhpos : (h : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  calc ∑ i : Fin h, ∑ x : V, uniformSetWeight (A i) x / (h : ℝ)
      = ∑ i : Fin h, (∑ x : V, uniformSetWeight (A i) x) / (h : ℝ) :=
        Finset.sum_congr rfl fun _ _ ↦ (Finset.sum_div _ _ _).symm
    _ = ∑ _i : Fin h, (1 : ℝ) / (h : ℝ) := Finset.sum_congr rfl fun i _ ↦ by
        rw [(isWeightVec_uniformSetWeight (hA i)).sum_eq_one]
    _ = 1 := by simp [hhpos]

end LayeredTransportFlow

/-! ### 4. Harmonic Square-Root Estimate and Connected Hitting-Set Dichotomy -/

section HittingSet

private lemma inv_sqrt_le_two_mul_sqrt_sub (q : ℕ) (hq : 1 ≤ q) :
    (1 : ℝ) / Real.sqrt (q : ℝ) ≤ 2 * (Real.sqrt (q : ℝ) - Real.sqrt ((q - 1 : ℕ) : ℝ)) := by
  have hqpos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.2 (by omega)
  have hrtq : 0 < Real.sqrt (q : ℝ) := Real.sqrt_pos.2 hqpos
  have hrtq1_le : Real.sqrt ((q - 1 : ℕ) : ℝ) ≤ Real.sqrt (q : ℝ) :=
    Real.sqrt_le_sqrt (by exact_mod_cast Nat.sub_le q 1)
  have hsum_pos : 0 < Real.sqrt (q : ℝ) + Real.sqrt ((q - 1 : ℕ) : ℝ) :=
    add_pos_of_pos_of_nonneg hrtq (Real.sqrt_nonneg _)
  have hdiff : (Real.sqrt (q : ℝ) - Real.sqrt ((q - 1 : ℕ) : ℝ)) *
      (Real.sqrt (q : ℝ) + Real.sqrt ((q - 1 : ℕ) : ℝ)) = 1 := by
    have hsub : (q : ℝ) - ((q - 1 : ℕ) : ℝ) = 1 := by rw [Nat.cast_sub hq, Nat.cast_one]; ring
    nlinarith [Real.sq_sqrt hqpos.le, Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) (q - 1)), hsub]
  have hle2 : ((1 : ℝ) / Real.sqrt (q : ℝ)) *
      (Real.sqrt (q : ℝ) + Real.sqrt ((q - 1 : ℕ) : ℝ)) ≤ 2 := by
    rw [one_div, inv_mul_eq_div, div_le_iff₀ hrtq]; linarith
  nlinarith

private lemma sum_inv_sqrt_Icc_le (m : ℕ) :
    ∑ q ∈ Finset.Icc 1 m, (1 : ℝ) / Real.sqrt (q : ℝ) ≤ 2 * Real.sqrt (m : ℝ) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
      ext q; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.sum_insert (by simp : m + 1 ∉ Finset.Icc 1 m)]
    have hstep := inv_sqrt_le_two_mul_sqrt_sub (m + 1) (by omega)
    simp only [Nat.add_sub_cancel] at hstep
    linarith

/-- For every integer `h ≥ 3`, the sum `∑ q ∈ Finset.Icc 1 (h - 1), 1 / √(q * (h - q))` is at
most `4`. -/
theorem sum_inv_sqrt_mul_sub_le_four {h : ℕ} (hh : 3 ≤ h) :
    ∑ q ∈ Finset.Icc 1 (h - 1), (1 : ℝ) / Real.sqrt ((q : ℝ) * ((h : ℝ) - (q : ℝ))) ≤ 4 := by
  let m : ℕ := h / 2
  have hsplit : Finset.Icc 1 (h - 1) = Finset.Icc 1 m ∪ Finset.Icc (m + 1) (h - 1) := by
    ext q; simp only [Finset.mem_Icc, Finset.mem_union]; omega
  have hdisj : Disjoint (Finset.Icc 1 m) (Finset.Icc (m + 1) (h - 1)) := by
    rw [Finset.disjoint_left]; intro q h1 h2; simp only [Finset.mem_Icc] at h1 h2; omega
  have hupper :
      ∑ q ∈ Finset.Icc (m + 1) (h - 1), (1 : ℝ) / Real.sqrt ((q : ℝ) * ((h : ℝ) - (q : ℝ))) ≤
        ∑ q ∈ Finset.Icc 1 m, (1 : ℝ) / Real.sqrt ((q : ℝ) * ((h : ℝ) - (q : ℝ))) := by
    have hsub : (Finset.Icc (m + 1) (h - 1)).image (fun q ↦ h - q) ⊆ Finset.Icc 1 m := by
      intro r hr; obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hr
      simp only [Finset.mem_Icc] at hq ⊢; omega
    calc ∑ q ∈ Finset.Icc (m + 1) (h - 1), (1 : ℝ) / Real.sqrt ((q : ℝ) * ((h : ℝ) - (q : ℝ)))
        = ∑ q ∈ Finset.Icc (m + 1) (h - 1),
            (1 : ℝ) / Real.sqrt (((h - q : ℕ) : ℝ) * ((h : ℝ) - ((h - q : ℕ) : ℝ))) := by
          refine Finset.sum_congr rfl fun q hq ↦ ?_
          rw [Nat.cast_sub (by have := (Finset.mem_Icc.1 hq).2; omega)]; congr 2; ring
      _ = ∑ r ∈ (Finset.Icc (m + 1) (h - 1)).image (fun q ↦ h - q),
            (1 : ℝ) / Real.sqrt ((r : ℝ) * ((h : ℝ) - (r : ℝ))) := by
          symm
          refine Finset.sum_image fun a ha b hb hab ↦ ?_
          simp only [Finset.mem_coe, Finset.mem_Icc] at ha hb
          have ha' : a ≤ h := by omega
          have hb' : b ≤ h := by omega
          omega
      _ ≤ ∑ r ∈ Finset.Icc 1 m, (1 : ℝ) / Real.sqrt ((r : ℝ) * ((h : ℝ) - (r : ℝ))) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity
  have hhpos : (0 : ℝ) < (h : ℝ) := Nat.cast_pos.2 (by omega)
  have hterm : ∀ q ∈ Finset.Icc 1 m,
      (1 : ℝ) / Real.sqrt ((q : ℝ) * ((h : ℝ) - (q : ℝ))) ≤
        Real.sqrt (2 / (h : ℝ)) * ((1 : ℝ) / Real.sqrt (q : ℝ)) := fun q hq ↦ by
    simp only [Finset.mem_Icc] at hq
    have hqpos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.2 (by omega)
    have hq_half : (h : ℝ) / 2 ≤ (h : ℝ) - (q : ℝ) := by
      have : (2 * q : ℝ) ≤ (h : ℝ) := by exact_mod_cast (show 2 * q ≤ h by omega)
      linarith
    have h1 : (1 : ℝ) / Real.sqrt ((q : ℝ) * ((h : ℝ) - (q : ℝ))) ≤
        (1 : ℝ) / Real.sqrt ((q : ℝ) * ((h : ℝ) / 2)) :=
      one_div_le_one_div_of_le (Real.sqrt_pos.2 (by positivity))
        (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hq_half hqpos.le))
    refine h1.trans_eq ?_
    rw [Real.sqrt_mul hqpos.le, Real.sqrt_div (by positivity : (0 : ℝ) ≤ (h : ℝ)),
      Real.sqrt_div (by positivity : (0 : ℝ) ≤ 2)]
    have hrt2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.2 (by norm_num)).ne'
    have hrth : Real.sqrt (h : ℝ) ≠ 0 := (Real.sqrt_pos.2 hhpos).ne'
    have hrtq : Real.sqrt (q : ℝ) ≠ 0 := (Real.sqrt_pos.2 hqpos).ne'
    field_simp [hrt2, hrth, hrtq]
  have h2m_ratio : 2 * (m : ℝ) / (h : ℝ) ≤ 1 := by
    rw [div_le_one hhpos]; exact_mod_cast (show 2 * m ≤ h by omega)
  calc ∑ q ∈ Finset.Icc 1 (h - 1), (1 : ℝ) / Real.sqrt ((q : ℝ) * ((h : ℝ) - (q : ℝ)))
      ≤ 2 * ∑ q ∈ Finset.Icc 1 m, (1 : ℝ) / Real.sqrt ((q : ℝ) * ((h : ℝ) - (q : ℝ))) := by
        rw [hsplit, Finset.sum_union hdisj]; linarith
    _ ≤ 2 * Real.sqrt (2 / (h : ℝ)) * ∑ q ∈ Finset.Icc 1 m, (1 : ℝ) / Real.sqrt (q : ℝ) := by
        have h := mul_le_mul_of_nonneg_left (Finset.sum_le_sum hterm) (by norm_num : (0 : ℝ) ≤ 2)
        rw [← Finset.mul_sum] at h; linarith
    _ ≤ 2 * Real.sqrt (2 / (h : ℝ)) * (2 * Real.sqrt (m : ℝ)) :=
        mul_le_mul_of_nonneg_left (sum_inv_sqrt_Icc_le m) (by positivity)
    _ = 4 * Real.sqrt (2 * (m : ℝ) / (h : ℝ)) := by
        have hmul : Real.sqrt (2 / (h : ℝ)) * Real.sqrt (m : ℝ) =
            Real.sqrt (2 * (m : ℝ) / (h : ℝ)) := by
          rw [← Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 2 / (h : ℝ))]; congr 1; ring
        linarith
    _ ≤ 4 := by
        calc 4 * Real.sqrt (2 * (m : ℝ) / (h : ℝ))
            ≤ 4 * Real.sqrt 1 :=
              mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt h2m_ratio) (by norm_num)
          _ = 4 := by norm_num

/-- Strict numerical bound `1 + 4 * √6 < 11`. -/
theorem one_add_four_mul_sqrt_six_lt_eleven : 1 + 4 * Real.sqrt 6 < 11 := by
  have hsq : (Real.sqrt 6) ^ 2 = 6 := Real.sq_sqrt (by norm_num)
  have hnn : 0 ≤ Real.sqrt 6 := Real.sqrt_nonneg 6
  nlinarith

private lemma exists_drop_step {α : Type*} {n : ℕ} (S : Fin (n + 1) → Finset α) {i : α}
    (h0 : i ∈ S 0) (hlast : i ∉ S (Fin.last n)) :
    ∃ j : Fin n, i ∈ S j.castSucc ∧ i ∉ S j.succ := by
  induction n with
  | zero => exact absurd h0 hlast
  | succ n ih =>
    by_cases h1 : i ∈ S (Fin.last n).castSucc
    · exact ⟨Fin.last n, h1, hlast⟩
    · obtain ⟨j, hj1, hj2⟩ := ih (fun r ↦ S r.castSucc) h0 h1
      exact ⟨j.castSucc, hj1, hj2⟩

private lemma hittingLayeredFlow_pos_path_hits {V : Type*} [Fintype V] {h : ℕ} (hh : 3 ≤ h)
    {A : Fin h → Set V} {P : Finset (Fin h) → V → V → ℝ}
    (hP : ∀ S : Finset (Fin h), S.Nonempty → Sᶜ.Nonempty →
      MeasureTheory.IsDiscreteCoupling (subsetAvgWeight A Sᶜ) (subsetAvgWeight A S) (P S))
    {γ : Fin ((h - 1) + 1) → Finset (Fin h) × V}
    (hγ : ∀ j : Fin (h - 1), 0 < hittingLayeredFlow A P j (γ j.castSucc) (γ j.succ)) :
    ∀ i : Fin h, ∃ r : Fin ((h - 1) + 1), (γ r).2 ∈ A i := by
  have hk : 0 < h - 1 := by omega
  have hstep : ∀ j : Fin (h - 1),
      (γ j.castSucc).1.card = h - 1 - j.val ∧ (γ j.succ).1 ⊆ (γ j.castSucc).1 ∧
      (γ j.succ).1.card + 1 = (γ j.castSucc).1.card ∧
      0 < ∑ k ∈ (γ j.castSucc).1 \ (γ j.succ).1,
        hittingEdgeWeight A P (γ j.castSucc).1 k (γ j.castSucc).2 (γ j.succ).2 := fun j ↦ by
    have hpos := hγ j; rw [hittingLayeredFlow_def] at hpos
    split_ifs at hpos with hc
    · exact ⟨hc.1, hc.2.1, hc.2.2, hpos⟩
    · linarith
  have hcard0 : (γ 0).1.card = h - 1 := by simpa using (hstep ⟨0, hk⟩).1
  have hcard_last : (γ (Fin.last (h - 1))).1.card = 0 := by
    have hst := hstep ⟨h - 2, by omega⟩
    have hsucc : (⟨h - 2, by omega⟩ : Fin (h - 1)).succ = Fin.last (h - 1) := by
      ext; simp; omega
    have h1 : (γ (⟨h - 2, by omega⟩ : Fin (h - 1)).castSucc).1.card = 1 := by
      simpa [show h - 1 - (h - 2) = 1 by omega] using hst.1
    have h2 := hst.2.2.1; rw [hsucc, h1] at h2; omega
  intro i
  by_cases hi0 : i ∈ (γ 0).1
  · have hilast : i ∉ (γ (Fin.last (h - 1))).1 := by rw [Finset.card_eq_zero.1 hcard_last]; simp
    obtain ⟨j, hj1, hj2⟩ := exists_drop_step (fun r ↦ (γ r).1) hi0 hilast
    refine ⟨j.succ, ?_⟩
    have hst := hstep j
    obtain ⟨k, hk_eq⟩ := Finset.card_eq_one.1
      (show ((γ j.castSucc).1 \ (γ j.succ).1).card = 1 by
        rw [Finset.card_sdiff_of_subset hst.2.1]; omega)
    have hik : i = k := Finset.mem_singleton.1 (hk_eq ▸ Finset.mem_sdiff.2 ⟨hj1, hj2⟩)
    subst hik
    have hpos_e : 0 < hittingEdgeWeight A P (γ j.castSucc).1 i (γ j.castSucc).2 (γ j.succ).2 := by
      simpa [hk_eq] using hst.2.2.2
    rw [hittingEdgeWeight_def] at hpos_e
    split_ifs at hpos_e with hsum_pos
    · refine uniformSetWeight_pos_iff.1 ?_
      by_contra hle
      have hzero : uniformSetWeight (A i) (γ j.succ).2 = 0 :=
        le_antisymm (not_lt.1 hle) (uniformSetWeight_nonneg (A i) _)
      rw [hzero, mul_zero, zero_div] at hpos_e; exact lt_irrefl 0 hpos_e
    · linarith
  · refine ⟨0, ?_⟩
    obtain ⟨k, hk_eq⟩ := Finset.card_eq_one.1
      (show ((γ 0).1ᶜ).card = 1 by rw [Finset.card_compl, Fintype.card_fin, hcard0]; omega)
    have hik : i = k := Finset.mem_singleton.1 (hk_eq ▸ Finset.mem_compl.2 hi0)
    subst hik
    have hflow := isLayeredFlow_hittingLayeredFlow hP
    have hout_pos : 0 < ∑ v : Finset (Fin h) × V, hittingLayeredFlow A P ⟨0, hk⟩ (γ 0) v :=
      lt_of_lt_of_le (hγ ⟨0, hk⟩)
        (Finset.single_le_sum (fun v _ ↦ hflow.nonneg ⟨0, hk⟩ (γ 0) v) (Finset.mem_univ _))
    rw [hittingLayeredFlow_outgoing_eq hP ⟨0, hk⟩ (by simpa using hcard0) (γ 0).2,
      hittingNodeWeight_def, hk_eq, subsetAvgWeight_singleton] at hout_pos
    refine uniformSetWeight_pos_iff.1 ?_
    by_contra hle
    have hzero : uniformSetWeight (A i) (γ 0).2 = 0 :=
      le_antisymm (not_lt.1 hle) (uniformSetWeight_nonneg (A i) _)
    rw [hzero, zero_div] at hout_pos; exact lt_irrefl 0 hout_pos

private lemma sum_weighted_dist_eq {V : Type*} [Fintype V] (H : SimpleGraph V)
    {h : ℕ} (hh : 3 ≤ h) {A : Fin h → Set V} {P : Finset (Fin h) → V → V → ℝ}
    (hP : ∀ S : Finset (Fin h), S.Nonempty → Sᶜ.Nonempty →
      MeasureTheory.IsDiscreteCoupling (subsetAvgWeight A Sᶜ) (subsetAvgWeight A S) (P S)) :
    ∑ j : Fin (h - 1), ∑ u : Finset (Fin h) × V, ∑ v : Finset (Fin h) × V,
        (H.dist u.2 v.2 : ℝ) * hittingLayeredFlow A P j u v =
      ∑ q ∈ Finset.Icc 1 (h - 1), (1 / (Nat.choose h q : ℝ)) *
        ∑ S ∈ (Finset.univ : Finset (Finset (Fin h))).filter (fun S ↦ S.card = q),
          ∑ x : V, ∑ y : V, (H.dist x y : ℝ) * P S x y := by
  have hstep : ∀ j : Fin (h - 1),
      ∑ u : Finset (Fin h) × V, ∑ v : Finset (Fin h) × V,
          (H.dist u.2 v.2 : ℝ) * hittingLayeredFlow A P j u v =
        (1 / (Nat.choose h (h - 1 - j.val) : ℝ)) *
          ∑ S ∈ (Finset.univ : Finset (Finset (Fin h))).filter
              (fun S ↦ S.card = h - 1 - j.val),
            ∑ x : V, ∑ y : V, (H.dist x y : ℝ) * P S x y := fun j ↦ by
    let q : ℕ := h - 1 - j.val
    let Ω : Finset (Finset (Fin h)) := Finset.univ.filter fun S ↦ S.card = q
    rw [Fintype.sum_prod_type, ← Finset.sum_subset (Finset.subset_univ Ω)]
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun S hS ↦ ?_
      have hScard : S.card = q := (Finset.mem_filter.1 hS).2
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [Fintype.sum_prod_type_right, Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      dsimp only
      rw [← Finset.mul_sum, sum_hittingLayeredFlow_fst_eq hP j hScard x y, hScard]
      ring
    · intro S _ hS
      refine Finset.sum_eq_zero fun x _ ↦ Finset.sum_eq_zero fun v _ ↦ ?_
      have hnot : ¬ (S.card = h - 1 - j.val ∧ v.1 ⊆ S ∧ v.1.card + 1 = S.card) :=
        fun hc ↦ hS (Finset.mem_filter.2 ⟨Finset.mem_univ S, hc.1⟩)
      have h0 : hittingLayeredFlow A P j (S, x) v = 0 := by
        rw [hittingLayeredFlow_def]
        split_ifs with hc
        · exact absurd hc hnot
        · rfl
      rw [h0, mul_zero]
  rw [Finset.sum_congr rfl fun j _ ↦ hstep j]
  refine Finset.sum_bij (fun j _ ↦ h - 1 - j.val) ?_ ?_ ?_ ?_
  · intro j _; simp only [Finset.mem_Icc]; omega
  · intro j₁ _ j₂ _ heq; ext; omega
  · intro q hq
    simp only [Finset.mem_Icc] at hq
    refine ⟨⟨h - 1 - q, by omega⟩, Finset.mem_univ _, ?_⟩
    dsimp only; omega
  · intro _ _; rfl

private lemma exists_connected_set_containing_seq {V : Type*} (H : SimpleGraph V)
    (hconn : H.Connected) :
    ∀ {n : ℕ} (x : Fin (n + 1) → V),
      ∃ T : Set V, (∀ r : Fin (n + 1), x r ∈ T) ∧ (H.induce T).Connected ∧
        T.ncard ≤ 1 + ∑ j : Fin n, H.dist (x j.castSucc) (x j.succ)
  | 0, x => by
    have : Nonempty ({x 0} : Set V) := ⟨⟨x 0, Set.mem_singleton _⟩⟩
    refine ⟨{x 0}, fun r ↦ ?_, SimpleGraph.Connected.mk fun a b ↦ ?_, by simp⟩
    · rw [Fin.ext (by omega : r.val = (0 : Fin 1).val)]; exact Set.mem_singleton _
    · have hab : a = b := Subtype.ext ((Set.mem_singleton_iff.1 a.2).trans
        (Set.mem_singleton_iff.1 b.2).symm)
      subst hab; exact SimpleGraph.Reachable.refl a
  | n + 1, x => by
    classical
    obtain ⟨T₀, hx₀, hconn₀, hcard₀⟩ :=
      exists_connected_set_containing_seq H hconn (fun r : Fin (n + 1) ↦ x r.castSucc)
    let u : V := x (Fin.last n).castSucc
    let v : V := x (Fin.last (n + 1))
    obtain ⟨p, hp⟩ := hconn.exists_walk_length_eq_dist u v
    let T : Set V := T₀ ∪ {w : V | w ∈ p.support}
    have huT₀ : u ∈ T₀ := hx₀ (Fin.last n)
    have hsupp_cons : p.support = u :: p.support.tail := by
      have hh := (List.cons_head_tail p.support_ne_nil).symm
      rwa [List.head_eq_getElem_zero, p.support_getElem_zero] at hh
    have hT_eq : T = T₀ ∪ (p.support.tail.toFinset : Set V) := by
      ext w
      simp only [T, Set.mem_union, Set.mem_ofPred_eq, Finset.mem_coe, List.mem_toFinset]
      constructor
      · rintro (hw | hw)
        · exact Or.inl hw
        · rw [hsupp_cons, List.mem_cons] at hw
          exact hw.elim (fun h ↦ Or.inl (h ▸ huT₀)) Or.inr
      · exact fun h ↦ h.elim Or.inl (fun hw ↦ Or.inr (List.mem_of_mem_tail hw))
    have hreach_u : ∀ a : T, (H.induce T).Reachable ⟨u, Or.inl huT₀⟩ a := fun a ↦ by
      rcases a with ⟨w, hw | hw⟩
      · obtain ⟨q⟩ := hconn₀ ⟨u, huT₀⟩ ⟨w, hw⟩
        exact ⟨q.map ⟨fun z ↦ (⟨z.1, Or.inl z.2⟩ : T), fun h ↦ h⟩⟩
      · exact ⟨(p.takeUntil w hw).induce T fun _ hz ↦
          Or.inr (p.support_takeUntil_subset_support hw hz)⟩
    have : Nonempty T := ⟨⟨u, Or.inl huT₀⟩⟩
    have hconnT : (H.induce T).Connected :=
      SimpleGraph.Connected.mk fun a b ↦ (hreach_u a).symm.trans (hreach_u b)
    have htail_len : p.support.tail.length = p.length := by
      have hlen := p.length_support; rw [hsupp_cons, List.length_cons] at hlen; omega
    have hcardT : T.ncard ≤ 1 + ∑ j : Fin (n + 1), H.dist (x j.castSucc) (x j.succ) := by
      calc T.ncard
          = (T₀ ∪ (p.support.tail.toFinset : Set V)).ncard := by rw [hT_eq]
        _ ≤ T₀.ncard + (p.support.tail.toFinset : Set V).ncard := Set.ncard_union_le T₀ _
        _ = T₀.ncard + p.support.tail.toFinset.card := by rw [Set.ncard_coe_finset]
        _ ≤ T₀.ncard + p.support.tail.length := Nat.add_le_add_left (List.toFinset_card_le _) _
        _ = T₀.ncard + H.dist u v := by rw [htail_len, hp]
        _ ≤ (1 + ∑ j : Fin n, H.dist (x j.castSucc.castSucc) (x j.succ.castSucc)) + H.dist u v :=
            Nat.add_le_add_right hcard₀ _
        _ = 1 + ∑ j : Fin (n + 1), H.dist (x j.castSucc) (x j.succ) := by
            rw [Fin.sum_univ_castSucc]
            have hlast : (Fin.last n).succ = Fin.last (n + 1) := by ext; simp
            simp only [u, v, hlast, add_assoc]; rfl
    refine ⟨T, fun r ↦ Fin.lastCases (Or.inr p.end_mem_support) (fun r' ↦ Or.inl (hx₀ r')) r,
      hconnT, hcardT⟩

/-- **Connected hitting-set dichotomy.** Let `H` be a connected graph on a finite vertex type `V`,
let `h ≥ 3`, let `ℓ ≥ 1`, and let `A 0, ..., A (h - 1)` be subsets of `V` each of size at least
`|V| / h`. Then either there exists a nonempty set `W ⊆ V` with `|W| ≤ |V| / 2` and
`|N_H(W)| ≤ |W| / ℓ`, or there exists a nonempty connected subset `T ⊆ V` meeting every `A i`
with `|T| ≤ 11 * h * ℓ`. -/
theorem exists_low_expansion_or_connected_hitting_set {V : Type*} [Fintype V]
    (H : SimpleGraph V) (hconn : H.Connected)
    {h : ℕ} (hh : 3 ≤ h) {ℓ : ℝ} (hℓ : 1 ≤ ℓ)
    (A : Fin h → Set V)
    (hA : ∀ i : Fin h, (Fintype.card V : ℝ) / (h : ℝ) ≤ ((A i).ncard : ℝ)) :
    (∃ W : Set V, W.Nonempty ∧
      (W.ncard : ℝ) ≤ (Fintype.card V : ℝ) / 2 ∧
      ((H.externalNeighborSet W).ncard : ℝ) ≤ (W.ncard : ℝ) / ℓ) ∨
    (∃ T : Set V, T.Nonempty ∧ (H.induce T).Connected ∧
      (∀ i : Fin h, (T ∩ A i).Nonempty) ∧
      (T.ncard : ℝ) ≤ 11 * (h : ℝ) * ℓ) := by
  classical
  by_cases hexp : H.HasVertexExpansion ℓ
  · right
    have : Nonempty V := hconn.nonempty
    have hNpos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.2 Fintype.card_pos
    have hhpos : (0 : ℝ) < (h : ℝ) := Nat.cast_pos.2 (by omega)
    have hAne : ∀ i : Fin h, (A i).Nonempty := fun i ↦
      (Set.ncard_pos (Set.toFinite (A i))).1
        (Nat.cast_pos.1 (lt_of_lt_of_le (div_pos hNpos hhpos) (hA i)))
    have hexP : ∀ S : Finset (Fin h), S.Nonempty → Sᶜ.Nonempty →
        ∃ Q : V → V → ℝ,
          MeasureTheory.IsDiscreteCoupling (subsetAvgWeight A Sᶜ) (subsetAvgWeight A S) Q ∧
          ∑ x : V, ∑ y : V, (H.dist x y : ℝ) * Q x y =
            H.graphTransportDist (subsetAvgWeight A Sᶜ) (subsetAvgWeight A S) :=
      fun S hS hSc ↦ H.exists_isDiscreteCoupling_graphTransportDist_eq
        (isWeightVec_subsetAvgWeight hSc fun i _ ↦ hAne i)
        (isWeightVec_subsetAvgWeight hS fun i _ ↦ hAne i)
    let P : Finset (Fin h) → V → V → ℝ := fun S ↦
      if hS : S.Nonempty ∧ Sᶜ.Nonempty then Classical.choose (hexP S hS.1 hS.2) else fun _ _ ↦ 0
    have hP_coup : ∀ S : Finset (Fin h), S.Nonempty → Sᶜ.Nonempty →
        MeasureTheory.IsDiscreteCoupling (subsetAvgWeight A Sᶜ) (subsetAvgWeight A S) (P S) :=
      fun S hS hSc ↦ by
        simp only [P, hS, hSc, and_self, ↓reduceDIte]
        exact (Classical.choose_spec (hexP S hS hSc)).1
    have hP_opt : ∀ S : Finset (Fin h), S.Nonempty → Sᶜ.Nonempty →
        ∑ x : V, ∑ y : V, (H.dist x y : ℝ) * P S x y =
          H.graphTransportDist (subsetAvgWeight A Sᶜ) (subsetAvgWeight A S) :=
      fun S hS hSc ↦ by
        simp only [P, hS, hSc, and_self, ↓reduceDIte]
        exact (Classical.choose_spec (hexP S hS hSc)).2
    have hk : 0 < h - 1 := by omega
    have hflow := isLayeredFlow_hittingLayeredFlow hP_coup
    have htot := layeredFlowTotal_hittingLayeredFlow_eq_one hh hAne hP_coup
    let len : Fin (h - 1) → (Finset (Fin h) × V) → (Finset (Fin h) × V) → ℝ :=
      fun _ u v ↦ (H.dist u.2 v.2 : ℝ)
    obtain ⟨γ, hγ_pos, hγ_len⟩ :=
      hflow.exists_pos_path_length_le_of_total_eq_one hk htot len
    have htotal_len :
        ∑ j : Fin (h - 1), ∑ u : Finset (Fin h) × V, ∑ v : Finset (Fin h) × V,
            len j u v * hittingLayeredFlow A P j u v ≤
          4 * Real.sqrt 6 * (h : ℝ) * ℓ := by
      calc ∑ j : Fin (h - 1), ∑ u : Finset (Fin h) × V, ∑ v : Finset (Fin h) × V,
              len j u v * hittingLayeredFlow A P j u v
          = ∑ q ∈ Finset.Icc 1 (h - 1), (1 / (Nat.choose h q : ℝ)) *
              ∑ S ∈ (Finset.univ : Finset (Finset (Fin h))).filter (fun S ↦ S.card = q),
                H.graphTransportDist (subsetAvgWeight A Sᶜ) (subsetAvgWeight A S) := by
            rw [sum_weighted_dist_eq H hh hP_coup]
            refine Finset.sum_congr rfl fun q hq ↦ ?_
            simp only [Finset.mem_Icc] at hq
            congr 1; refine Finset.sum_congr rfl fun S hS ↦ ?_
            have hScard : S.card = q := (Finset.mem_filter.1 hS).2
            exact hP_opt S (Finset.card_pos.1 (by omega))
              (Finset.card_pos.1 (by rw [Finset.card_compl, Fintype.card_fin, hScard]; omega))
        _ ≤ Real.sqrt 6 * (h : ℝ) * ℓ *
              ∑ q ∈ Finset.Icc 1 (h - 1),
                (1 : ℝ) / Real.sqrt ((q : ℝ) * ((h : ℝ) - (q : ℝ))) := by
            rw [Finset.mul_sum]
            refine Finset.sum_le_sum fun q hq ↦ ?_
            simp only [Finset.mem_Icc] at hq
            have havg := average_graphTransportDist_le H hconn hh hℓ hexp A hA hq.1 hq.2
            simpa only [mul_div_assoc', mul_one] using havg
        _ ≤ 4 * Real.sqrt 6 * (h : ℝ) * ℓ := by
            have h := mul_le_mul_of_nonneg_left (sum_inv_sqrt_mul_sub_le_four hh)
              (by positivity : 0 ≤ Real.sqrt 6 * (h : ℝ) * ℓ)
            linarith
    obtain ⟨T, hT_mem, hT_conn, hT_card⟩ :=
      exists_connected_set_containing_seq H hconn (fun r ↦ (γ r).2)
    have hT_hits : ∀ i : Fin h, (T ∩ A i).Nonempty := fun i ↦ by
      obtain ⟨r, hr⟩ := hittingLayeredFlow_pos_path_hits hh hP_coup hγ_pos i
      exact ⟨(γ r).2, hT_mem r, hr⟩
    have hT_cardR : (T.ncard : ℝ) ≤ 11 * (h : ℝ) * ℓ := by
      have hcast : (T.ncard : ℝ) ≤
          1 + ∑ j : Fin (h - 1), (H.dist (γ j.castSucc).2 (γ j.succ).2 : ℝ) := by
        exact_mod_cast hT_card
      have hhl : (1 : ℝ) ≤ (h : ℝ) * ℓ := by
        have hh3 : (3 : ℝ) ≤ (h : ℝ) := by exact_mod_cast hh
        nlinarith
      nlinarith [hγ_len.trans htotal_len, one_add_four_mul_sqrt_six_lt_eleven]
    exact ⟨T, ⟨(γ 0).2, hT_mem 0⟩, hT_conn, hT_hits, hT_cardR⟩
  · left
    rw [H.hasVertexExpansion_iff ℓ] at hexp
    push Not at hexp
    obtain ⟨W, hWne, hWcard, hWnbr⟩ := hexp
    refine ⟨(W : Set V), hWne, by rwa [Set.ncard_coe_finset], ?_⟩
    rw [← H.coe_externalNeighborFinset W, Set.ncard_coe_finset, Set.ncard_coe_finset]
    exact hWnbr

/-- `[Finite V]` `Nat.card` form of `SimpleGraph.exists_low_expansion_or_connected_hitting_set`. -/
theorem exists_low_expansion_or_connected_hitting_set_natCard {V : Type*} [Finite V]
    (H : SimpleGraph V) (hconn : H.Connected)
    {h : ℕ} (hh : 3 ≤ h) {ℓ : ℝ} (hℓ : 1 ≤ ℓ)
    (A : Fin h → Set V)
    (hA : ∀ i : Fin h, (Nat.card V : ℝ) / (h : ℝ) ≤ ((A i).ncard : ℝ)) :
    (∃ W : Set V, W.Nonempty ∧
      (W.ncard : ℝ) ≤ (Nat.card V : ℝ) / 2 ∧
      ((H.externalNeighborSet W).ncard : ℝ) ≤ (W.ncard : ℝ) / ℓ) ∨
    (∃ T : Set V, T.Nonempty ∧ (H.induce T).Connected ∧
      (∀ i : Fin h, (T ∩ A i).Nonempty) ∧
      (T.ncard : ℝ) ≤ 11 * (h : ℝ) * ℓ) := by
  cases nonempty_fintype V
  simpa only [Nat.card_eq_fintype_card] using
    H.exists_low_expansion_or_connected_hitting_set hconn hh hℓ A
      (by simpa only [Nat.card_eq_fintype_card] using hA)

end HittingSet

end SimpleGraph
end
end Unit334
section Unit335
-- PaperLib.GroupTheory.GeometricGroupTheory.GraphMinor
/- Adapted from formal-papers PaperLib GraphMinor. Copyright (c) 2026 The PaperLib contributors.
Released under Apache 2.0; see formal-papers/LICENSE. -/

/-!
# Connected branch-set graph minors

This Lean 4.33.1 adaptation contains the connected branch-set definition of graph minors,
minor composition and monotonicity, and finite and infinite clique-minor facts needed by
the balanced separator proof. The upstream Wagner-planarity and Hasse-path section is omitted.
-/

section

namespace SimpleGraph

section MinorModel

variable {U W V : Type*}

/-- Let $H$ be a simple graph on $W$ and $G$ a simple graph on $V$. A family of vertex subsets
$B \colon W \to \mathcal{P}(V)$ is a *minor model* of $H$ in $G$ if every branch set $B(u)$ is
nonempty and induces a connected subgraph of $G$, the branch sets are pairwise disjoint, and every
edge $u \sim_H v$ is witnessed by at least one edge of $G$ between $B(u)$ and $B(v)$. -/
def IsMinorModel (H : SimpleGraph W) (G : SimpleGraph V) (B : W → Set V) : Prop :=
  (∀ u, (B u).Nonempty) ∧ (∀ u, (G.induce (B u)).Connected) ∧
    Pairwise (fun u v ↦ Disjoint (B u) (B v)) ∧
    ∀ ⦃u v : W⦄, H.Adj u v → ∃ x ∈ B u, ∃ y ∈ B v, G.Adj x y

/-- Unfolding characterization of `SimpleGraph.IsMinorModel`. -/
@[grind =]
lemma isMinorModel_iff (H : SimpleGraph W) (G : SimpleGraph V) (B : W → Set V) :
    IsMinorModel H G B ↔
      (∀ u, (B u).Nonempty) ∧ (∀ u, (G.induce (B u)).Connected) ∧
        Pairwise (fun u v ↦ Disjoint (B u) (B v)) ∧
        ∀ ⦃u v : W⦄, H.Adj u v → ∃ x ∈ B u, ∃ y ∈ B v, G.Adj x y := Iff.rfl

/-- Every branch set in a minor model is nonempty. -/
theorem IsMinorModel.nonempty {H : SimpleGraph W} {G : SimpleGraph V} {B : W → Set V}
    (h : IsMinorModel H G B) (u : W) : (B u).Nonempty :=
  h.1 u

/-- Every branch set in a minor model induces a connected subgraph of the host graph. -/
theorem IsMinorModel.connected {H : SimpleGraph W} {G : SimpleGraph V} {B : W → Set V}
    (h : IsMinorModel H G B) (u : W) : (G.induce (B u)).Connected :=
  h.2.1 u

/-- Distinct vertices have disjoint branch sets in any minor model. -/
theorem IsMinorModel.disjoint {H : SimpleGraph W} {G : SimpleGraph V} {B : W → Set V}
    (h : IsMinorModel H G B) {u v : W} (hne : u ≠ v) : Disjoint (B u) (B v) :=
  h.2.2.1 hne

/-- Every edge of the pattern graph is witnessed by an edge between the corresponding branch sets
in the host graph. -/
theorem IsMinorModel.exists_adj {H : SimpleGraph W} {G : SimpleGraph V} {B : W → Set V}
    (h : IsMinorModel H G B) {u v : W} (hadj : H.Adj u v) :
    ∃ x ∈ B u, ∃ y ∈ B v, G.Adj x y :=
  h.2.2.2 hadj

/-- A simple graph $H$ on $W$ is a *minor* of a simple graph $G$ on $V$ if there exists a connected
branch-set minor model $B \colon W \to \mathcal{P}(V)$ of $H$ in $G$. -/
def IsMinor (H : SimpleGraph W) (G : SimpleGraph V) : Prop :=
  ∃ B : W → Set V, IsMinorModel H G B

/-- Unfolding characterization of `SimpleGraph.IsMinor`. -/
@[simp, grind =]
lemma isMinor_iff (H : SimpleGraph W) (G : SimpleGraph V) :
    IsMinor H G ↔ ∃ B : W → Set V, IsMinorModel H G B := Iff.rfl

/-- An injective map preserving adjacency exhibits the domain graph as a minor of the codomain
graph via singleton branch sets. -/
theorem IsMinor.of_injective_of_adj {H : SimpleGraph W} {G : SimpleGraph V} {f : W → V}
    (hf : Function.Injective f) (hadj : ∀ ⦃u v : W⦄, H.Adj u v → G.Adj (f u) (f v)) :
    IsMinor H G := by
  refine ⟨fun u ↦ {f u}, fun u ↦ Set.singleton_nonempty (f u), fun u ↦ ?_, ?_, ?_⟩
  · rw [connected_iff]
    exact ⟨Preconnected.of_subsingleton, ⟨⟨f u, Set.mem_singleton (f u)⟩⟩⟩
  · intro u v hne
    exact Set.disjoint_singleton.mpr (hf.ne hne)
  · intro u v huv
    exact ⟨f u, Set.mem_singleton (f u), f v, Set.mem_singleton (f v), hadj huv⟩

private lemma reachable_biUnion_of_walk {H : SimpleGraph W} {G : SimpleGraph V}
    {A : Set W} {B : W → Set V} (hB : IsMinorModel H G B)
    {a₁ a₂ : A} (p : (H.induce A).Walk a₁ a₂)
    {x y : V} (hx : x ∈ B a₁.1) (hy : y ∈ B a₂.1) :
    (G.induce (⋃ w ∈ A, B w)).Reachable
      ⟨x, Set.mem_biUnion a₁.2 hx⟩ ⟨y, Set.mem_biUnion a₂.2 hy⟩ := by
  induction p generalizing x with
  | @nil u =>
    exact ((hB.connected u.1).preconnected ⟨x, hx⟩ ⟨y, hy⟩).map
      (G.induceHomOfLE (Set.subset_biUnion_of_mem u.2)).toHom
  | @cons u v z hadj q ih =>
    obtain ⟨x', hx', y', hy', hadjG⟩ := hB.exists_adj hadj
    have h₁ : (G.induce (⋃ w ∈ A, B w)).Reachable
        ⟨x, Set.mem_biUnion u.2 hx⟩ ⟨x', Set.mem_biUnion u.2 hx'⟩ :=
      ((hB.connected u.1).preconnected ⟨x, hx⟩ ⟨x', hx'⟩).map
        (G.induceHomOfLE (Set.subset_biUnion_of_mem u.2)).toHom
    have h₂ : (G.induce (⋃ w ∈ A, B w)).Adj
        ⟨x', Set.mem_biUnion u.2 hx'⟩ ⟨y', Set.mem_biUnion v.2 hy'⟩ := hadjG
    exact (h₁.trans h₂.reachable).trans (ih hy' hy)

/-- The union of branch sets `⋃ w ∈ A, B w` over any connected induced subgraph `H[A]` induces a
connected subgraph of `G`. -/
theorem IsMinorModel.connected_biUnion {H : SimpleGraph W} {G : SimpleGraph V}
    {B : W → Set V} (hB : IsMinorModel H G B) {A : Set W} (hA : (H.induce A).Connected) :
    (G.induce (⋃ w ∈ A, B w)).Connected := by
  rw [connected_iff]
  obtain ⟨⟨w₀, hw₀⟩⟩ := hA.nonempty
  obtain ⟨x₀, hx₀⟩ := hB.nonempty w₀
  refine ⟨fun ⟨x, hxC⟩ ⟨y, hyC⟩ ↦ ?_, ⟨⟨x₀, Set.mem_biUnion hw₀ hx₀⟩⟩⟩
  rcases Set.mem_iUnion₂.mp hxC with ⟨w₁, hw₁, hx⟩
  rcases Set.mem_iUnion₂.mp hyC with ⟨w₂, hw₂, hy⟩
  obtain ⟨p⟩ := hA.preconnected ⟨w₁, hw₁⟩ ⟨w₂, hw₂⟩
  exact reachable_biUnion_of_walk hB p hx hy

/-- Composition of minor models: if `A` models `F` in `H` and `B` models `H` in `G`, then
`u ↦ ⋃ w ∈ A u, B w` models `F` in `G`. -/
theorem IsMinorModel.comp {F : SimpleGraph U} {H : SimpleGraph W} {G : SimpleGraph V}
    {A : U → Set W} {B : W → Set V} (hA : IsMinorModel F H A) (hB : IsMinorModel H G B) :
    IsMinorModel F G (fun u ↦ ⋃ w ∈ A u, B w) := by
  refine ⟨fun u ↦ ?_, fun u ↦ hB.connected_biUnion (hA.connected u), fun u₁ u₂ hne ↦ ?_,
    fun {_ _} hadjF ↦ ?_⟩
  · obtain ⟨w, hw⟩ := hA.nonempty u
    obtain ⟨x, hx⟩ := hB.nonempty w
    exact ⟨x, Set.mem_biUnion hw hx⟩
  · dsimp only
    rw [Set.disjoint_left]
    intro x hx₁ hx₂
    rcases Set.mem_iUnion₂.mp hx₁ with ⟨w₁, hw₁, hxw₁⟩
    rcases Set.mem_iUnion₂.mp hx₂ with ⟨w₂, hw₂, hxw₂⟩
    by_cases hw : w₁ = w₂
    · subst hw
      exact Set.disjoint_left.mp (hA.disjoint hne) hw₁ hw₂
    · exact Set.disjoint_left.mp (hB.disjoint hw) hxw₁ hxw₂
  · obtain ⟨w₁, hw₁, w₂, hw₂, hadjH⟩ := hA.exists_adj hadjF
    obtain ⟨x, hx, y, hy, hadjG⟩ := hB.exists_adj hadjH
    exact ⟨x, Set.mem_biUnion hw₁ hx, y, Set.mem_biUnion hw₂ hy, hadjG⟩

/-- Transitivity of the graph minor relation: if $F$ is a minor of $H$ and $H$ is a minor of $G$,
then $F$ is a minor of $G$, witnessed by taking connected unions of branch sets. -/
@[trans]
theorem IsMinor.trans {F : SimpleGraph U} {H : SimpleGraph W} {G : SimpleGraph V}
    (hFH : IsMinor F H) (hHG : IsMinor H G) : IsMinor F G :=
  let ⟨_, hA⟩ := hFH; let ⟨_, hB⟩ := hHG; ⟨_, hA.comp hB⟩

end MinorModel

section CliqueMinors

variable {W V : Type*}

/-- A simple graph $G$ *has a $K_k$-minor* (`SimpleGraph.HasCliqueMinor G k`) if the complete
graph `SimpleGraph.completeGraph (Fin k)` is a minor of $G$. -/
def HasCliqueMinor (G : SimpleGraph V) (k : ℕ) : Prop :=
  IsMinor (completeGraph (Fin k)) G

/-- Unfolding characterization of `SimpleGraph.HasCliqueMinor`. -/
@[simp, grind =]
lemma hasCliqueMinor_iff (G : SimpleGraph V) (k : ℕ) :
    G.HasCliqueMinor k ↔ IsMinor (completeGraph (Fin k)) G := Iff.rfl

end CliqueMinors

end SimpleGraph
end
end Unit335
section Unit336
-- PaperLib.Combinatorics.SimpleGraph.BalancedSeparator.SeparatorCore
/- Adapted from formal-papers PaperLib SeparatorCore. Copyright (c) 2026 The PaperLib contributors.
Released under Apache 2.0; see formal-papers/LICENSE. -/

/-!
# Alon–Seymour–Thomas Separator Construction for $K_h$-Minor-Free Graphs

This module formalizes the parameterized Alon–Seymour–Thomas separator framework combined with an
abstract connected hitting-set dichotomy, producing a balanced separator of size at most
$\min\{n, (c + 5) h \sqrt{n}\}$ for any $n$-vertex $K_h$-minor-free graph ($h \ge 3$) satisfying a
connected hitting-set bound with parameter $c \ge 0$:

1. **Balanced separators and heavy components (`PaperLib.SimpleGraph.IsBalancedSeparator`)**:
   definition, `Fintype.card` bridge, monotonicity under supersets, `Set.univ`, and uniqueness of
   any component exceeding $2n/3$ vertices.
2. **Relative external neighborhood and walk-distance balls
   (`PaperLib.SimpleGraph.relExternalNeighborSet`, `PaperLib.SimpleGraph.relNeighborBall`)**:
   membership, monotonicity, subtype-to-ambient transport with `SimpleGraph.externalNeighborSet`,
   connectivity of $G[C \cup B_r(C)]$, and the shell identity
   $N_H(C \cup B_r(C)) = B_{r+1}(C) \setminus B_r(C)$.
3. **Branch-set minor models and separator triple invariants
   (`PaperLib.SimpleGraph.IsSeparatorTriple`)**: clique-minor construction from pairwise-adjacent
   connected branch families, initialization on a heavy component, and the size bound
   $|\mathcal{K}| < h$.
4. **Triple modifications (a)–(c), preservation, and availability**:
   preservation under modifications (a)–(c) for an arbitrary real neighborhood budget `B`,
   vertex-removal bookkeeping $|X| \le |V_{\mathrm{init}} \setminus U| / \ell$, and existence of an
   available modification when $B_0 + 2 h \ell \le B$.
5. **Stopping separator and main conditional bound
   (`PaperLib.SimpleGraph.exists_isBalancedSeparator_of_hitting`)**.

## Main declarations

- `PaperLib.SimpleGraph.IsBalancedSeparator`, `PaperLib.SimpleGraph.isBalancedSeparator_iff`,
  `PaperLib.SimpleGraph.isBalancedSeparator_iff_fintypeCard`,
  `PaperLib.SimpleGraph.isBalancedSeparator_univ`, `PaperLib.SimpleGraph.IsBalancedSeparator.mono`,
  `PaperLib.SimpleGraph.existsUnique_heavy_component_induce`,
  `PaperLib.SimpleGraph.existsUnique_heavy_component`.
- `PaperLib.SimpleGraph.relExternalNeighborSet`,
  `PaperLib.SimpleGraph.mem_relExternalNeighborSet_iff`,
  `PaperLib.SimpleGraph.relExternalNeighborSet_subset_diff`,
  `PaperLib.SimpleGraph.relExternalNeighborSet_mono_left`,
  `PaperLib.SimpleGraph.relExternalNeighborSet_eq_image_externalNeighborSet_induce`,
  `PaperLib.SimpleGraph.ncard_relExternalNeighborSet_eq_induce`,
  `PaperLib.SimpleGraph.hitting_set_on_induce_to_ambient`.
- `PaperLib.SimpleGraph.relNeighborBall`, `PaperLib.SimpleGraph.mem_relNeighborBall_iff`,
  `PaperLib.SimpleGraph.relNeighborBall_subset`, `PaperLib.SimpleGraph.relNeighborBall_zero`,
  `PaperLib.SimpleGraph.relNeighborBall_mono`,
  `PaperLib.SimpleGraph.connected_induce_union_relNeighborBall`,
  `PaperLib.SimpleGraph.relExternalNeighborSet_union_relNeighborBall`.
- `PaperLib.SimpleGraph.isMinor_completeGraph_of_branch_family`,
  `PaperLib.SimpleGraph.isMinor_completeGraph_of_le`, `PaperLib.SimpleGraph.IsSeparatorTriple`,
  `PaperLib.SimpleGraph.isSeparatorTriple_iff`, `PaperLib.SimpleGraph.isSeparatorTriple_init`,
  `PaperLib.SimpleGraph.ncard_lt_of_isSeparatorTriple`,
  `PaperLib.SimpleGraph.ncard_le_sub_one_of_isSeparatorTriple`.
- `PaperLib.SimpleGraph.isSeparatorTriple_step_a`,
  `PaperLib.SimpleGraph.isSeparatorTriple_step_b`,
  `PaperLib.SimpleGraph.isSeparatorTriple_step_c`,
  `PaperLib.SimpleGraph.exists_modification_of_isSeparatorTriple`,
  `PaperLib.SimpleGraph.exists_isBalancedSeparator_of_hitting`.
-/

section

open scoped BigOperators

namespace PaperLib.SimpleGraph

open _root_.SimpleGraph

/-! ### 1. Balanced Separators and Heavy Components -/

section BalancedSeparator

variable {V : Type*}

/-- A vertex subset `S ⊆ V` is a *balanced separator* of a simple graph `G` if every connected
component of `G - S` (`G.induce Sᶜ`) has at most `2 * |V| / 3` vertices. -/
def IsBalancedSeparator (G : SimpleGraph V) (S : Set V) : Prop :=
  ∀ C : (G.induce Sᶜ).ConnectedComponent,
    ((Subtype.val '' C.supp).ncard : ℝ) ≤ 2 * (Nat.card V : ℝ) / 3

/-- Characterization of `PaperLib.SimpleGraph.IsBalancedSeparator`. -/
@[grind =]
lemma isBalancedSeparator_iff (G : SimpleGraph V) (S : Set V) :
    IsBalancedSeparator G S ↔
      ∀ C : (G.induce Sᶜ).ConnectedComponent,
        ((Subtype.val '' C.supp).ncard : ℝ) ≤ 2 * (Nat.card V : ℝ) / 3 := Iff.rfl

/-- Characterization of `PaperLib.SimpleGraph.IsBalancedSeparator` using `Fintype.card`. -/
theorem isBalancedSeparator_iff_fintypeCard [Fintype V] (G : SimpleGraph V) (S : Set V) :
    IsBalancedSeparator G S ↔
      ∀ C : (G.induce Sᶜ).ConnectedComponent,
        ((Subtype.val '' C.supp).ncard : ℝ) ≤ 2 * (Fintype.card V : ℝ) / 3 := by
  simp only [isBalancedSeparator_iff, Nat.card_eq_fintype_card]

/-- The full vertex set `Set.univ` is always a balanced separator. -/
theorem isBalancedSeparator_univ (G : SimpleGraph V) :
    IsBalancedSeparator G Set.univ := fun C ↦ by
  obtain ⟨x, -⟩ := C.nonempty_supp
  exact absurd (Set.mem_univ x.1) x.2

private lemma ncard_le_natCard [Finite V] (S : Set V) : S.ncard ≤ Nat.card V := by
  simpa [Set.ncard_univ] using Set.ncard_le_ncard (Set.subset_univ S) (Set.toFinite _)

private lemma walk_mem_supp {W : Type*} {H : SimpleGraph W} {C : H.ConnectedComponent}
    {a b : W} (p : H.Walk a b) (ha : a ∈ C.supp) :
    ∃ hb : b ∈ C.supp, (H.induce C.supp).Reachable ⟨a, ha⟩ ⟨b, hb⟩ := by
  induction p with
  | nil => exact ⟨ha, .refl _⟩
  | @cons a a' _ hadj _ ih =>
    have ha' : a' ∈ C.supp := by
      rw [C.mem_supp_iff] at ha ⊢
      exact (ConnectedComponent.eq.mpr ⟨hadj.toWalk⟩).symm.trans ha
    obtain ⟨hb, hrb⟩ := ih ha'
    exact ⟨hb, (show (H.induce C.supp).Adj ⟨a, ha⟩ ⟨a', ha'⟩ from hadj).reachable.trans hrb⟩

private lemma connected_induce_supp {W : Type*} (H : SimpleGraph W) (C : H.ConnectedComponent) :
    (H.induce C.supp).Connected := by
  obtain ⟨x₀, hx₀⟩ := C.nonempty_supp
  have : Nonempty C.supp := ⟨⟨x₀, hx₀⟩⟩
  refine ⟨fun ⟨x, hx⟩ ⟨y, hy⟩ ↦ ?_⟩
  obtain ⟨p⟩ := ConnectedComponent.exact
    (((C.mem_supp_iff x).mp hx).trans ((C.mem_supp_iff y).mp hy).symm)
  exact (walk_mem_supp p hx).2

private lemma connected_induce_image_of_induce_connected {G : SimpleGraph V} {U : Set V}
    {T : Set U} (hconn : ((G.induce U).induce T).Connected) :
    (G.induce (Subtype.val '' T)).Connected := by
  obtain ⟨⟨x₀, hx₀⟩⟩ := hconn.nonempty
  have : Nonempty ↑(Subtype.val '' T) := ⟨⟨x₀.1, x₀, hx₀, rfl⟩⟩
  refine ⟨fun ⟨_, x, hx, hux⟩ ⟨_, y, hy, huy⟩ ↦ ?_⟩
  subst hux huy
  obtain ⟨p⟩ := hconn.preconnected ⟨x, hx⟩ ⟨y, hy⟩
  let f : ((G.induce U).induce T) →g (G.induce (Subtype.val '' T)) :=
    { toFun := fun z ↦ ⟨z.1.1, z.1, z.2, rfl⟩, map_rel' := fun h ↦ h }
  exact ⟨p.map f⟩

private lemma connected_induce_image_supp (G : SimpleGraph V) (R : Set V)
    (C : (G.induce R).ConnectedComponent) : (G.induce (Subtype.val '' C.supp)).Connected :=
  connected_induce_image_of_induce_connected (connected_induce_supp (G.induce R) C)

private lemma image_supp_subset (G : SimpleGraph V) (R : Set V)
    (C : (G.induce R).ConnectedComponent) : Subtype.val '' C.supp ⊆ R :=
  fun _ ⟨x, _, hx⟩ ↦ hx ▸ x.2

private lemma mem_image_supp_of_adj {G : SimpleGraph V} {R : Set V}
    {C : (G.induce R).ConnectedComponent} {u v : V}
    (hu : u ∈ Subtype.val '' C.supp) (hvR : v ∈ R) (hadj : G.Adj u v) :
    v ∈ Subtype.val '' C.supp := by
  rcases hu with ⟨x, hx, rfl⟩
  refine ⟨⟨v, hvR⟩, ?_, rfl⟩
  rw [C.mem_supp_iff] at hx ⊢
  exact (ConnectedComponent.eq.mpr ⟨(show (G.induce R).Adj x ⟨v, hvR⟩ from hadj).toWalk⟩).symm.trans
    hx

private lemma ncard_image_supp_le_of_subset_induce [Finite V] {G : SimpleGraph V}
    {R₁ R₂ : Set V} {C : (G.induce R₁).ConnectedComponent}
    (hsub : Subtype.val '' C.supp ⊆ R₂)
    (hR₂ : ∀ D : (G.induce R₂).ConnectedComponent,
      ((Subtype.val '' D.supp).ncard : ℝ) ≤ 2 * (Nat.card V : ℝ) / 3) :
    ((Subtype.val '' C.supp).ncard : ℝ) ≤ 2 * (Nat.card V : ℝ) / 3 := by
  obtain ⟨x₀, hx₀⟩ := C.nonempty_supp
  let D : (G.induce R₂).ConnectedComponent :=
    (G.induce R₂).connectedComponentMk ⟨x₀.1, hsub ⟨x₀, hx₀, rfl⟩⟩
  have hImg : Subtype.val '' C.supp ⊆ Subtype.val '' D.supp := by
    rintro _ ⟨y, hy, rfl⟩
    obtain ⟨p⟩ := (connected_induce_image_supp G R₁ C).preconnected
      ⟨x₀.1, x₀, hx₀, rfl⟩ ⟨y.1, y, hy, rfl⟩
    have hreach : (G.induce R₂).Reachable ⟨x₀.1, hsub ⟨x₀, hx₀, rfl⟩⟩ ⟨y.1, hsub ⟨y, hy, rfl⟩⟩ :=
      ⟨p.map (G.induceHomOfLE hsub).toHom⟩
    exact ⟨⟨y.1, hsub ⟨y, hy, rfl⟩⟩,
      (D.mem_supp_iff _).mpr (ConnectedComponent.eq.mpr hreach.symm), rfl⟩
  exact (Nat.cast_le.mpr (Set.ncard_le_ncard hImg (Set.toFinite _))).trans (hR₂ D)

private lemma not_disjoint_of_gt_two_thirds [Finite V] {A B : Set V}
    (hA : 2 * (Nat.card V : ℝ) / 3 < (A.ncard : ℝ))
    (hB : 2 * (Nat.card V : ℝ) / 3 < (B.ncard : ℝ)) : ¬ Disjoint A B := by
  intro hdisj
  have hsum : (A.ncard : ℝ) + (B.ncard : ℝ) ≤ (Nat.card V : ℝ) := by
    have hc : A.ncard + B.ncard ≤ Nat.card V := by
      rw [← Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _)]
      exact ncard_le_natCard _
    exact_mod_cast hc
  have hn : (0 : ℝ) ≤ (Nat.card V : ℝ) := Nat.cast_nonneg _
  linarith

/-- If the empty set is not a balanced separator of a finite graph `G`, then `G` has a unique
connected component with strictly more than `2 * |V| / 3` vertices. -/
theorem existsUnique_heavy_component [Finite V] (G : SimpleGraph V)
    (hnot : ¬ IsBalancedSeparator G ∅) :
    ∃! C : G.ConnectedComponent, 2 * (Nat.card V : ℝ) / 3 < (C.supp.ncard : ℝ) := by
  have hex : ∃ C : G.ConnectedComponent, 2 * (Nat.card V : ℝ) / 3 < (C.supp.ncard : ℝ) := by
    rw [isBalancedSeparator_iff] at hnot
    push Not at hnot
    obtain ⟨C₀, hC₀⟩ := hnot
    obtain ⟨x₀, hx₀⟩ := C₀.nonempty_supp
    refine ⟨G.connectedComponentMk x₀.1, lt_of_lt_of_le hC₀ ?_⟩
    have hsub : Subtype.val '' C₀.supp ⊆ (G.connectedComponentMk x₀.1).supp := by
      rintro _ ⟨y, hy, rfl⟩
      have hreach : (G.induce (∅ : Set V)ᶜ).Reachable x₀ y :=
        ConnectedComponent.exact
          (((C₀.mem_supp_iff x₀).mp hx₀).trans ((C₀.mem_supp_iff y).mp hy).symm)
      exact (ConnectedComponent.mem_supp_iff _ _).mpr
        (ConnectedComponent.eq.mpr (hreach.map (Embedding.induce _).toHom).symm)
    exact_mod_cast Set.ncard_le_ncard hsub (Set.toFinite _)
  obtain ⟨C₀, hC₀⟩ := hex
  refine ⟨C₀, hC₀, fun C₁ hC₁ ↦ by_contra fun hne ↦ not_disjoint_of_gt_two_thirds hC₁ hC₀ ?_⟩
  exact Set.disjoint_left.mpr fun x hx₁ hx₀ ↦
    hne (((C₁.mem_supp_iff x).mp hx₁).symm.trans ((C₀.mem_supp_iff x).mp hx₀))

end BalancedSeparator

/-! ### 2. Relative External Neighborhood and Distance Balls -/

section RelativeNeighborhood

variable {V : Type*}

/-- The *relative external neighborhood* $N_H(U)$ of a vertex set `U` inside an induced vertex set
`H`: all vertices in `H \ U` that have a neighbor in `U` in `G`. -/
def relExternalNeighborSet (G : SimpleGraph V) (H U : Set V) : Set V :=
  {v ∈ H \ U | ∃ u ∈ U, G.Adj u v}

/-- Membership characterization for `PaperLib.SimpleGraph.relExternalNeighborSet`. -/
@[grind =]
lemma mem_relExternalNeighborSet_iff {G : SimpleGraph V} {H U : Set V} {v : V} :
    v ∈ relExternalNeighborSet G H U ↔ v ∈ H ∧ v ∉ U ∧ ∃ u ∈ U, G.Adj u v := by
  simp only [relExternalNeighborSet, Set.mem_sep_iff, Set.mem_sdiff, and_assoc]

/-- Monotonicity of `PaperLib.SimpleGraph.relExternalNeighborSet` in the ambient induced set. -/
theorem relExternalNeighborSet_mono_left {G : SimpleGraph V} {H₁ H₂ U : Set V} (h : H₁ ⊆ H₂) :
    relExternalNeighborSet G H₁ U ⊆ relExternalNeighborSet G H₂ U := by
  intro v hv
  rcases mem_relExternalNeighborSet_iff.mp hv with ⟨hvH, hvU, u, hu, hadj⟩
  exact mem_relExternalNeighborSet_iff.mpr ⟨h hvH, hvU, u, hu, hadj⟩

/-- For `U ⊆ H`, `relExternalNeighborSet G H U` is the subtype image of
`(G.induce H).externalNeighborSet {x : H | x.1 ∈ U}`. -/
theorem relExternalNeighborSet_eq_image_externalNeighborSet_induce (G : SimpleGraph V)
    {H U : Set V} (hU : U ⊆ H) :
    relExternalNeighborSet G H U =
      Subtype.val '' ((G.induce H).externalNeighborSet {x : H | x.1 ∈ U}) := by
  ext v
  simp only [mem_relExternalNeighborSet_iff, Set.mem_image]
  constructor
  · rintro ⟨hvH, hvU, u, hu, hadj⟩
    refine ⟨⟨v, hvH⟩, (mem_externalNeighborSet_iff (G := G.induce H)).mpr ⟨hvU, ?_⟩, rfl⟩
    exact ⟨⟨u, hU hu⟩, hu, hadj⟩
  · rintro ⟨⟨_, hvH⟩, hmem, rfl⟩
    obtain ⟨hvU, ⟨u, _⟩, hu, hadj⟩ := (mem_externalNeighborSet_iff (G := G.induce H)).mp hmem
    exact ⟨hvH, hvU, u, hu, hadj⟩

/-- Cardinality bridge between `PaperLib.SimpleGraph.relExternalNeighborSet` and
`SimpleGraph.externalNeighborSet` on the induced subgraph `G.induce H`. -/
theorem ncard_relExternalNeighborSet_eq_induce (G : SimpleGraph V) {H U : Set V} (hU : U ⊆ H) :
    (relExternalNeighborSet G H U).ncard =
      ((G.induce H).externalNeighborSet {x : H | x.1 ∈ U}).ncard := by
  rw [relExternalNeighborSet_eq_image_externalNeighborSet_induce G hU,
    Set.ncard_image_of_injective _ Subtype.val_injective]

/-- Transport a hitting-set / low-expansion dichotomy stated on the subtype `G.induce U` with
hitting-set budget `B` to the ambient vertex set `U : Set V` using
`PaperLib.SimpleGraph.relExternalNeighborSet`. -/
theorem hitting_set_on_induce_to_ambient {G : SimpleGraph V} {h : ℕ} {ℓ B : ℝ}
    {U : Set V}
    (hsub : ∀ (A : Fin h → Set U),
      (∀ i : Fin h, (Nat.card U : ℝ) / (h : ℝ) ≤ ((A i).ncard : ℝ)) →
      (∃ W : Set U, W.Nonempty ∧ (W.ncard : ℝ) ≤ (Nat.card U : ℝ) / 2 ∧
        (((G.induce U).externalNeighborSet W).ncard : ℝ) ≤ (W.ncard : ℝ) / ℓ) ∨
      (∃ T₀ : Set U, T₀.Nonempty ∧ ((G.induce U).induce T₀).Connected ∧
        (∀ i : Fin h, (T₀ ∩ A i).Nonempty) ∧ (T₀.ncard : ℝ) ≤ B)) :
    ∀ (A : Fin h → Set V),
      (∀ i : Fin h, A i ⊆ U) →
      (∀ i : Fin h, (U.ncard : ℝ) / (h : ℝ) ≤ ((A i).ncard : ℝ)) →
      (∃ W : Set V, W.Nonempty ∧ W ⊆ U ∧ (W.ncard : ℝ) ≤ (U.ncard : ℝ) / 2 ∧
        ((relExternalNeighborSet G U W).ncard : ℝ) ≤ (W.ncard : ℝ) / ℓ) ∨
      (∃ T₀ : Set V, T₀.Nonempty ∧ T₀ ⊆ U ∧ (G.induce T₀).Connected ∧
        (∀ i : Fin h, (T₀ ∩ A i).Nonempty) ∧ (T₀.ncard : ℝ) ≤ B) := by
  intro A hAsub hAcard
  let A' : Fin h → Set U := fun i ↦ {x : U | x.1 ∈ A i}
  have hUcard : Nat.card U = U.ncard := Nat.card_coe_set_eq U
  have hA'card : ∀ i, (A' i).ncard = (A i).ncard := fun i ↦ by
    have hEq : Subtype.val '' A' i = A i := by
      ext v
      exact ⟨fun ⟨x, hx, hxv⟩ ↦ hxv ▸ hx, fun hv ↦ ⟨⟨v, hAsub i hv⟩, hv, rfl⟩⟩
    rw [← hEq, Set.ncard_image_of_injective _ Subtype.val_injective]
  rcases hsub A' (fun i ↦ by rw [hUcard, hA'card i]; exact hAcard i) with
    ⟨W, hWne, hWcard, hWnbr⟩ | ⟨T₀, hTne, hTconn, hThit, hTcard⟩
  · left
    have hWsub : Subtype.val '' W ⊆ U := fun _ ⟨x, _, hx⟩ ↦ hx ▸ x.2
    have hWeq : {x : U | x.1 ∈ Subtype.val '' W} = W := by
      ext x
      exact ⟨fun ⟨y, hy, hxy⟩ ↦ Subtype.ext hxy ▸ hy, fun hx ↦ ⟨x, hx, rfl⟩⟩
    refine ⟨Subtype.val '' W, hWne.image _, hWsub, ?_, ?_⟩
    · rwa [Set.ncard_image_of_injective _ Subtype.val_injective, ← hUcard]
    · rw [ncard_relExternalNeighborSet_eq_induce G hWsub, hWeq,
        Set.ncard_image_of_injective _ Subtype.val_injective]
      exact hWnbr
  · right
    refine ⟨Subtype.val '' T₀, hTne.image _, fun _ ⟨x, _, hx⟩ ↦ hx ▸ x.2,
      connected_induce_image_of_induce_connected hTconn, ?_, ?_⟩
    · intro i
      obtain ⟨x, hxT, hxA⟩ := hThit i
      exact ⟨x.1, ⟨x, hxT, rfl⟩, hxA⟩
    · rwa [Set.ncard_image_of_injective _ Subtype.val_injective]

/-- The `r`-step walk-distance ball $B_r(C)$ inside `G[U]` around the relative external
neighborhood `relExternalNeighborSet G U C`. -/
def relNeighborBall (G : SimpleGraph V) (U C : Set V) (r : ℕ) : Set V :=
  {v : V | ∃ (hv : v ∈ U), ∃ (u : V) (hu : u ∈ relExternalNeighborSet G U C),
    ∃ p : (G.induce U).Walk ⟨u, (mem_relExternalNeighborSet_iff.mp hu).1⟩ ⟨v, hv⟩,
      p.length ≤ r}

/-- Membership characterization for `PaperLib.SimpleGraph.relNeighborBall`. -/
@[grind =]
lemma mem_relNeighborBall_iff {G : SimpleGraph V} {U C : Set V} {r : ℕ} {v : V} :
    v ∈ relNeighborBall G U C r ↔
      ∃ (hv : v ∈ U), ∃ (u : V) (hu : u ∈ relExternalNeighborSet G U C),
        ∃ p : (G.induce U).Walk ⟨u, (mem_relExternalNeighborSet_iff.mp hu).1⟩ ⟨v, hv⟩,
          p.length ≤ r := Iff.rfl

/-- Every distance ball `relNeighborBall G U C r` is contained in `U`. -/
theorem relNeighborBall_subset (G : SimpleGraph V) (U C : Set V) (r : ℕ) :
    relNeighborBall G U C r ⊆ U := fun _ ⟨hv, _⟩ ↦ hv

/-- At radius `0`, `relNeighborBall G U C 0` equals `relExternalNeighborSet G U C`. -/
@[simp]
theorem relNeighborBall_zero (G : SimpleGraph V) (U C : Set V) :
    relNeighborBall G U C 0 = relExternalNeighborSet G U C := by
  ext v
  simp only [mem_relNeighborBall_iff, Nat.le_zero]
  constructor
  · rintro ⟨hv, u, hu, p, hp⟩
    cases Walk.eq_of_length_eq_zero hp
    exact hu
  · intro hv
    exact ⟨(mem_relExternalNeighborSet_iff.mp hv).1, v, hv, .nil, rfl⟩

/-- Monotonicity of `PaperLib.SimpleGraph.relNeighborBall` in the radius. -/
theorem relNeighborBall_mono (G : SimpleGraph V) (U C : Set V) {r₁ r₂ : ℕ} (hr : r₁ ≤ r₂) :
    relNeighborBall G U C r₁ ⊆ relNeighborBall G U C r₂ := fun _ ⟨hv, u, hu, p, hp⟩ ↦
  ⟨hv, u, hu, p, hp.trans hr⟩

/-- If `C` induces a connected subgraph of `G`, then `C ∪ relNeighborBall G U C r` induces a
connected subgraph of `G`. -/
theorem connected_induce_union_relNeighborBall {G : SimpleGraph V} {U C : Set V}
    (hC : (G.induce C).Connected) (r : ℕ) :
    (G.induce (C ∪ relNeighborBall G U C r)).Connected := by
  obtain ⟨⟨c₀, hc₀⟩⟩ := hC.nonempty
  have : Nonempty ↑(C ∪ relNeighborBall G U C r) := ⟨⟨c₀, Or.inl hc₀⟩⟩
  have hreach_C : ∀ {c : V} (hc : c ∈ C),
      (G.induce (C ∪ relNeighborBall G U C r)).Reachable ⟨c₀, Or.inl hc₀⟩ ⟨c, Or.inl hc⟩ :=
    fun {c} hc ↦
      (hC.preconnected ⟨c₀, hc₀⟩ ⟨c, hc⟩).map (G.induceHomOfLE Set.subset_union_left).toHom
  have hwalk : ∀ {a b : U} (q : (G.induce U).Walk a b) (k : ℕ),
      q.length ≤ k → k ≤ r → (ha : a.1 ∈ relNeighborBall G U C (r - k)) →
      (G.induce (C ∪ relNeighborBall G U C r)).Reachable
        ⟨c₀, Or.inl hc₀⟩ ⟨a.1, Or.inr (relNeighborBall_mono G U C (Nat.sub_le r k) ha)⟩ →
      ∀ hb : b.1 ∈ relNeighborBall G U C r,
        (G.induce (C ∪ relNeighborBall G U C r)).Reachable ⟨c₀, Or.inl hc₀⟩ ⟨b.1, Or.inr hb⟩ := by
    intro a b q
    induction q with
    | nil => intro _ _ _ _ hr_a _; exact hr_a
    | @cons a a' b hadj q' ih =>
      intro k hq hk ha hr_a hb
      simp only [Walk.length_cons] at hq
      have ha' : a'.1 ∈ relNeighborBall G U C (r - (k - 1)) := by
        rcases ha with ⟨_, u₀, hu₀, p₀, hp₀⟩
        exact ⟨a'.2, u₀, hu₀, p₀.concat hadj, by simp only [Walk.length_concat]; omega⟩
      have hadj' : (G.induce (C ∪ relNeighborBall G U C r)).Adj
          ⟨a.1, Or.inr (relNeighborBall_mono G U C (Nat.sub_le r k) ha)⟩
          ⟨a'.1, Or.inr (relNeighborBall_mono G U C (Nat.sub_le r (k - 1)) ha')⟩ := hadj
      exact ih (k - 1) (by omega) (by omega) ha' (hr_a.trans hadj'.reachable) hb
  have hto : ∀ z : ↑(C ∪ relNeighborBall G U C r),
      (G.induce (C ∪ relNeighborBall G U C r)).Reachable ⟨c₀, Or.inl hc₀⟩ z := by
    rintro ⟨v, hvC | hvB⟩
    · exact hreach_C hvC
    · rcases hvB with ⟨hvU, u, hu, p, hp⟩
      obtain ⟨_, _, c, hc, hcu⟩ := mem_relExternalNeighborSet_iff.mp hu
      have hu0 : u ∈ relNeighborBall G U C (r - r) := by simpa using hu
      have hcu' : (G.induce (C ∪ relNeighborBall G U C r)).Adj
          ⟨c, Or.inl hc⟩ ⟨u, Or.inr (relNeighborBall_mono G U C (Nat.sub_le r r) hu0)⟩ := hcu
      exact hwalk p r hp le_rfl hu0 ((hreach_C hc).trans hcu'.reachable) ⟨hvU, u, hu, p, hp⟩
  exact ⟨fun x y ↦ (hto x).symm.trans (hto y)⟩

private lemma exists_adj_of_walk_le_succ {W : Type*} {H : SimpleGraph W} {r : ℕ}
    {a b : W} (q : H.Walk a b) (hq : q.length ≤ r + 1) (hne : a ≠ b) :
    ∃ w : W, H.Adj w a ∧ ∃ q' : H.Walk b w, q'.length ≤ r := by
  cases q with
  | nil => exact absurd rfl hne
  | @cons _ w _ hadj q' =>
    simp only [Walk.length_cons] at hq
    exact ⟨w, hadj.symm, q'.reverse, by simpa using Nat.le_of_succ_le_succ hq⟩

/-- Exact shell identity: when `C ⊆ Uᶜ`, the relative external neighborhood of `C ∪ B_r(C)` in
`G[U]` equals `B_{r+1}(C) \ B_r(C)`. -/
theorem relExternalNeighborSet_union_relNeighborBall {G : SimpleGraph V} {U C : Set V}
    (hCU : C ⊆ Uᶜ) (r : ℕ) :
    relExternalNeighborSet G U (C ∪ relNeighborBall G U C r) =
      relNeighborBall G U C (r + 1) \ relNeighborBall G U C r := by
  ext v
  simp only [mem_relExternalNeighborSet_iff, Set.mem_union, not_or, Set.mem_sdiff]
  constructor
  · rintro ⟨hvU, ⟨hvC, hvBr⟩, w, hwC | ⟨hwU, u, hu, p, hp⟩, hwv⟩
    · exfalso
      have hvN : v ∈ relExternalNeighborSet G U C :=
        mem_relExternalNeighborSet_iff.mpr ⟨hvU, hvC, w, hwC, hwv⟩
      exact hvBr (relNeighborBall_mono G U C (Nat.zero_le r) (by simpa using hvN))
    · exact ⟨⟨hvU, u, hu, p.concat (show (G.induce U).Adj ⟨w, hwU⟩ ⟨v, hvU⟩ from hwv),
        by simp only [Walk.length_concat]; omega⟩, hvBr⟩
  · rintro ⟨⟨hvU, u, hu, p, hp⟩, hvBr⟩
    refine ⟨hvU, ⟨fun h ↦ hCU h hvU, hvBr⟩, ?_⟩
    have hne : (⟨v, hvU⟩ : U) ≠ ⟨u, (mem_relExternalNeighborSet_iff.mp hu).1⟩ := fun hEq ↦ by
      have : v = u := congrArg Subtype.val hEq
      subst this
      exact hvBr (relNeighborBall_mono G U C (Nat.zero_le r) (by simpa using hu))
    obtain ⟨w, hadj, q, hq⟩ := exists_adj_of_walk_le_succ p.reverse (by simpa using hp) hne
    exact ⟨w.1, Or.inr ⟨w.2, u, hu, q, hq⟩, hadj⟩

end RelativeNeighborhood

/-! ### 3. Branch-Set Minor Models and Separator Triple Invariants -/

section SeparatorTriple

variable {V : Type*}

/-- Any finite pairwise-disjoint family `K` of nonempty connected vertex sets in `G` with an edge
between every pair of distinct members forms a complete minor `K_{|K|}` in `G`. -/
theorem isMinor_completeGraph_of_branch_family [Finite V] {G : SimpleGraph V} {K : Set (Set V)}
    (hne : ∀ C ∈ K, C.Nonempty) (hconn : ∀ C ∈ K, (G.induce C).Connected)
    (hdisj : K.PairwiseDisjoint id)
    (hadj : ∀ C ∈ K, ∀ C' ∈ K, C ≠ C' → ∃ x ∈ C, ∃ y ∈ C', G.Adj x y) :
    IsMinor (completeGraph (Fin K.ncard)) G := by
  let e : Fin K.ncard ≃ K := (Finite.equivFinOfCardEq (Nat.card_coe_set_eq K)).symm
  rw [isMinor_iff]
  refine ⟨fun i ↦ (e i).1, (isMinorModel_iff _ _ _).mpr
    ⟨fun i ↦ hne _ (e i).2, fun i ↦ hconn _ (e i).2, ?_, ?_⟩⟩
  · exact fun i j hij ↦ hdisj (e i).2 (e j).2 (fun hEq ↦ hij (e.injective (Subtype.ext hEq)))
  · exact fun i j hij ↦ hadj _ (e i).2 _ (e j).2 (fun hEq ↦ hij (e.injective (Subtype.ext hEq)))

/-- Monotonicity of complete-graph minors in the clique order. -/
theorem isMinor_completeGraph_of_le {G : SimpleGraph V} {m k : ℕ} (hmk : m ≤ k)
    (hk : IsMinor (completeGraph (Fin k)) G) : IsMinor (completeGraph (Fin m)) G :=
  (IsMinor.of_injective_of_adj (f := Fin.castLE hmk) (Fin.castLE_injective hmk)
    fun _ _ hne ↦ (Fin.castLE_injective hmk).ne hne).trans hk

/-- The Alon–Seymour–Thomas separator invariants (i)–(iii) for a triple `(U, X, K)` in a finite
graph `G` with neighborhood budget `B` and scale `ℓ`: `G[U]` is connected with
`|U| > 2 * |V| / 3`, `X ⊆ Uᶜ`, (i) `K` is a pairwise-disjoint, pairwise-adjacent family of
nonempty connected subsets of `(U ∪ X)ᶜ` meeting `N_G(U)`, (ii) every edge leaving `U` enters
`X ∪ ⋃₀ K`, and (iii) every `C ∈ K` satisfies `min |C| |N_{G[U]}(C)| ≤ B + |C| / ℓ`. -/
def IsSeparatorTriple (G : SimpleGraph V) (B ℓ : ℝ)
    (U X : Set V) (K : Set (Set V)) : Prop :=
  (G.induce U).Connected ∧
    2 * (Nat.card V : ℝ) / 3 < (U.ncard : ℝ) ∧
    X ⊆ Uᶜ ∧
    (∀ C ∈ K, C.Nonempty ∧ C ⊆ (U ∪ X)ᶜ ∧ (G.induce C).Connected ∧
      (relExternalNeighborSet G U C).Nonempty) ∧
    K.PairwiseDisjoint id ∧
    (∀ C ∈ K, ∀ C' ∈ K, C ≠ C' → ∃ x ∈ C, ∃ y ∈ C', G.Adj x y) ∧
    (∀ u ∈ U, ∀ v ∉ U, G.Adj u v → v ∈ X ∪ ⋃₀ K) ∧
    (∀ C ∈ K, min (C.ncard : ℝ) ((relExternalNeighborSet G U C).ncard : ℝ) ≤
      B + (C.ncard : ℝ) / ℓ)

/-- Unfolding characterization of `PaperLib.SimpleGraph.IsSeparatorTriple`. -/
@[grind =]
lemma isSeparatorTriple_iff (G : SimpleGraph V) (B ℓ : ℝ)
    (U X : Set V) (K : Set (Set V)) :
    IsSeparatorTriple G B ℓ U X K ↔
      (G.induce U).Connected ∧ 2 * (Nat.card V : ℝ) / 3 < (U.ncard : ℝ) ∧ X ⊆ Uᶜ ∧
        (∀ C ∈ K, C.Nonempty ∧ C ⊆ (U ∪ X)ᶜ ∧ (G.induce C).Connected ∧
          (relExternalNeighborSet G U C).Nonempty) ∧
        K.PairwiseDisjoint id ∧
        (∀ C ∈ K, ∀ C' ∈ K, C ≠ C' → ∃ x ∈ C, ∃ y ∈ C', G.Adj x y) ∧
        (∀ u ∈ U, ∀ v ∉ U, G.Adj u v → v ∈ X ∪ ⋃₀ K) ∧
        (∀ C ∈ K, min (C.ncard : ℝ) ((relExternalNeighborSet G U C).ncard : ℝ) ≤
          B + (C.ncard : ℝ) / ℓ) := Iff.rfl

/-- Initialization of the separator triple on a connected component `C` of `G` with more than
`2 * |V| / 3` vertices. -/
theorem isSeparatorTriple_init {G : SimpleGraph V} {B ℓ : ℝ}
    {C : G.ConnectedComponent} (hC : 2 * (Nat.card V : ℝ) / 3 < (C.supp.ncard : ℝ)) :
    IsSeparatorTriple G B ℓ C.supp ∅ ∅ := by
  refine (isSeparatorTriple_iff _ _ _ _ _ _).mpr ⟨connected_induce_supp G C, hC,
    Set.empty_subset _, by simp, by simp, by simp, ?_, by simp⟩
  intro u hu v hv hadj
  exfalso
  apply hv
  rw [C.mem_supp_iff] at hu ⊢
  exact (ConnectedComponent.eq.mpr ⟨hadj.toWalk⟩).symm.trans hu

/-- In a $K_h$-minor-free graph, the branch family `K` of any separator triple has strictly fewer
than `h` members. -/
theorem ncard_lt_of_isSeparatorTriple [Finite V] {G : SimpleGraph V} {h : ℕ} {B ℓ : ℝ}
    {U X : Set V} {K : Set (Set V)}
    (hfree : ¬ IsMinor (completeGraph (Fin h)) G) (htrip : IsSeparatorTriple G B ℓ U X K) :
    K.ncard < h := by
  by_contra hge
  push Not at hge
  rcases (isSeparatorTriple_iff _ _ _ _ _ _).mp htrip with ⟨-, -, -, hK, hdisj, hadj, -, -⟩
  exact hfree (isMinor_completeGraph_of_le hge
    (isMinor_completeGraph_of_branch_family (fun C hC ↦ (hK C hC).1)
      (fun C hC ↦ (hK C hC).2.2.1) hdisj hadj))

/-- In a $K_h$-minor-free graph, the branch family `K` of any separator triple has at most `h - 1`
members. -/
theorem ncard_le_sub_one_of_isSeparatorTriple [Finite V] {G : SimpleGraph V} {h : ℕ} {B ℓ : ℝ}
    {U X : Set V} {K : Set (Set V)}
    (hfree : ¬ IsMinor (completeGraph (Fin h)) G) (htrip : IsSeparatorTriple G B ℓ U X K) :
    K.ncard ≤ h - 1 :=
  Nat.le_sub_one_of_lt (ncard_lt_of_isSeparatorTriple hfree htrip)

end SeparatorTriple

/-! ### 4. Triple Modifications (a)–(c) and Invariant Preservation -/

section Preservation

variable {V : Type*}

private lemma min_ncard_relNeighbor_le_of_subset [Finite V] {G : SimpleGraph V} {R U C : Set V}
    (hRU : R ⊆ U) :
    min (C.ncard : ℝ) ((relExternalNeighborSet G R C).ncard : ℝ) ≤
      min (C.ncard : ℝ) ((relExternalNeighborSet G U C).ncard : ℝ) :=
  min_le_min_left _ (Nat.cast_le.mpr
    (Set.ncard_le_ncard (relExternalNeighborSet_mono_left hRU) (Set.toFinite _)))

private lemma ncard_image_supp_lt_of_sdiff [Finite V] {G : SimpleGraph V} {U A D : Set V}
    (hAne : A.Nonempty) (hAsub : A ⊆ U) (hDsub : D ⊆ U \ A)
    {C' : (G.induce D).ConnectedComponent} :
    Subtype.val '' C'.supp ⊆ U ∧ (Subtype.val '' C'.supp).ncard < U.ncard := by
  have hsubR : Subtype.val '' C'.supp ⊆ U \ A := (image_supp_subset G D C').trans hDsub
  have hsubU : Subtype.val '' C'.supp ⊆ U := hsubR.trans Set.sdiff_subset
  refine ⟨hsubU, Set.ncard_lt_ncard ⟨hsubU, fun hUsub ↦ ?_⟩ (Set.toFinite _)⟩
  obtain ⟨a, ha⟩ := hAne
  exact (hsubR (hUsub (hAsub ha))).2 ha

private lemma isSeparatorTriple_of_remainder [Finite V] {G : SimpleGraph V} {B ℓ : ℝ}
    {R X' : Set V} {K' : Set (Set V)}
    (hX' : X' ⊆ Rᶜ)
    (hK' : ∀ C ∈ K', C.Nonempty ∧ C ⊆ (R ∪ X')ᶜ ∧ (G.induce C).Connected)
    (hdisj : K'.PairwiseDisjoint id)
    (hadj : ∀ C ∈ K', ∀ C' ∈ K', C ≠ C' → ∃ x ∈ C, ∃ y ∈ C', G.Adj x y)
    (hbdy : ∀ u ∈ R, ∀ v ∉ R, G.Adj u v → v ∈ X' ∪ ⋃₀ K')
    (hbound : ∀ C ∈ K', min (C.ncard : ℝ) ((relExternalNeighborSet G R C).ncard : ℝ) ≤
      B + (C.ncard : ℝ) / ℓ)
    {C' : (G.induce R).ConnectedComponent}
    (hC' : 2 * (Nat.card V : ℝ) / 3 < ((Subtype.val '' C'.supp).ncard : ℝ)) :
    IsSeparatorTriple G B ℓ (Subtype.val '' C'.supp) X'
      {C ∈ K' | (relExternalNeighborSet G (Subtype.val '' C'.supp) C).Nonempty} := by
  let U' : Set V := Subtype.val '' C'.supp
  have hU'R : U' ⊆ R := image_supp_subset G R C'
  refine (isSeparatorTriple_iff _ _ _ _ _ _).mpr ⟨connected_induce_image_supp G R C', hC',
    hX'.trans (Set.compl_subset_compl.mpr hU'R), ?_, hdisj.subset fun _ h ↦ h.1,
    fun C hC D hD hne ↦ hadj C hC.1 D hD.1 hne, ?_,
    fun C hC ↦ (min_ncard_relNeighbor_le_of_subset hU'R).trans (hbound C hC.1)⟩
  · rintro C ⟨hCK', hN⟩
    obtain ⟨hne, hCsub, hCconn⟩ := hK' C hCK'
    exact ⟨hne, hCsub.trans (Set.compl_subset_compl.mpr (Set.union_subset_union_left X' hU'R)),
      hCconn, hN⟩
  · intro u hu v hv huv
    have hvR : v ∉ R := fun hvR ↦ hv (mem_image_supp_of_adj hu hvR huv)
    rcases hbdy u (hU'R hu) v hvR huv with hvX | ⟨C, hCK', hvC⟩
    · exact Or.inl hvX
    · exact Or.inr ⟨C, ⟨hCK', ⟨u, mem_relExternalNeighborSet_iff.mpr
        ⟨hu, fun huC ↦ (hK' C hCK').2.1 huC (Or.inl (hU'R hu)), v, hvC, huv.symm⟩⟩⟩, hvC⟩

/-- **Preservation under modification (a)**: removing a connected subset `T ⊆ U` of size at most
`B` meeting every branch-set neighborhood and passing to a heavy component of `G[U \ T]`
preserves `IsSeparatorTriple` and strictly decreases `|U|`. -/
theorem isSeparatorTriple_step_a [Finite V] {G : SimpleGraph V} {B ℓ : ℝ}
    {U X : Set V} {K : Set (Set V)}
    (htrip : IsSeparatorTriple G B ℓ U X K) (hℓ : 0 < ℓ)
    {T : Set V} (hTne : T.Nonempty) (hTsub : T ⊆ U) (hTconn : (G.induce T).Connected)
    (hTcard : (T.ncard : ℝ) ≤ B)
    (hThit : ∀ C ∈ K, (T ∩ relExternalNeighborSet G U C).Nonempty)
    {C' : (G.induce (U \ T)).ConnectedComponent}
    (hC' : 2 * (Nat.card V : ℝ) / 3 < ((Subtype.val '' C'.supp).ncard : ℝ)) :
    IsSeparatorTriple G B ℓ (Subtype.val '' C'.supp) X
      {C ∈ insert T K | (relExternalNeighborSet G (Subtype.val '' C'.supp) C).Nonempty} ∧
      Subtype.val '' C'.supp ⊆ U ∧ (Subtype.val '' C'.supp).ncard < U.ncard := by
  rcases (isSeparatorTriple_iff _ _ _ _ _ _).mp htrip with
    ⟨-, -, hXU, hK, hdisj, hadj, hbdy, hbound⟩
  have hRU : U \ T ⊆ U := Set.sdiff_subset
  refine ⟨isSeparatorTriple_of_remainder (hX' := hXU.trans (Set.compl_subset_compl.mpr hRU))
    ?_ ?_ ?_ ?_ ?_ hC', ncard_image_supp_lt_of_sdiff hTne hTsub Set.Subset.rfl⟩
  · intro C hC
    rcases Set.mem_insert_iff.mp hC with rfl | hCK
    · exact ⟨hTne, fun x hxT hx ↦ hx.elim (fun h ↦ h.2 hxT) (fun h ↦ hXU h (hTsub hxT)), hTconn⟩
    · obtain ⟨hne, hCsub, hCconn, -⟩ := hK C hCK
      exact ⟨hne, hCsub.trans (Set.compl_subset_compl.mpr (Set.union_subset_union_left X hRU)),
        hCconn⟩
  · exact hdisj.insert fun C hCK _ ↦
      Set.disjoint_left.mpr fun x hxT hxC ↦ (hK C hCK).2.1 hxC (Or.inl (hTsub hxT))
  · intro C hC D hD hne
    rcases Set.mem_insert_iff.mp hC with rfl | hCK <;>
      rcases Set.mem_insert_iff.mp hD with rfl | hDK
    · exact absurd rfl hne
    · obtain ⟨t, htT, htN⟩ := hThit D hDK
      obtain ⟨-, -, d, hdD, hdt⟩ := mem_relExternalNeighborSet_iff.mp htN
      exact ⟨t, htT, d, hdD, hdt.symm⟩
    · obtain ⟨t, htT, htN⟩ := hThit C hCK
      obtain ⟨-, -, c, hcC, hct⟩ := mem_relExternalNeighborSet_iff.mp htN
      exact ⟨c, hcC, t, htT, hct⟩
    · exact hadj C hCK D hDK hne
  · intro u hu v hv huv
    by_cases hvU : v ∈ U
    · exact Or.inr ⟨T, Set.mem_insert T K, by_contra fun hvT ↦ hv ⟨hvU, hvT⟩⟩
    · rcases hbdy u hu.1 v hvU huv with hvX | ⟨C, hCK, hvC⟩
      · exact Or.inl hvX
      · exact Or.inr ⟨C, Set.mem_insert_of_mem T hCK, hvC⟩
  · intro C hC
    rcases Set.mem_insert_iff.mp hC with hEq | hCK
    · rw [hEq]
      have hnn : (0 : ℝ) ≤ (T.ncard : ℝ) / ℓ := div_nonneg (Nat.cast_nonneg _) hℓ.le
      exact (min_le_left _ _).trans (by linarith)
    · exact (min_ncard_relNeighbor_le_of_subset hRU).trans (hbound C hCK)

/-- **Preservation under modification (b)**: absorbing a nonempty set `Z ⊆ U` into a branch set
`C₀ ∈ K` when `G[C₀ ∪ Z]` is connected and satisfies the neighborhood bound, then passing to a heavy
component of `G[U \ Z]`, preserves `IsSeparatorTriple` and strictly decreases `|U|`. -/
theorem isSeparatorTriple_step_b [Finite V] {G : SimpleGraph V} {B ℓ : ℝ}
    {U X : Set V} {K : Set (Set V)}
    (htrip : IsSeparatorTriple G B ℓ U X K)
    {C₀ Z : Set V} (hC₀ : C₀ ∈ K) (hZne : Z.Nonempty) (hZsub : Z ⊆ U)
    (hCZconn : (G.induce (C₀ ∪ Z)).Connected)
    (hCZnbr : ((relExternalNeighborSet G U (C₀ ∪ Z)).ncard : ℝ) ≤
      B + ((C₀.ncard : ℝ) + (Z.ncard : ℝ)) / ℓ)
    {C' : (G.induce (U \ Z)).ConnectedComponent}
    (hC' : 2 * (Nat.card V : ℝ) / 3 < ((Subtype.val '' C'.supp).ncard : ℝ)) :
    IsSeparatorTriple G B ℓ (Subtype.val '' C'.supp) X
      {C ∈ insert (C₀ ∪ Z) (K \ {C₀}) |
        (relExternalNeighborSet G (Subtype.val '' C'.supp) C).Nonempty} ∧
      Subtype.val '' C'.supp ⊆ U ∧ (Subtype.val '' C'.supp).ncard < U.ncard := by
  rcases (isSeparatorTriple_iff _ _ _ _ _ _).mp htrip with
    ⟨-, -, hXU, hK, hdisj, hadj, hbdy, hbound⟩
  have hRU : U \ Z ⊆ U := Set.sdiff_subset
  have hZdisjK : ∀ C ∈ K, Disjoint Z C := fun C hC ↦
    Set.disjoint_left.mpr fun x hxZ hxC ↦ (hK C hC).2.1 hxC (Or.inl (hZsub hxZ))
  have hCZcard : ((C₀ ∪ Z).ncard : ℝ) = (C₀.ncard : ℝ) + (Z.ncard : ℝ) := by
    rw [Set.ncard_union_eq (hZdisjK C₀ hC₀).symm (Set.toFinite _) (Set.toFinite _)]
    push_cast; rfl
  refine ⟨isSeparatorTriple_of_remainder (hX' := hXU.trans (Set.compl_subset_compl.mpr hRU))
    ?_ ?_ ?_ ?_ ?_ hC', ncard_image_supp_lt_of_sdiff hZne hZsub Set.Subset.rfl⟩
  · intro C hC
    rcases Set.mem_insert_iff.mp hC with rfl | ⟨hCK, -⟩
    · refine ⟨hZne.mono Set.subset_union_right, ?_, hCZconn⟩
      rintro x (hxC₀ | hxZ) (⟨hxU, hxZ'⟩ | hxX)
      · exact (hK C₀ hC₀).2.1 hxC₀ (Or.inl hxU)
      · exact (hK C₀ hC₀).2.1 hxC₀ (Or.inr hxX)
      · exact hxZ' hxZ
      · exact hXU hxX (hZsub hxZ)
    · obtain ⟨hne, hCsub, hCconn, -⟩ := hK C hCK
      exact ⟨hne, hCsub.trans (Set.compl_subset_compl.mpr (Set.union_subset_union_left X hRU)),
        hCconn⟩
  · exact (hdisj.subset Set.sdiff_subset).insert fun C ⟨hCK, hCne⟩ _ ↦
      Disjoint.union_left (hdisj hC₀ hCK fun h ↦ hCne h.symm) (hZdisjK C hCK)
  · intro C hC D hD hne
    rcases Set.mem_insert_iff.mp hC with rfl | ⟨hCK, hCne⟩ <;>
      rcases Set.mem_insert_iff.mp hD with rfl | ⟨hDK, hDne⟩
    · exact absurd rfl hne
    · obtain ⟨x, hx, y, hy, hxy⟩ := hadj C₀ hC₀ D hDK (fun h ↦ hDne h.symm)
      exact ⟨x, Or.inl hx, y, hy, hxy⟩
    · obtain ⟨x, hx, y, hy, hxy⟩ := hadj C hCK C₀ hC₀ hCne
      exact ⟨x, hx, y, Or.inl hy, hxy⟩
    · exact hadj C hCK D hDK hne
  · intro u hu v hv huv
    by_cases hvU : v ∈ U
    · exact Or.inr ⟨C₀ ∪ Z, Set.mem_insert _ _, Or.inr (by_contra fun hvZ ↦ hv ⟨hvU, hvZ⟩)⟩
    · rcases hbdy u hu.1 v hvU huv with hvX | ⟨C, hCK, hvC⟩
      · exact Or.inl hvX
      · by_cases hEq : C = C₀
        · subst hEq; exact Or.inr ⟨C ∪ Z, Set.mem_insert _ _, Or.inl hvC⟩
        · exact Or.inr ⟨C, Set.mem_insert_of_mem _ ⟨hCK, hEq⟩, hvC⟩
  · intro C hC
    rcases Set.mem_insert_iff.mp hC with hEq | ⟨hCK, -⟩
    · rw [hEq, hCZcard]
      have hNle : ((relExternalNeighborSet G (U \ Z) (C₀ ∪ Z)).ncard : ℝ) ≤
          ((relExternalNeighborSet G U (C₀ ∪ Z)).ncard : ℝ) :=
        Nat.cast_le.mpr (Set.ncard_le_ncard (relExternalNeighborSet_mono_left hRU) (Set.toFinite _))
      exact (min_le_right _ _).trans (hNle.trans hCZnbr)
    · exact (min_ncard_relNeighbor_le_of_subset hRU).trans (hbound C hCK)

/-- **Preservation under modification (c)**: removing a low-expansion set `W ⊆ U` together with its
neighborhood `N_U(W)`, adding `N_U(W)` to `X`, and passing to a heavy component of
`G[U \ (W ∪ N_U(W))]` preserves `IsSeparatorTriple`, strictly decreases `|U|`, and maintains the
bookkeeping bound `|X'| ≤ |V_init \ U'| / ℓ`. -/
theorem isSeparatorTriple_step_c [Finite V] {G : SimpleGraph V} {B ℓ : ℝ}
    {U X Vinit : Set V} {K : Set (Set V)}
    (htrip : IsSeparatorTriple G B ℓ U X K) (hℓ : 0 < ℓ)
    (hUV : U ⊆ Vinit) (hXbound : (X.ncard : ℝ) ≤ ((Vinit \ U).ncard : ℝ) / ℓ)
    {W : Set V} (hWne : W.Nonempty) (hWsub : W ⊆ U)
    (hWnbr : ((relExternalNeighborSet G U W).ncard : ℝ) ≤ (W.ncard : ℝ) / ℓ)
    {C' : (G.induce (U \ (W ∪ relExternalNeighborSet G U W))).ConnectedComponent}
    (hC' : 2 * (Nat.card V : ℝ) / 3 < ((Subtype.val '' C'.supp).ncard : ℝ)) :
    IsSeparatorTriple G B ℓ (Subtype.val '' C'.supp) (X ∪ relExternalNeighborSet G U W)
      {C ∈ K | (relExternalNeighborSet G (Subtype.val '' C'.supp) C).Nonempty} ∧
      Subtype.val '' C'.supp ⊆ U ∧ (Subtype.val '' C'.supp).ncard < U.ncard ∧
      (((X ∪ relExternalNeighborSet G U W).ncard : ℝ) ≤
        ((Vinit \ Subtype.val '' C'.supp).ncard : ℝ) / ℓ) := by
  rcases (isSeparatorTriple_iff _ _ _ _ _ _).mp htrip with
    ⟨-, -, hXU, hK, hdisj, hadj, hbdy, hbound⟩
  let N : Set V := relExternalNeighborSet G U W
  let R : Set V := U \ (W ∪ N)
  have hRU : R ⊆ U := Set.sdiff_subset
  have hNU : N ⊆ U := fun _ hv ↦ (mem_relExternalNeighborSet_iff.mp hv).1
  have hsubR : Subtype.val '' C'.supp ⊆ R := image_supp_subset G R C'
  have hlt := ncard_image_supp_lt_of_sdiff hWne hWsub
    (Set.sdiff_subset_sdiff_right Set.subset_union_left : R ⊆ U \ W) (C' := C')
  refine ⟨isSeparatorTriple_of_remainder ?_ ?_ hdisj hadj ?_
    (fun C hCK ↦ (min_ncard_relNeighbor_le_of_subset hRU).trans (hbound C hCK)) hC',
    hlt.1, hlt.2, ?_⟩
  · exact fun x hx hxR ↦ hx.elim (fun h ↦ hXU h hxR.1) (fun h ↦ hxR.2 (Or.inr h))
  · intro C hCK
    obtain ⟨hne, hCsub, hCconn, -⟩ := hK C hCK
    exact ⟨hne, fun x hxC hx ↦ hx.elim (fun h ↦ hCsub hxC (Or.inl h.1))
      (fun h ↦ h.elim (fun hX ↦ hCsub hxC (Or.inr hX)) (fun hN ↦ hCsub hxC (Or.inl (hNU hN)))),
      hCconn⟩
  · intro u hu v hv huv
    by_cases hvU : v ∈ U
    · rcases (by_contra fun hvnot ↦ hv ⟨hvU, hvnot⟩ : v ∈ W ∪ N) with hvW | hvN
      · exact absurd (Or.inr (mem_relExternalNeighborSet_iff.mpr
          ⟨hu.1, fun huW ↦ hu.2 (Or.inl huW), v, hvW, huv.symm⟩)) hu.2
      · exact Or.inl (Or.inr hvN)
    · exact (hbdy u hu.1 v hvU huv).elim (Or.inl ∘ Or.inl) Or.inr
  · have hdisjVW : Disjoint (Vinit \ U) W :=
      Set.disjoint_left.mpr fun _ hxV hxW ↦ hxV.2 (hWsub hxW)
    have hsubV' : (Vinit \ U) ∪ W ⊆ Vinit \ Subtype.val '' C'.supp := by
      rintro x (⟨hxV, hxnotU⟩ | hxW)
      · exact ⟨hxV, fun hxU' ↦ hxnotU (hlt.1 hxU')⟩
      · exact ⟨hUV (hWsub hxW), fun hxU' ↦ (hsubR hxU').2 (Or.inl hxW)⟩
    have hcardV' : ((Vinit \ U).ncard : ℝ) + (W.ncard : ℝ) ≤
        ((Vinit \ Subtype.val '' C'.supp).ncard : ℝ) := by
      have hc : (Vinit \ U).ncard + W.ncard ≤ (Vinit \ Subtype.val '' C'.supp).ncard := by
        rw [← Set.ncard_union_eq hdisjVW (Set.toFinite _) (Set.toFinite _)]
        exact Set.ncard_le_ncard hsubV' (Set.toFinite _)
      exact_mod_cast hc
    calc ((X ∪ N).ncard : ℝ) ≤ (X.ncard : ℝ) + (N.ncard : ℝ) := by
            exact_mod_cast Set.ncard_union_le X N
      _ ≤ ((Vinit \ U).ncard : ℝ) / ℓ + (W.ncard : ℝ) / ℓ := add_le_add hXbound hWnbr
      _ = (((Vinit \ U).ncard : ℝ) + (W.ncard : ℝ)) / ℓ := (add_div _ _ _).symm
      _ ≤ ((Vinit \ Subtype.val '' C'.supp).ncard : ℝ) / ℓ :=
          div_le_div_of_nonneg_right hcardV' hℓ.le

end Preservation

/-! ### 5. Availability of a Modification -/

section Availability

variable {V : Type*}

private lemma ncard_biUnion_le_sum {ι : Type*} (s : Finset ι) (f : ι → Set V) :
    (⋃ i ∈ s, f i).ncard ≤ ∑ i ∈ s, (f i).ncard := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.set_biUnion_insert, Finset.sum_insert ha]
    exact (Set.ncard_union_le _ _).trans (Nat.add_le_add_left ih _)

private lemma ncard_biUnion_eq_sum [Finite V] {ι : Type*} (s : Finset ι) (f : ι → Set V)
    (hdisj : (s : Set ι).PairwiseDisjoint f) :
    (⋃ i ∈ s, f i).ncard = ∑ i ∈ s, (f i).ncard := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.set_biUnion_insert, Finset.sum_insert ha]
    have hdisj_a : Disjoint (f a) (⋃ i ∈ s, f i) :=
      Set.disjoint_iUnion₂_right.mpr fun i hi ↦
        hdisj (Finset.mem_coe.mpr (Finset.mem_insert_self a s))
          (Finset.mem_coe.mpr (Finset.mem_insert_of_mem hi)) (fun h ↦ ha (h ▸ hi))
    rw [Set.ncard_union_eq hdisj_a (Set.toFinite _) (Set.toFinite _),
      ih (hdisj.subset (Finset.coe_subset.mpr (Finset.subset_insert a s)))]

private lemma sum_ncard_relNeighborBall_diff_le [Finite V] (G : SimpleGraph V) (U C : Set V) :
    ∀ k : ℕ, ∑ r ∈ Finset.range k,
        ((relNeighborBall G U C (r + 1) \ relNeighborBall G U C r).ncard : ℝ) ≤
      ((relNeighborBall G U C k).ncard : ℝ)
  | 0 => by simp
  | k + 1 => by
    rw [Finset.sum_range_succ]
    have ih := sum_ncard_relNeighborBall_diff_le G U C k
    have hunion : relNeighborBall G U C k ∪
        (relNeighborBall G U C (k + 1) \ relNeighborBall G U C k) =
        relNeighborBall G U C (k + 1) :=
      Set.union_sdiff_cancel (relNeighborBall_mono G U C (Nat.le_succ k))
    have hc := Set.ncard_union_eq
      (disjoint_sdiff_self_right :
        Disjoint (relNeighborBall G U C k)
          (relNeighborBall G U C (k + 1) \ relNeighborBall G U C k))
      (Set.toFinite _) (Set.toFinite _)
    rw [hunion] at hc
    have hcR : ((relNeighborBall G U C k).ncard : ℝ) +
        ((relNeighborBall G U C (k + 1) \ relNeighborBall G U C k).ncard : ℝ) =
        ((relNeighborBall G U C (k + 1)).ncard : ℝ) := by exact_mod_cast hc.symm
    linarith

private lemma reachable_induce_of_mem_walk_support {W : Type*} {H : SimpleGraph W} {u v : W}
    (p : H.Walk u v) {S : Set W} (hS : ∀ x ∈ p.support, x ∈ S)
    {x : W} (hx : x ∈ p.support) :
    (H.induce S).Reachable ⟨x, hS x hx⟩ ⟨v, hS v p.end_mem_support⟩ := by
  induction p generalizing x with
  | nil =>
    simp only [Walk.support_nil, List.mem_singleton] at hx
    subst hx; exact .refl _
  | @cons a b _ hadj q ih =>
    have hSq : ∀ z ∈ q.support, z ∈ S := fun z hz ↦ hS z (List.mem_cons_of_mem a hz)
    simp only [Walk.support_cons, List.mem_cons] at hx
    rcases hx with rfl | hxq
    · exact (show (H.induce S).Adj ⟨x, hS x (List.mem_cons_self ..)⟩
        ⟨b, hSq b q.start_mem_support⟩ from hadj).reachable.trans (ih hSq q.start_mem_support)
    · exact ih hSq hxq

private lemma ncard_walk_support_diff_le [Finite V] {G : SimpleGraph V} {U : Set V}
    {u v : U} (p : (G.induce U).Walk u v) :
    ((Subtype.val '' {x : U | x ∈ p.support}) \ {v.1}).ncard ≤ p.length := by
  classical
  let q := p.reverse
  let L : List V := q.support.tail.map Subtype.val
  have hsub : (Subtype.val '' {x : U | x ∈ p.support}) \ {v.1} ⊆ (L.toFinset : Set V) := by
    rintro w ⟨⟨x, hx, rfl⟩, hne⟩
    have hx' : x ∈ q.support := by
      simpa only [q, Walk.support_reverse, List.mem_reverse] using Set.mem_ofPred_eq.mp hx
    have hqcons : q.support = v :: q.support.tail := by cases q <;> rfl
    rw [hqcons, List.mem_cons] at hx'
    rcases hx' with rfl | hxtail
    · exact absurd rfl hne
    · exact Finset.mem_coe.mpr (List.mem_toFinset.mpr (List.mem_map_of_mem hxtail))
  calc ((Subtype.val '' {x : U | x ∈ p.support}) \ {v.1}).ncard
      ≤ L.toFinset.card := by
        simpa only [Set.ncard_coe_finset] using Set.ncard_le_ncard hsub (Set.toFinite _)
    _ ≤ L.length := List.toFinset_card_le L
    _ = p.length := by
        simp only [L, List.length_map, List.length_tail, Walk.length_support,
          Nat.add_sub_cancel, q, Walk.length_reverse]

private lemma relNeighborBall_large_of_no_mod_b [Finite V] {G : SimpleGraph V} {h : ℕ} {B ℓ : ℝ}
    {U C : Set V} (hh : 3 ≤ h) (hℓ : 1 ≤ ℓ) (hB : (h : ℝ) * ℓ ≤ B)
    (hn : (Nat.card V : ℝ) = (h : ℝ) ^ 2 * ℓ ^ 2)
    (hCU : C ⊆ Uᶜ) (hCconn : (G.induce C).Connected)
    (hCN : (relExternalNeighborSet G U C).Nonempty)
    (hnoB : ∀ Z : Set V, Z.Nonempty → Z ⊆ U → (Z.ncard : ℝ) ≤ (U.ncard : ℝ) / 2 →
      (G.induce (C ∪ Z)).Connected →
      ¬ (((relExternalNeighborSet G U (C ∪ Z)).ncard : ℝ) ≤
        B + ((C.ncard : ℝ) + (Z.ncard : ℝ)) / ℓ)) :
    (U.ncard : ℝ) / (h : ℝ) ≤ ((relNeighborBall G U C (Nat.ceil ℓ)).ncard : ℝ) := by
  let R : ℕ := Nat.ceil ℓ
  have hℓpos : 0 < ℓ := by linarith
  have hℓ_le_R : ℓ ≤ (R : ℝ) := Nat.le_ceil ℓ
  have hhR : (3 : ℝ) ≤ (h : ℝ) := by exact_mod_cast hh
  have hhpos : (0 : ℝ) < (h : ℝ) := by linarith
  by_cases hbig : ∃ r < R, (U.ncard : ℝ) / 2 < ((relNeighborBall G U C r).ncard : ℝ)
  · obtain ⟨r, hrR, hrbig⟩ := hbig
    have hmono : ((relNeighborBall G U C r).ncard : ℝ) ≤
        ((relNeighborBall G U C R).ncard : ℝ) :=
      Nat.cast_le.mpr
        (Set.ncard_le_ncard (relNeighborBall_mono G U C hrR.le) (Set.toFinite _))
    have hdiv : (U.ncard : ℝ) / (h : ℝ) ≤ (U.ncard : ℝ) / 2 :=
      div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity) (by linarith)
    linarith
  · push Not at hbig
    have hstep : ∀ r ∈ Finset.range R,
        B ≤ ((relNeighborBall G U C (r + 1) \ relNeighborBall G U C r).ncard : ℝ) := by
      intro r hr
      have hrR : r < R := Finset.mem_range.mp hr
      have hnotB := hnoB (relNeighborBall G U C r)
        (hCN.mono (by simpa using relNeighborBall_mono G U C (Nat.zero_le r)))
        (relNeighborBall_subset G U C r) (hbig r hrR)
        (connected_induce_union_relNeighborBall hCconn r)
      rw [relExternalNeighborSet_union_relNeighborBall hCU r] at hnotB
      push Not at hnotB
      have hnn : (0 : ℝ) ≤ ((C.ncard : ℝ) + ((relNeighborBall G U C r).ncard : ℝ)) / ℓ := by
        positivity
      linarith
    have hsum_ge : B * (R : ℝ) ≤ ((relNeighborBall G U C R).ncard : ℝ) := by
      have h1 : B * (R : ℝ) = ∑ _r ∈ Finset.range R, B := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_comm]
      rw [h1]
      exact (Finset.sum_le_sum hstep).trans (sum_ncard_relNeighborBall_diff_le G U C R)
    have hUn : (U.ncard : ℝ) ≤ (Nat.card V : ℝ) := by exact_mod_cast ncard_le_natCard U
    have hUh : (U.ncard : ℝ) / (h : ℝ) ≤ (h : ℝ) * ℓ ^ 2 := by
      rw [div_le_iff₀ hhpos]; nlinarith
    have hBnn : 0 ≤ B := by nlinarith
    nlinarith

/-- **Availability of a modification**: given a separator triple `(U, X, K)` with neighborhood
budget `B` in a $K_h$-minor-free graph (`h ≥ 3`, `ℓ ≥ 1`, `n = h^2 ℓ^2`) and the connected
hitting-set dichotomy on `G[U]` with hitting-set budget `B₀ ≥ 0` satisfying `B₀ + 2 h ℓ ≤ B`, at
least one of modifications (a), (b), or (c) is available. -/
theorem exists_modification_of_isSeparatorTriple [Finite V] {G : SimpleGraph V} {h : ℕ}
    {B₀ B ℓ : ℝ} {U X : Set V} {K : Set (Set V)}
    (hh : 3 ≤ h) (hℓ : 1 ≤ ℓ) (hB₀ : 0 ≤ B₀) (hB : B₀ + 2 * (h : ℝ) * ℓ ≤ B)
    (hn : (Nat.card V : ℝ) = (h : ℝ) ^ 2 * ℓ ^ 2)
    (hfree : ¬ IsMinor (completeGraph (Fin h)) G)
    (htrip : IsSeparatorTriple G B ℓ U X K)
    (hHit : ∀ (A : Fin h → Set V),
      (∀ i : Fin h, A i ⊆ U) →
      (∀ i : Fin h, (U.ncard : ℝ) / (h : ℝ) ≤ ((A i).ncard : ℝ)) →
      (∃ W : Set V, W.Nonempty ∧ W ⊆ U ∧ (W.ncard : ℝ) ≤ (U.ncard : ℝ) / 2 ∧
        ((relExternalNeighborSet G U W).ncard : ℝ) ≤ (W.ncard : ℝ) / ℓ) ∨
      (∃ T₀ : Set V, T₀.Nonempty ∧ T₀ ⊆ U ∧ (G.induce T₀).Connected ∧
        (∀ i : Fin h, (T₀ ∩ A i).Nonempty) ∧ (T₀.ncard : ℝ) ≤ B₀)) :
    (∃ T : Set V, T.Nonempty ∧ T ⊆ U ∧ (G.induce T).Connected ∧ (T.ncard : ℝ) ≤ B ∧
        ∀ C ∈ K, (T ∩ relExternalNeighborSet G U C).Nonempty) ∨
      (∃ C ∈ K, ∃ Z : Set V, Z.Nonempty ∧ Z ⊆ U ∧ (Z.ncard : ℝ) ≤ (U.ncard : ℝ) / 2 ∧
        (G.induce (C ∪ Z)).Connected ∧
        ((relExternalNeighborSet G U (C ∪ Z)).ncard : ℝ) ≤
          B + ((C.ncard : ℝ) + (Z.ncard : ℝ)) / ℓ) ∨
      (∃ W : Set V, W.Nonempty ∧ W ⊆ U ∧ (W.ncard : ℝ) ≤ (U.ncard : ℝ) / 2 ∧
        ((relExternalNeighborSet G U W).ncard : ℝ) ≤ (W.ncard : ℝ) / ℓ) := by
  classical
  have hℓpos : 0 < ℓ := by linarith
  have hhR : (3 : ℝ) ≤ (h : ℝ) := by exact_mod_cast hh
  have hhlB : (h : ℝ) * ℓ ≤ B := by nlinarith
  rcases (isSeparatorTriple_iff _ _ _ _ _ _).mp htrip with ⟨hUconn, -, -, hK, -, -, -, -⟩
  by_cases hKempty : K = ∅
  · left
    obtain ⟨⟨v, hv⟩⟩ := hUconn.nonempty
    refine ⟨{v}, Set.singleton_nonempty v, Set.singleton_subset_iff.mpr hv, ?_, ?_, ?_⟩
    · rw [connected_iff]
      exact ⟨Preconnected.of_subsingleton, ⟨⟨v, Set.mem_singleton v⟩⟩⟩
    · rw [Set.ncard_singleton, Nat.cast_one]; nlinarith
    · intro C hC; rw [hKempty] at hC; exact absurd hC (Set.notMem_empty C)
  · by_cases hmodB : ∃ C ∈ K, ∃ Z : Set V, Z.Nonempty ∧ Z ⊆ U ∧
        (Z.ncard : ℝ) ≤ (U.ncard : ℝ) / 2 ∧ (G.induce (C ∪ Z)).Connected ∧
        ((relExternalNeighborSet G U (C ∪ Z)).ncard : ℝ) ≤
          B + ((C.ncard : ℝ) + (Z.ncard : ℝ)) / ℓ
    · exact Or.inr (Or.inl hmodB)
    · let R : ℕ := Nat.ceil ℓ
      have hR_le : (R : ℝ) ≤ 2 * ℓ := by linarith [Nat.ceil_lt_add_one hℓpos.le]
      have hball_large : ∀ C ∈ K,
          (U.ncard : ℝ) / (h : ℝ) ≤ ((relNeighborBall G U C R).ncard : ℝ) := by
        intro C hCK
        obtain ⟨-, hCsub, hCconn, hCN⟩ := hK C hCK
        exact relNeighborBall_large_of_no_mod_b hh hℓ hhlB hn
          (fun x hx hxU ↦ hCsub hx (Or.inl hxU)) hCconn hCN
          (fun Z hZne hZsub hZhalf hCZconn hbd ↦
            hmodB ⟨C, hCK, Z, hZne, hZsub, hZhalf, hCZconn, hbd⟩)
      let s : ℕ := K.ncard
      have hs_pos : 0 < s :=
        (Set.ncard_pos (Set.toFinite K)).mpr (Set.nonempty_iff_ne_empty.mpr hKempty)
      have hsh : s < h := ncard_lt_of_isSeparatorTriple hfree htrip
      let e : Fin s ≃ K := (Finite.equivFinOfCardEq (Nat.card_coe_set_eq K)).symm
      let A : Fin h → Set V := fun i ↦
        if hi : i.1 < s then relNeighborBall G U (e ⟨i.1, hi⟩).1 R
        else relNeighborBall G U (e ⟨0, hs_pos⟩).1 R
      have hAsub : ∀ i : Fin h, A i ⊆ U := fun i ↦ by
        dsimp only [A]; split_ifs <;> exact relNeighborBall_subset G U _ R
      have hAcard : ∀ i : Fin h, (U.ncard : ℝ) / (h : ℝ) ≤ ((A i).ncard : ℝ) := fun i ↦ by
        dsimp only [A]; split_ifs with hi
        · exact hball_large _ (e ⟨i.1, hi⟩).2
        · exact hball_large _ (e ⟨0, hs_pos⟩).2
      rcases hHit A hAsub hAcard with hmodC | ⟨T₀, hT₀ne, hT₀sub, hT₀conn, hT₀hit, hT₀card⟩
      · exact Or.inr (Or.inr hmodC)
      · left
        have hpath : ∀ j : Fin s,
            ∃ (v : U) (u : V) (hu : u ∈ relExternalNeighborSet G U (e j).1), v.1 ∈ T₀ ∧
              ∃ p : (G.induce U).Walk ⟨u, (mem_relExternalNeighborSet_iff.mp hu).1⟩ v,
                p.length ≤ R := by
          intro j
          have hhit := hT₀hit ⟨j.1, lt_trans j.2 hsh⟩
          simp only [A, j.2, ↓reduceDIte] at hhit
          obtain ⟨w, hwT₀, hwU, u, hu, p, hp⟩ := hhit
          exact ⟨⟨w, hwU⟩, u, hu, hwT₀, p, hp⟩
        choose v u huN hvT₀ p hp using hpath
        let P : Fin s → Set V := fun j ↦ Subtype.val '' {x : U | x ∈ (p j).support}
        let T : Set V := T₀ ∪ ⋃ j : Fin s, P j
        have hTsub : T ⊆ U :=
          Set.union_subset hT₀sub (Set.iUnion_subset fun j _ ⟨x, _, hx⟩ ↦ hx ▸ x.2)
        have hTconn : (G.induce T).Connected := by
          obtain ⟨⟨t₀, ht₀⟩⟩ := hT₀conn.nonempty
          have : Nonempty T := ⟨⟨t₀, Or.inl ht₀⟩⟩
          have hreach_T₀ : ∀ {w : V} (hw : w ∈ T₀),
              (G.induce T).Reachable ⟨t₀, Or.inl ht₀⟩ ⟨w, Or.inl hw⟩ := fun {w} hw ↦
            (hT₀conn.preconnected ⟨t₀, ht₀⟩ ⟨w, hw⟩).map
              (G.induceHomOfLE Set.subset_union_left).toHom
          have hto : ∀ z : T, (G.induce T).Reachable ⟨t₀, Or.inl ht₀⟩ z := by
            rintro ⟨w, hwT₀ | hwU⟩
            · exact hreach_T₀ hwT₀
            · rcases Set.mem_iUnion.mp hwU with ⟨j, x, hx, rfl⟩
              have hS : ∀ y ∈ (p j).support, y ∈ {y : U | y.1 ∈ T} :=
                fun y hy ↦ Or.inr (Set.mem_iUnion.mpr ⟨j, y, hy, rfl⟩)
              let f : ((G.induce U).induce {y : U | y.1 ∈ T}) →g (G.induce T) :=
                { toFun := fun z ↦ ⟨z.1.1, z.2⟩, map_rel' := fun h ↦ h }
              have hr := (reachable_induce_of_mem_walk_support (p j) hS hx).map f
              exact (hreach_T₀ (hvT₀ j)).trans hr.symm
          exact ⟨fun x y ↦ (hto x).symm.trans (hto y)⟩
        have hThit : ∀ C ∈ K, (T ∩ relExternalNeighborSet G U C).Nonempty := by
          intro C hCK
          let j : Fin s := e.symm ⟨C, hCK⟩
          have hej : (e j).1 = C := congrArg Subtype.val (e.apply_symm_apply ⟨C, hCK⟩)
          exact ⟨u j, Or.inr (Set.mem_iUnion.mpr ⟨j, ⟨u j,
            (mem_relExternalNeighborSet_iff.mp (huN j)).1⟩, (p j).start_mem_support, rfl⟩),
            hej ▸ huN j⟩
        have hTcard : (T.ncard : ℝ) ≤ B := by
          have hTsub' : T ⊆ T₀ ∪ ⋃ j ∈ (Finset.univ : Finset (Fin s)), (P j \ {(v j).1}) := by
            rintro w (hwT₀ | hwU)
            · exact Or.inl hwT₀
            · rcases Set.mem_iUnion.mp hwU with ⟨j, hwPj⟩
              by_cases hwv : w = (v j).1
              · exact Or.inl (hwv ▸ hvT₀ j)
              · exact Or.inr (Set.mem_biUnion (Finset.mem_univ j) ⟨hwPj, hwv⟩)
          have hsum_le : ∑ j : Fin s, (P j \ {(v j).1}).ncard ≤ s * R :=
            (Finset.sum_le_sum fun j _ ↦ (ncard_walk_support_diff_le (p j)).trans (hp j)).trans_eq
              (by simp)
          have hTle : (T.ncard : ℝ) ≤ (T₀.ncard : ℝ) + (s : ℝ) * (R : ℝ) := by
            have h1 : T.ncard ≤ T₀.ncard + s * R :=
              (Set.ncard_le_ncard hTsub' (Set.toFinite _)).trans
                ((Set.ncard_union_le _ _).trans
                  (Nat.add_le_add_left ((ncard_biUnion_le_sum Finset.univ _).trans hsum_le) _))
            exact_mod_cast h1
          have hs_le_h : (s : ℝ) ≤ (h : ℝ) := by exact_mod_cast hsh.le
          have hs_nn : (0 : ℝ) ≤ (s : ℝ) := Nat.cast_nonneg s
          nlinarith
        exact ⟨T, hT₀ne.mono Set.subset_union_left, hTsub, hTconn, hTcard, hThit⟩

end Availability

/-! ### 6. Stopping Separator and Main Conditional Bound -/

section StoppingSeparator

variable {V : Type*}

private lemma subset_of_no_crossing_edges {G : SimpleGraph V} {R A : Set V}
    (hnocross : ∀ u ∈ R ∩ A, ∀ v ∈ R ∩ Aᶜ, ¬ G.Adj u v)
    (C : (G.induce R).ConnectedComponent) :
    Subtype.val '' C.supp ⊆ A ∨ Subtype.val '' C.supp ⊆ Aᶜ := by
  obtain ⟨x₀, hx₀⟩ := C.nonempty_supp
  have hwalk : ∀ {a b : R} (_ : (G.induce R).Walk a b), (a.1 ∈ A ↔ b.1 ∈ A) := by
    intro a b p
    induction p with
    | nil => rfl
    | @cons a a' _ hadj _ ih =>
      exact (Iff.intro
        (fun ha ↦ by_contra fun ha' ↦ hnocross a.1 ⟨a.2, ha⟩ a'.1 ⟨a'.2, ha'⟩ hadj)
        (fun ha' ↦ by_contra fun ha ↦ hnocross a'.1 ⟨a'.2, ha'⟩ a.1 ⟨a.2, ha⟩ hadj.symm)).trans ih
  by_cases hx₀A : x₀.1 ∈ A
  · left
    rintro _ ⟨y, hy, rfl⟩
    obtain ⟨p⟩ := ConnectedComponent.exact
      (((C.mem_supp_iff x₀).mp hx₀).trans ((C.mem_supp_iff y).mp hy).symm)
    exact (hwalk p).mp hx₀A
  · right
    rintro _ ⟨y, hy, rfl⟩
    obtain ⟨p⟩ := ConnectedComponent.exact
      (((C.mem_supp_iff x₀).mp hx₀).trans ((C.mem_supp_iff y).mp hy).symm)
    exact fun hyA ↦ hx₀A ((hwalk p).mpr hyA)

private lemma X_bound_of_subset [Finite V] {X Vinit U U' : Set V} {ℓ : ℝ} (hℓ : 0 < ℓ)
    (hsub : U' ⊆ U) (hX : (X.ncard : ℝ) ≤ ((Vinit \ U).ncard : ℝ) / ℓ) :
    (X.ncard : ℝ) ≤ ((Vinit \ U').ncard : ℝ) / ℓ :=
  hX.trans (div_le_div_of_nonneg_right
    (Nat.cast_le.mpr (Set.ncard_le_ncard (Set.sdiff_subset_sdiff_right hsub) (Set.toFinite _)))
    hℓ.le)

private lemma exists_stopping_separator [Finite V] {G : SimpleGraph V} {h : ℕ} {B ℓ : ℝ}
    {U X₀ : Set V} {K₀ : Set (Set V)}
    (hh : 1 ≤ h) (hℓ : 0 < ℓ) (hB : 0 ≤ B)
    (hfree : ¬ IsMinor (completeGraph (Fin h)) G)
    (htrip : IsSeparatorTriple G B ℓ U X₀ K₀)
    (hX₀ : (X₀.ncard : ℝ) ≤ (Nat.card V : ℝ) / ℓ)
    {A : Set V}
    (hAcard : (A.ncard : ℝ) ≤ B + (Nat.card V : ℝ) / ℓ)
    (hAbal : ∀ D : (G.induce (U \ A)).ConnectedComponent,
      ((Subtype.val '' D.supp).ncard : ℝ) ≤ 2 * (Nat.card V : ℝ) / 3) :
    ∃ S : Set V, IsBalancedSeparator G S ∧
      (S.ncard : ℝ) ≤ (h : ℝ) * B + 3 * ((Nat.card V : ℝ) / ℓ) := by
  classical
  rcases (isSeparatorTriple_iff _ _ _ _ _ _).mp htrip with
    ⟨-, hUcard, -, hK₀, hdisj, -, hbdy, hbound⟩
  let Fc : Set V → Set V := fun C ↦
    if C.ncard ≤ (relExternalNeighborSet G U C).ncard then C
    else relExternalNeighborSet G U C
  let F₀ : Set V := ⋃ C ∈ K₀, Fc C
  let S : Set V := X₀ ∪ F₀ ∪ A
  have hnocross : ∀ u ∈ Sᶜ ∩ U, ∀ v ∈ Sᶜ ∩ Uᶜ, ¬ G.Adj u v := by
    intro u hu v hv huv
    rcases hbdy u hu.2 v hv.2 huv with hvX | ⟨C, hCK₀, hvC⟩
    · exact hv.1 (Or.inl (Or.inl hvX))
    · by_cases hle : C.ncard ≤ (relExternalNeighborSet G U C).ncard
      · exact hv.1 (Or.inl (Or.inr
          (Set.mem_biUnion hCK₀ (by simp only [Fc, hle, ↓reduceIte]; exact hvC))))
      · have huN : u ∈ relExternalNeighborSet G U C := mem_relExternalNeighborSet_iff.mpr
          ⟨hu.2, fun huC ↦ (hK₀ C hCK₀).2.1 huC (Or.inl hu.2), v, hvC, huv.symm⟩
        exact hu.1 (Or.inl (Or.inr
          (Set.mem_biUnion hCK₀ (by simp only [Fc, hle, ↓reduceIte]; exact huN))))
  have hSbal : IsBalancedSeparator G S := by
    intro C
    rcases subset_of_no_crossing_edges hnocross C with hsubU | hsubUc
    · exact ncard_image_supp_le_of_subset_induce (R₂ := U \ A)
        (fun v hv ↦ ⟨hsubU hv, fun hvA ↦ image_supp_subset G Sᶜ C hv (Or.inr hvA)⟩) hAbal
    · have hadd : U.ncard + Uᶜ.ncard = Nat.card V := by
        rw [← Set.ncard_union_eq disjoint_compl_right (Set.toFinite _) (Set.toFinite _),
          Set.union_compl_self, Set.ncard_univ]
      have haddR : (U.ncard : ℝ) + (Uᶜ.ncard : ℝ) = (Nat.card V : ℝ) := by exact_mod_cast hadd
      have hle : ((Subtype.val '' C.supp).ncard : ℝ) ≤ (Uᶜ.ncard : ℝ) :=
        Nat.cast_le.mpr (Set.ncard_le_ncard hsubUc (Set.toFinite _))
      have hn0 : (0 : ℝ) ≤ (Nat.card V : ℝ) := Nat.cast_nonneg _
      linarith
  have hF₀card : (F₀.ncard : ℝ) ≤ ((h : ℝ) - 1) * B + (Nat.card V : ℝ) / ℓ := by
    let Kf : Finset (Set V) := (Set.toFinite K₀).toFinset
    have hF₀eq : F₀ = ⋃ C ∈ Kf, Fc C := by
      ext v; simp only [F₀, Kf, Set.mem_iUnion, Set.Finite.mem_toFinset]
    have hF₀le : (F₀.ncard : ℝ) ≤ ∑ C ∈ Kf, ((Fc C).ncard : ℝ) := by
      rw [hF₀eq]; exact_mod_cast ncard_biUnion_le_sum Kf Fc
    have hterm : ∀ C ∈ Kf, ((Fc C).ncard : ℝ) ≤ B + (C.ncard : ℝ) / ℓ := by
      intro C hCKf
      have hmin : ((Fc C).ncard : ℝ) =
          min (C.ncard : ℝ) ((relExternalNeighborSet G U C).ncard : ℝ) := by
        dsimp only [Fc]; split_ifs with hle
        · exact (min_eq_left (Nat.cast_le.mpr hle)).symm
        · exact (min_eq_right (Nat.cast_le.mpr (not_le.mp hle).le)).symm
      rw [hmin]
      exact hbound C ((Set.Finite.mem_toFinset _).mp hCKf)
    have hsumC : ∑ C ∈ Kf, C.ncard ≤ Nat.card V := by
      have hEq : (⋃ C ∈ Kf, C).ncard = ∑ C ∈ Kf, C.ncard := by
        simpa only [id_eq] using
          ncard_biUnion_eq_sum Kf id (by simpa only [Kf, Set.Finite.coe_toFinset] using hdisj)
      rw [← hEq]
      exact ncard_le_natCard _
    have hKfcard : (Kf.card : ℝ) ≤ (h : ℝ) - 1 := by
      rw [show Kf.card = K₀.ncard by rw [← Set.ncard_coe_finset, Set.Finite.coe_toFinset]]
      have hle' : (K₀.ncard : ℝ) ≤ ((h - 1 : ℕ) : ℝ) :=
        Nat.cast_le.mpr (ncard_le_sub_one_of_isSeparatorTriple hfree htrip)
      rwa [Nat.cast_sub hh, Nat.cast_one] at hle'
    calc (F₀.ncard : ℝ) ≤ ∑ C ∈ Kf, ((Fc C).ncard : ℝ) := hF₀le
      _ ≤ ∑ C ∈ Kf, (B + (C.ncard : ℝ) / ℓ) := Finset.sum_le_sum hterm
      _ = (Kf.card : ℝ) * B + (∑ C ∈ Kf, (C.ncard : ℝ)) / ℓ := by
          rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.sum_div]
      _ ≤ ((h : ℝ) - 1) * B + (Nat.card V : ℝ) / ℓ :=
          add_le_add (mul_le_mul_of_nonneg_right hKfcard hB)
            (div_le_div_of_nonneg_right (by exact_mod_cast hsumC) hℓ.le)
  have hScard : (S.ncard : ℝ) ≤ (h : ℝ) * B + 3 * ((Nat.card V : ℝ) / ℓ) := by
    have h1 : (S.ncard : ℝ) ≤ (X₀.ncard : ℝ) + (F₀.ncard : ℝ) + (A.ncard : ℝ) := by
      exact_mod_cast (Set.ncard_union_le _ _).trans
        (Nat.add_le_add_right (Set.ncard_union_le _ _) _)
    linarith
  exact ⟨S, hSbal, hScard⟩

private lemma exists_balancedSeparator_from_triple [Finite V] {G : SimpleGraph V} {h : ℕ}
    {c ℓ : ℝ} {Vinit : Set V}
    (hc : 0 ≤ c) (hh : 3 ≤ h) (hℓ : 1 ≤ ℓ) (hn : (Nat.card V : ℝ) = (h : ℝ) ^ 2 * ℓ ^ 2)
    (hfree : ¬ IsMinor (completeGraph (Fin h)) G)
    (hHit : ∀ (U : Set V), (G.induce U).Connected →
      ∀ (A : Fin h → Set V),
        (∀ i : Fin h, A i ⊆ U) →
        (∀ i : Fin h, (U.ncard : ℝ) / (h : ℝ) ≤ ((A i).ncard : ℝ)) →
        (∃ W : Set V, W.Nonempty ∧ W ⊆ U ∧ (W.ncard : ℝ) ≤ (U.ncard : ℝ) / 2 ∧
          ((relExternalNeighborSet G U W).ncard : ℝ) ≤ (W.ncard : ℝ) / ℓ) ∨
        (∃ T₀ : Set V, T₀.Nonempty ∧ T₀ ⊆ U ∧ (G.induce T₀).Connected ∧
          (∀ i : Fin h, (T₀ ∩ A i).Nonempty) ∧ (T₀.ncard : ℝ) ≤ c * (h : ℝ) * ℓ)) :
    ∀ (m : ℕ) (U X : Set V) (K : Set (Set V)),
      U.ncard = m → U ⊆ Vinit → IsSeparatorTriple G ((c + 2) * (h : ℝ) * ℓ) ℓ U X K →
      (X.ncard : ℝ) ≤ ((Vinit \ U).ncard : ℝ) / ℓ →
      ∃ S : Set V, IsBalancedSeparator G S ∧
        (S.ncard : ℝ) ≤ (c + 5) * (h : ℝ) * Real.sqrt (Nat.card V : ℝ) := by
  have hℓpos : 0 < ℓ := by linarith
  have hB₀nn : 0 ≤ c * (h : ℝ) * ℓ := by positivity
  have hBnn : 0 ≤ (c + 2) * (h : ℝ) * ℓ := by positivity
  have hBge : c * (h : ℝ) * ℓ + 2 * (h : ℝ) * ℓ ≤ (c + 2) * (h : ℝ) * ℓ := by linarith
  have hsqrt : Real.sqrt (Nat.card V : ℝ) = (h : ℝ) * ℓ := by
    rw [hn, ← mul_pow, Real.sqrt_sq (by positivity)]
  have hdiv : (Nat.card V : ℝ) / ℓ = (h : ℝ) * Real.sqrt (Nat.card V : ℝ) := by
    rw [hsqrt, hn]; field_simp [hℓpos.ne']
  have hbound_eq : (h : ℝ) * ((c + 2) * (h : ℝ) * ℓ) + 3 * ((Nat.card V : ℝ) / ℓ) =
      (c + 5) * (h : ℝ) * Real.sqrt (Nat.card V : ℝ) := by
    rw [hdiv, hsqrt]; ring
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro U X K hUm hUV htrip hXbound
    have hUconn : (G.induce U).Connected := ((isSeparatorTriple_iff _ _ _ _ _ _).mp htrip).1
    have hX_le_n : (X.ncard : ℝ) ≤ (Nat.card V : ℝ) / ℓ :=
      hXbound.trans (div_le_div_of_nonneg_right
        (Nat.cast_le.mpr (ncard_le_natCard (Vinit \ U))) hℓpos.le)
    have hUn : (U.ncard : ℝ) ≤ (Nat.card V : ℝ) := by exact_mod_cast ncard_le_natCard U
    have hn0 : (0 : ℝ) ≤ (Nat.card V : ℝ) := Nat.cast_nonneg _
    rcases exists_modification_of_isSeparatorTriple hh hℓ hB₀nn hBge hn hfree htrip
        (hHit U hUconn) with
      ⟨T, hTne, hTsub, hTconn, hTcard, hThit⟩ |
      ⟨C₀, hC₀, Z, hZne, hZsub, hZhalf, hCZconn, hCZnbr⟩ |
      ⟨W, hWne, hWsub, hWhalf, hWnbr⟩
    · by_cases hheavy : ∃ C' : (G.induce (U \ T)).ConnectedComponent,
          2 * (Nat.card V : ℝ) / 3 < ((Subtype.val '' C'.supp).ncard : ℝ)
      · obtain ⟨C', hC'⟩ := hheavy
        obtain ⟨htrip', hsubU, hlt⟩ :=
          isSeparatorTriple_step_a htrip hℓpos hTne hTsub hTconn hTcard hThit hC'
        exact ih _ (hUm ▸ hlt) _ _ _ rfl (hsubU.trans hUV) htrip'
          (X_bound_of_subset hℓpos hsubU hXbound)
      · push Not at hheavy
        have hAcard : (T.ncard : ℝ) ≤ (c + 2) * (h : ℝ) * ℓ + (Nat.card V : ℝ) / ℓ := by
          have : (0 : ℝ) ≤ (Nat.card V : ℝ) / ℓ := by positivity
          linarith
        obtain ⟨S, hSbal, hSle⟩ := exists_stopping_separator (by omega : 1 ≤ h) hℓpos hBnn
          hfree htrip hX_le_n hAcard hheavy
        exact ⟨S, hSbal, hSle.trans_eq hbound_eq⟩
    · by_cases hheavy : ∃ C' : (G.induce (U \ Z)).ConnectedComponent,
          2 * (Nat.card V : ℝ) / 3 < ((Subtype.val '' C'.supp).ncard : ℝ)
      · obtain ⟨C', hC'⟩ := hheavy
        obtain ⟨htrip', hsubU, hlt⟩ :=
          isSeparatorTriple_step_b htrip hC₀ hZne hZsub hCZconn hCZnbr hC'
        exact ih _ (hUm ▸ hlt) _ _ _ rfl (hsubU.trans hUV) htrip'
          (X_bound_of_subset hℓpos hsubU hXbound)
      · push Not at hheavy
        have hC₀sub : C₀ ⊆ Uᶜ := fun x hx hxU ↦
          (((isSeparatorTriple_iff _ _ _ _ _ _).mp htrip).2.2.2.1 C₀ hC₀).2.1 hx (Or.inl hxU)
        have hCZcard : (C₀.ncard : ℝ) + (Z.ncard : ℝ) ≤ (Nat.card V : ℝ) := by
          have hc' : C₀.ncard + Z.ncard ≤ Nat.card V := by
            rw [← Set.ncard_union_eq
              (Set.disjoint_left.mpr fun x hxC₀ hxZ ↦ hC₀sub hxC₀ (hZsub hxZ))
              (Set.toFinite _) (Set.toFinite _)]
            exact ncard_le_natCard _
          exact_mod_cast hc'
        have hAcard : ((relExternalNeighborSet G U (C₀ ∪ Z)).ncard : ℝ) ≤
            (c + 2) * (h : ℝ) * ℓ + (Nat.card V : ℝ) / ℓ := by
          have hdiv' := div_le_div_of_nonneg_right hCZcard hℓpos.le
          linarith
        obtain ⟨S, hSbal, hSle⟩ := exists_stopping_separator (by omega : 1 ≤ h) hℓpos hBnn
          hfree htrip hX_le_n hAcard fun D ↦ by
            have hnocross : ∀ u ∈ (U \ relExternalNeighborSet G U (C₀ ∪ Z)) ∩ Z,
                ∀ v ∈ (U \ relExternalNeighborSet G U (C₀ ∪ Z)) ∩ Zᶜ, ¬ G.Adj u v :=
              fun u hu v hv huv ↦ hv.1.2 (mem_relExternalNeighborSet_iff.mpr
                ⟨hv.1.1, fun hvCZ ↦ hvCZ.elim (fun hvC ↦ hC₀sub hvC hv.1.1) hv.2,
                  u, Or.inr hu.2, huv⟩)
            rcases subset_of_no_crossing_edges hnocross D with hsubZ | hsubZc
            · have hle : ((Subtype.val '' D.supp).ncard : ℝ) ≤ (Z.ncard : ℝ) :=
                Nat.cast_le.mpr (Set.ncard_le_ncard hsubZ (Set.toFinite _))
              linarith
            · exact ncard_image_supp_le_of_subset_induce (R₂ := U \ Z)
                (fun v hv ↦ ⟨(image_supp_subset G _ D hv).1, hsubZc hv⟩) hheavy
        exact ⟨S, hSbal, hSle.trans_eq hbound_eq⟩
    · by_cases hheavy :
          ∃ C' : (G.induce (U \ (W ∪ relExternalNeighborSet G U W))).ConnectedComponent,
            2 * (Nat.card V : ℝ) / 3 < ((Subtype.val '' C'.supp).ncard : ℝ)
      · obtain ⟨C', hC'⟩ := hheavy
        obtain ⟨htrip', hsubU, hlt, hX'bound⟩ :=
          isSeparatorTriple_step_c htrip hℓpos hUV hXbound hWne hWsub hWnbr hC'
        exact ih _ (hUm ▸ hlt) _ _ _ rfl (hsubU.trans hUV) htrip' hX'bound
      · push Not at hheavy
        have hAcard : ((relExternalNeighborSet G U W).ncard : ℝ) ≤
            (c + 2) * (h : ℝ) * ℓ + (Nat.card V : ℝ) / ℓ := by
          have hdiv' : (W.ncard : ℝ) / ℓ ≤ (Nat.card V : ℝ) / ℓ :=
            div_le_div_of_nonneg_right (Nat.cast_le.mpr (ncard_le_natCard W)) hℓpos.le
          linarith
        obtain ⟨S, hSbal, hSle⟩ := exists_stopping_separator (by omega : 1 ≤ h) hℓpos hBnn
          hfree htrip hX_le_n hAcard fun D ↦ by
            have hnocross : ∀ u ∈ (U \ relExternalNeighborSet G U W) ∩ W,
                ∀ v ∈ (U \ relExternalNeighborSet G U W) ∩ Wᶜ, ¬ G.Adj u v :=
              fun u hu v hv huv ↦
                hv.1.2 (mem_relExternalNeighborSet_iff.mpr ⟨hv.1.1, hv.2, u, hu.2, huv⟩)
            rcases subset_of_no_crossing_edges hnocross D with hsubW | hsubWc
            · have hle : ((Subtype.val '' D.supp).ncard : ℝ) ≤ (W.ncard : ℝ) :=
                Nat.cast_le.mpr (Set.ncard_le_ncard hsubW (Set.toFinite _))
              linarith
            · exact ncard_image_supp_le_of_subset_induce
                (R₂ := U \ (W ∪ relExternalNeighborSet G U W))
                (fun v hv ↦ ⟨(image_supp_subset G _ D hv).1,
                  fun hvWN ↦ hvWN.elim (hsubWc hv) (image_supp_subset G _ D hv).2⟩) hheavy
        exact ⟨S, hSbal, hSle.trans_eq hbound_eq⟩

/-- **Conditional Alon–Seymour–Thomas Balanced Separator Theorem**: if `c ≥ 0`, `h ≥ 3`, `G` is a
finite $K_h$-minor-free simple graph, and the connected hitting-set dichotomy holds at
`ℓ = √|V| / h` with hitting-set bound `c * h * ℓ` whenever `h ^ 2 < |V|`, then `G` admits a
balanced separator `S` of cardinality at most `min |V| ((c + 5) * h * √|V|)`. -/
theorem exists_isBalancedSeparator_of_hitting [Finite V] {G : SimpleGraph V} {h : ℕ} {c : ℝ}
    (hc : 0 ≤ c) (hh : 3 ≤ h) (hfree : ¬ IsMinor (completeGraph (Fin h)) G)
    (hHit : h ^ 2 < Nat.card V →
      ∀ (U : Set V), (G.induce U).Connected →
        ∀ (A : Fin h → Set V),
          (∀ i : Fin h, A i ⊆ U) →
          (∀ i : Fin h, (U.ncard : ℝ) / (h : ℝ) ≤ ((A i).ncard : ℝ)) →
          (∃ W : Set V, W.Nonempty ∧ W ⊆ U ∧ (W.ncard : ℝ) ≤ (U.ncard : ℝ) / 2 ∧
            ((relExternalNeighborSet G U W).ncard : ℝ) ≤
              (W.ncard : ℝ) / (Real.sqrt (Nat.card V : ℝ) / (h : ℝ))) ∨
          (∃ T₀ : Set V, T₀.Nonempty ∧ T₀ ⊆ U ∧ (G.induce T₀).Connected ∧
            (∀ i : Fin h, (T₀ ∩ A i).Nonempty) ∧
            (T₀.ncard : ℝ) ≤ c * (h : ℝ) * (Real.sqrt (Nat.card V : ℝ) / (h : ℝ)))) :
    ∃ S : Set V, IsBalancedSeparator G S ∧
      (S.ncard : ℝ) ≤ min (Nat.card V : ℝ) ((c + 5) * (h : ℝ) * Real.sqrt (Nat.card V : ℝ)) := by
  by_cases hsmall : Nat.card V ≤ h ^ 2
  · refine ⟨Set.univ, isBalancedSeparator_univ G, ?_⟩
    rw [Set.ncard_univ]
    refine le_min le_rfl ?_
    have hsqrt_le : Real.sqrt (Nat.card V : ℝ) ≤ (h : ℝ) := by
      rw [← Real.sqrt_sq (Nat.cast_nonneg h)]
      exact Real.sqrt_le_sqrt (by exact_mod_cast hsmall)
    have hsq := Real.mul_self_sqrt (Nat.cast_nonneg (Nat.card V))
    have hsqrt_nn : 0 ≤ Real.sqrt (Nat.card V : ℝ) := Real.sqrt_nonneg _
    have hcnn : 0 ≤ c * (h : ℝ) * Real.sqrt (Nat.card V : ℝ) := by positivity
    nlinarith
  · push Not at hsmall
    by_cases hemp : IsBalancedSeparator G ∅
    · refine ⟨∅, hemp, ?_⟩
      rw [Set.ncard_empty, Nat.cast_zero]
      exact le_min (Nat.cast_nonneg _) (by positivity)
    · obtain ⟨C, hC, -⟩ := existsUnique_heavy_component G hemp
      let ℓ : ℝ := Real.sqrt (Nat.card V : ℝ) / (h : ℝ)
      have hhpos : (0 : ℝ) < (h : ℝ) := by exact_mod_cast (by omega : 0 < h)
      have hℓge1 : 1 ≤ ℓ := by
        dsimp only [ℓ]
        rw [one_le_div hhpos, ← Real.sqrt_sq (Nat.cast_nonneg h)]
        exact Real.sqrt_le_sqrt (by exact_mod_cast hsmall.le)
      have hn : (Nat.card V : ℝ) = (h : ℝ) ^ 2 * ℓ ^ 2 := by
        dsimp only [ℓ]
        rw [div_pow, mul_div_cancel₀ _ (pow_ne_zero 2 hhpos.ne'), Real.sq_sqrt (Nat.cast_nonneg _)]
      obtain ⟨S, hSbal, hSbd⟩ := exists_balancedSeparator_from_triple hc hh hℓge1 hn hfree
        (hHit hsmall) C.supp.ncard C.supp ∅ ∅ rfl Set.Subset.rfl (isSeparatorTriple_init hC)
        (by simp)
      exact ⟨S, hSbal, le_min (Nat.cast_le.mpr (ncard_le_natCard S)) hSbd⟩

end StoppingSeparator

/-! ### 7. Concrete Non-Vacuity Witnesses -/

section Witnesses

end Witnesses

end PaperLib.SimpleGraph
end
end Unit336
section Unit337
-- PaperLib.Combinatorics.SimpleGraph.BalancedSeparator.CliqueMinor
/- Adapted from formal-papers PaperLib CliqueMinor. Copyright (c) 2026 The PaperLib contributors.
Released under Apache 2.0; see formal-papers/LICENSE. -/

/-!
# Explicit Alon–Seymour–Thomas Balanced Separators in $K_h$-Minor-Free Graphs

This module combines the connected hitting-set / low-expansion dichotomy
(`PaperLib.Combinatorics.SimpleGraph.BalancedSeparator.HittingSet`) with the
Alon–Seymour–Thomas separator modification framework
(`PaperLib.Combinatorics.SimpleGraph.BalancedSeparator.SeparatorCore`) to establish linear-in-$h$
$O(h\sqrt{n})$ balanced vertex separators in $K_h$-minor-free graphs.

## Main declarations

- `SimpleGraph.exists_modification_of_isSeparatorTriple_unconditional`: unconditional form of
  Claim 4.2 (`\label{clm:available-modification}`) removing the auxiliary hitting-set hypothesis
  via `SimpleGraph.exists_low_expansion_or_connected_hitting_set_natCard`.
- `SimpleGraph.exists_isBalancedSeparator_of_not_isMinor_completeGraph`: **Theorem 1.2**
  (`\label{thm:main}`), proving that for every `h ≥ 3` and every finite $K_h$-minor-free graph `G`,
  there exists a balanced separator `S : Set V` with
  `|S| ≤ min (Nat.card V) (21 * h * √(Nat.card V))`.
- `SimpleGraph.exists_isBalancedSeparator_of_not_hasCliqueMinor`: equivalent `[Fintype V]` form of
  Theorem 1.2 phrased with `SimpleGraph.HasCliqueMinor` and `Fintype.card V`.
- `SimpleGraph.exists_finset_isBalancedSeparator_of_not_hasCliqueMinor`: `Finset V` form of
  Theorem 1.2 for finite graphs.
- `SimpleGraph.alonSeymourThomas_conjecture`: unconditional resolution of the Alon–Seymour–Thomas
  conjecture (Conjecture 1.1, `\label{conj:ast}`) with explicit constant `C = 21`.
- Concrete non-vacuity and sharpness witnesses on nontrivial graphs:
  `SimpleGraph.not_hasCliqueMinor_pathGraph_three`,
  `SimpleGraph.exists_isBalancedSeparator_pathGraph_three`, and
  `SimpleGraph.card_ge_third_of_isBalancedSeparator_top` (showing $K_n$ requires a balanced
  separator of size at least `n / 3`, so the $K_h$-minor-free hypothesis cannot be dropped for
  linear-in-$n$ vs. $\sqrt{n}$ separation).
-/

section

namespace SimpleGraph

open PaperLib.SimpleGraph

/-! ### 1. Unconditional Availability of a Modification -/

section MainTheorems

variable {V : Type*}

/-! ### 2. Explicit Balanced Separator Theorem -/

/-- **Explicit balanced separator bound for $K_h$-minor-free graphs**: for every integer `h ≥ 3`
and every finite $K_h$-minor-free graph `G` on `V`, there exists a balanced separator `S ⊆ V` such
that `|S| ≤ min (Nat.card V) (21 * h * √(Nat.card V))`. -/
theorem exists_isBalancedSeparator_of_not_isMinor_completeGraph [Finite V] {G : SimpleGraph V}
    {h : ℕ} (hh : 3 ≤ h) (hfree : ¬ IsMinor (completeGraph (Fin h)) G) :
    ∃ S : Set V, IsBalancedSeparator G S ∧
      (S.ncard : ℝ) ≤ min (Nat.card V : ℝ) (21 * (h : ℝ) * Real.sqrt (Nat.card V : ℝ)) := by
  obtain ⟨S, hSbal, hSbd⟩ := exists_isBalancedSeparator_of_hitting (c := 11) (by norm_num) hh hfree
    fun hsmall U hUconn ↦ by
      have hhpos : (0 : ℝ) < (h : ℝ) := by exact_mod_cast (by omega : 0 < h)
      have hℓ : 1 ≤ Real.sqrt (Nat.card V : ℝ) / (h : ℝ) := by
        rw [one_le_div hhpos, ← Real.sqrt_sq (Nat.cast_nonneg h)]
        exact Real.sqrt_le_sqrt (by exact_mod_cast hsmall.le)
      exact hitting_set_on_induce_to_ambient (G := G) (h := h)
        (ℓ := Real.sqrt (Nat.card V : ℝ) / (h : ℝ)) (U := U) fun A hA ↦
          (G.induce U).exists_low_expansion_or_connected_hitting_set_natCard hUconn hh hℓ A hA
  refine ⟨S, hSbal, hSbd.trans (min_le_min_left _ ?_)⟩
  have hnn : 0 ≤ (h : ℝ) * Real.sqrt (Nat.card V : ℝ) := by positivity
  nlinarith

/-- **`[Fintype V]` / `HasCliqueMinor` balanced separator bound**: every $K_h$-minor-free graph
(`h ≥ 3`) on a finite vertex type `V` admits a balanced separator `S ⊆ V` with
`|S| ≤ min (Fintype.card V) (21 * h * √(Fintype.card V))`. -/
theorem exists_isBalancedSeparator_of_not_hasCliqueMinor [Fintype V] {G : SimpleGraph V}
    {h : ℕ} (hh : 3 ≤ h) (hfree : ¬ G.HasCliqueMinor h) :
    ∃ S : Set V, IsBalancedSeparator G S ∧
      (S.ncard : ℝ) ≤ min (Fintype.card V : ℝ) (21 * (h : ℝ) * Real.sqrt (Fintype.card V : ℝ)) := by
  have hfree' : ¬ IsMinor (completeGraph (Fin h)) G := by
    rwa [hasCliqueMinor_iff] at hfree
  simpa only [Nat.card_eq_fintype_card] using
    exists_isBalancedSeparator_of_not_isMinor_completeGraph hh hfree'

/-- **`Finset V` balanced separator bound**: every $K_h$-minor-free graph (`h ≥ 3`) on a finite
vertex type `V` admits a balanced separator `S : Finset V` with
`|S| ≤ min (Fintype.card V) (21 * h * √(Fintype.card V))`. -/
theorem exists_finset_isBalancedSeparator_of_not_hasCliqueMinor [Fintype V] {G : SimpleGraph V}
    {h : ℕ} (hh : 3 ≤ h) (hfree : ¬ G.HasCliqueMinor h) :
    ∃ S : Finset V, IsBalancedSeparator G (S : Set V) ∧
      (S.card : ℝ) ≤ min (Fintype.card V : ℝ) (21 * (h : ℝ) * Real.sqrt (Fintype.card V : ℝ)) := by
  classical
  obtain ⟨S, hSbal, hScard⟩ := exists_isBalancedSeparator_of_not_hasCliqueMinor hh hfree
  refine ⟨S.toFinset, ?_, ?_⟩
  · simpa only [Set.coe_toFinset] using hSbal
  · simpa only [Set.ncard_eq_toFinset_card'] using hScard

/-! ### 3. Resolution of the Alon–Seymour–Thomas Conjecture -/

/-- **Linear balanced separator theorem for all `t : ℕ`** (Kawarabayashi–Reed / linear
Alon–Seymour–Thomas bound): for every `t : ℕ` and every finite graph `G` on `V` containing no
`K_t`-minor, there is a balanced separator `S : Finset V` with
`#S ≤ 21 * t * √(Fintype.card V)`. -/
theorem exists_finset_isBalancedSeparator_all_t [Fintype V] (G : SimpleGraph V) (t : ℕ)
    (hfree : ¬ IsMinor (completeGraph (Fin t)) G) :
    ∃ S : Finset V, IsBalancedSeparator G (S : Set V) ∧
      (S.card : ℝ) ≤ 21 * (t : ℝ) * Real.sqrt (Fintype.card V : ℝ) := by
  classical
  by_cases ht3 : 3 ≤ t
  · have hfree' : ¬ G.HasCliqueMinor t := by
      rwa [hasCliqueMinor_iff]
    obtain ⟨S, hSbal, hScard⟩ := exists_finset_isBalancedSeparator_of_not_hasCliqueMinor ht3 hfree'
    exact ⟨S, hSbal, hScard.trans (min_le_right _ _)⟩
  · interval_cases t
    · exfalso
      apply hfree
      exact ⟨fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i,
        fun {i} ↦ Fin.elim0 i, fun {i} ↦ Fin.elim0 i⟩
    · by_cases hV : Nonempty V
      · obtain ⟨v₀⟩ := hV
        exfalso
        apply hfree
        refine ⟨fun _ ↦ {v₀}, fun _ ↦ ⟨v₀, rfl⟩, fun _ ↦ ?_,
          fun {i j} hij ↦ absurd (Subsingleton.elim i j) hij,
          fun {i j} hadj ↦ absurd (Subsingleton.elim i j) hadj.ne⟩
        have : Nonempty ({v₀} : Set V) := ⟨⟨v₀, rfl⟩⟩
        exact ⟨fun x y ↦ by
          have hx : x = ⟨v₀, rfl⟩ := Subtype.ext x.2
          have hy : y = ⟨v₀, rfl⟩ := Subtype.ext y.2
          subst hx hy; exact .refl _⟩
      · refine ⟨∅, ?_, by simp⟩
        rw [isBalancedSeparator_iff_fintypeCard]
        intro C
        obtain ⟨x, -⟩ := C.nonempty_supp
        exact False.elim (hV ⟨x.1⟩)
    · by_cases hn2 : 2 ≤ Fintype.card V
      · refine ⟨∅, ?_, by simp⟩
        rw [isBalancedSeparator_iff_fintypeCard]
        intro C
        obtain ⟨x, hx⟩ := C.nonempty_supp
        have hsub : Subtype.val '' C.supp ⊆ ({x.1} : Set V) := by
          rintro y ⟨z, hz, rfl⟩
          rw [Set.mem_singleton_iff]
          have hreach : (G.induce (((∅ : Finset V) : Set V)ᶜ)).Reachable z x :=
            ConnectedComponent.exact
              (((C.mem_supp_iff z).mp hz).trans ((C.mem_supp_iff x).mp hx).symm)
          obtain ⟨p⟩ := hreach
          cases p with
          | nil => rfl
          | cons hadj _ =>
            rename_i b _
            exfalso
            apply hfree
            have hab : G.Adj z.1 b.1 := hadj
            refine ⟨fun i : Fin 2 ↦ if i = 0 then {z.1} else {b.1}, ?_, ?_, ?_, ?_⟩
            · intro i; fin_cases i <;> simp
            · intro i
              fin_cases i
              · change (G.induce ({z.1} : Set V)).Connected
                have : Nonempty ({z.1} : Set V) := ⟨⟨z.1, rfl⟩⟩
                exact ⟨fun a c ↦ by
                  have heq : a = c := Subtype.ext (a.2.trans c.2.symm)
                  subst heq; exact .refl _⟩
              · change (G.induce ({b.1} : Set V)).Connected
                have : Nonempty ({b.1} : Set V) := ⟨⟨b.1, rfl⟩⟩
                exact ⟨fun a c ↦ by
                  have heq : a = c := Subtype.ext (a.2.trans c.2.symm)
                  subst heq; exact .refl _⟩
            · intro i j hij
              fin_cases i <;> fin_cases j <;> simp_all [hab.ne, hab.ne.symm]
            · intro i j hadj'
              fin_cases i <;> fin_cases j
              · exact absurd rfl hadj'.ne
              · exact ⟨z.1, by simp, b.1, by simp, hab⟩
              · exact ⟨b.1, by simp, z.1, by simp, hab.symm⟩
              · exact absurd rfl hadj'.ne
        have hncard : (Subtype.val '' C.supp).ncard ≤ 1 :=
          (Set.ncard_le_ncard hsub (Set.toFinite _)).trans (by simp)
        have h1 : ((Subtype.val '' C.supp).ncard : ℝ) ≤ 1 := by exact_mod_cast hncard
        have hn2' : (2 : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast hn2
        linarith
      · have hle1 : Fintype.card V ≤ 1 := by omega
        rcases Nat.eq_zero_or_pos (Fintype.card V) with h0 | h1
        · refine ⟨∅, ?_, by simp⟩
          rw [isBalancedSeparator_iff_fintypeCard]
          intro C
          obtain ⟨x, -⟩ := C.nonempty_supp
          have : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨x.1⟩
          omega
        · have heq1 : Fintype.card V = 1 := by omega
          refine ⟨Finset.univ, ?_, ?_⟩
          · simpa using isBalancedSeparator_univ G
          · rw [Finset.card_univ, heq1]
            norm_num

end MainTheorems

/-! ### 4. Concrete Non-Vacuity and Sharpness Witnesses -/

section Witnesses

end Witnesses

end SimpleGraph
end
end Unit337
section Unit338
-- PaperLib.Combinatorics.SimpleGraph.BalancedSeparator.MinorFreeTreewidth
/- Adapted from formal-papers PaperLib MinorFreeTreewidth. Copyright (c) 2026 The PaperLib contributors.
Released under Apache 2.0; see formal-papers/LICENSE. -/

/-!
# Joint balanced separators in clique-minor-free graphs

This Lean 4.33.1 adaptation proves a square-root separator that simultaneously balances
a vertex set and a chosen representative set. The upstream treewidth consequences and
example witnesses are omitted.
-/

section

namespace SimpleGraph

/-! ### 1. Simultaneous Vertex- and Adhesion-Balanced Separators and Rooted Tree Gluing -/

section TreewidthMinorFree

section Helpers

variable {V : Type*}

private noncomputable def compFinset [Finite V] {G : SimpleGraph V} {W : Set V}
    (D : (G.induce W).ConnectedComponent) : Finset V :=
  (Set.toFinite (Subtype.val '' D.supp)).toFinset

private lemma mem_compFinset_iff [Finite V] {G : SimpleGraph V} {W : Set V}
    {D : (G.induce W).ConnectedComponent} {v : V} :
    v ∈ compFinset D ↔ v ∈ Subtype.val '' D.supp :=
  (Set.toFinite _).mem_toFinset

private lemma coe_compFinset [Finite V] {G : SimpleGraph V} {W : Set V}
    (D : (G.induce W).ConnectedComponent) :
    (compFinset D : Set V) = Subtype.val '' D.supp :=
  (Set.toFinite _).coe_toFinset

private lemma compFinset_subset [Finite V] {G : SimpleGraph V} {W : Finset V}
    (D : (G.induce (W : Set V)).ConnectedComponent) :
    compFinset D ⊆ W := by
  intro v hv
  rcases mem_compFinset_iff.mp hv with ⟨x, -, rfl⟩
  exact x.2

private lemma disjoint_compFinset [Finite V] {G : SimpleGraph V} {W : Set V}
    {D₁ D₂ : (G.induce W).ConnectedComponent} (hne : D₁ ≠ D₂) :
    Disjoint (compFinset D₁) (compFinset D₂) := by
  rw [Finset.disjoint_left]
  intro v hv₁ hv₂
  rcases mem_compFinset_iff.mp hv₁ with ⟨x₁, hx₁, rfl⟩
  rcases mem_compFinset_iff.mp hv₂ with ⟨x₂, hx₂, hEq⟩
  have hx : x₁ = x₂ := Subtype.ext hEq.symm
  subst hx
  exact hne (((D₁.mem_supp_iff x₁).mp hx₁).symm.trans ((D₂.mem_supp_iff x₁).mp hx₂))

private lemma reachable_induce_of_walk_supp [Finite V] {G : SimpleGraph V}
    {W₁ W₂ : Finset V} {F : (G.induce (W₁ : Set V)).ConnectedComponent}
    (hsub : compFinset F ⊆ W₂) {a b : (W₁ : Set V)}
    (p : (G.induce (W₁ : Set V)).Walk a b) :
    a ∈ F.supp →
      ∃ (ha₂ : a.1 ∈ W₂) (hb₂ : b.1 ∈ W₂),
        (G.induce (W₂ : Set V)).Reachable ⟨a.1, ha₂⟩ ⟨b.1, hb₂⟩ := by
  induction p with
  | nil =>
    rename_i u
    intro hu
    have hu₂ : u.1 ∈ W₂ := hsub (mem_compFinset_iff.mpr ⟨u, hu, rfl⟩)
    exact ⟨hu₂, hu₂, .refl _⟩
  | cons hadj q ih =>
    rename_i u a' w
    intro hu
    have hu₂ : u.1 ∈ W₂ := hsub (mem_compFinset_iff.mpr ⟨u, hu, rfl⟩)
    have ha' : a' ∈ F.supp := by
      rw [F.mem_supp_iff] at hu ⊢
      exact (ConnectedComponent.eq.mpr hadj.symm.reachable).trans hu
    obtain ⟨ha'₂, hw₂, hr⟩ := ih ha'
    exact ⟨hu₂, hw₂,
      (show (G.induce (W₂ : Set V)).Adj ⟨u.1, hu₂⟩ ⟨a'.1, ha'₂⟩ from hadj).reachable.trans hr⟩

private lemma exists_compFinset_subset [Finite V] {G : SimpleGraph V} {W₁ W₂ : Finset V}
    (F : (G.induce (W₁ : Set V)).ConnectedComponent) (hsub : compFinset F ⊆ W₂) :
    ∃ D : (G.induce (W₂ : Set V)).ConnectedComponent, compFinset F ⊆ compFinset D := by
  obtain ⟨x₀, hx₀⟩ := F.nonempty_supp
  have hx₀₂ : x₀.1 ∈ W₂ := hsub (mem_compFinset_iff.mpr ⟨x₀, hx₀, rfl⟩)
  refine ⟨(G.induce (W₂ : Set V)).connectedComponentMk ⟨x₀.1, hx₀₂⟩, fun v hv ↦ ?_⟩
  rcases mem_compFinset_iff.mp hv with ⟨y, hy, rfl⟩
  obtain ⟨p⟩ := ConnectedComponent.exact
    (((F.mem_supp_iff x₀).mp hx₀).trans ((F.mem_supp_iff y).mp hy).symm)
  obtain ⟨_, hy₂, hr⟩ := reachable_induce_of_walk_supp hsub p hx₀
  exact mem_compFinset_iff.mpr ⟨⟨y.1, hy₂⟩,
    (ConnectedComponent.mem_supp_iff _ _).mpr (ConnectedComponent.eq.mpr hr.symm), rfl⟩

private lemma exists_finset_subset_balanced [Finite V] [DecidableEq V] {G : SimpleGraph V} {h : ℕ}
    (hfree : ¬ IsMinor (completeGraph (Fin h)) G) (A : Finset V) :
    ∃ S : Finset V, S ⊆ A ∧
      (S.card : ℝ) ≤ 21 * (h : ℝ) * Real.sqrt (A.card : ℝ) ∧
      ∀ D : (G.induce ((A \ S : Finset V) : Set V)).ConnectedComponent,
        3 * (compFinset D).card ≤ 2 * A.card := by
  cases nonempty_fintype V
  have hfreeA : ¬ IsMinor (completeGraph (Fin h)) (G.induce (A : Set V)) :=
    fun hmin ↦ hfree (hmin.trans (IsMinor.of_injective_of_adj Subtype.coe_injective (fun _ _ hAdj ↦ hAdj)))
  obtain ⟨S', hS'bal, hS'card⟩ :=
    exists_finset_isBalancedSeparator_all_t (G.induce (A : Set V)) h hfreeA
  have hcardA : Fintype.card (A : Set V) = A.card := Fintype.card_coe A
  rw [hcardA] at hS'card
  let S : Finset V := S'.map ⟨Subtype.val, Subtype.coe_injective⟩
  refine ⟨S, ?_, ?_, fun D ↦ ?_⟩
  · intro v hv
    rcases Finset.mem_map.mp hv with ⟨x, -, rfl⟩
    exact x.2
  · simpa only [S, Finset.card_map] using hS'card
  · obtain ⟨x₀, hx₀⟩ := D.nonempty_supp
    let φ : G.induce ((A \ S : Finset V) : Set V) →g
        (G.induce (A : Set V)).induce ((S' : Set (A : Set V))ᶜ) :=
      { toFun := fun x ↦ ⟨⟨x.1, (Finset.mem_sdiff.mp x.2).1⟩,
          fun hxS' ↦ (Finset.mem_sdiff.mp x.2).2 (Finset.mem_map.mpr ⟨_, hxS', rfl⟩)⟩
        map_rel' := fun hadj ↦ hadj }
    let D' :=
      ((G.induce (A : Set V)).induce ((S' : Set (A : Set V))ᶜ)).connectedComponentMk (φ x₀)
    have hsub_img : (compFinset D : Set V) ⊆ Subtype.val '' (Subtype.val '' D'.supp) := by
      intro v hv
      rcases mem_compFinset_iff.mp hv with ⟨y, hy, rfl⟩
      have hreach : (G.induce ((A \ S : Finset V) : Set V)).Reachable x₀ y :=
        ConnectedComponent.exact
          (((D.mem_supp_iff x₀).mp hx₀).trans ((D.mem_supp_iff y).mp hy).symm)
      have hmem' : φ y ∈ D'.supp :=
        (D'.mem_supp_iff _).mpr (ConnectedComponent.eq.mpr (hreach.map φ).symm)
      exact ⟨(φ y).1, ⟨φ y, hmem', rfl⟩, rfl⟩
    have hncard : (compFinset D).card ≤ (Subtype.val '' D'.supp).ncard := by
      rw [← Set.ncard_coe_finset]
      exact (Set.ncard_le_ncard hsub_img (Set.toFinite _)).trans
        (by rw [Set.ncard_image_of_injective _ Subtype.coe_injective])
    have hD' := (PaperLib.SimpleGraph.isBalancedSeparator_iff_fintypeCard _ _).mp hS'bal D'
    rw [hcardA] at hD'
    have hcast : ((compFinset D).card : ℝ) ≤ 2 * (A.card : ℝ) / 3 :=
      (Nat.cast_le.mpr hncard).trans hD'
    have h3 : (3 * (compFinset D).card : ℝ) ≤ (2 * A.card : ℝ) := by
      linarith
    exact_mod_cast h3

private lemma exists_joint_balanced_separator_aux [Finite V] [DecidableEq V] {G : SimpleGraph V}
    {h : ℕ} (hfree : ¬ IsMinor (completeGraph (Fin h)) G) (Z : Finset V) :
    ∀ k : ℕ, ∀ A : Finset V, A.card = k →
      ∃ S : Finset V, S ⊆ A ∧
        (S.card : ℝ) ≤ (231 / 2 : ℝ) * (h : ℝ) * Real.sqrt (A.card : ℝ) ∧
        ∀ D : (G.induce ((A \ S : Finset V) : Set V)).ConnectedComponent,
          3 * (compFinset D).card ≤ 2 * A.card ∧ 3 * (Z ∩ compFinset D).card ≤ 2 * Z.card := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro A hk
    rcases Nat.eq_zero_or_pos k with rfl | hk_pos
    · have hA : A = ∅ := Finset.card_eq_zero.mp hk
      refine ⟨∅, Finset.empty_subset A, ?_, fun D ↦ ?_⟩
      · simp only [Finset.card_empty, CharP.cast_eq_zero]
        positivity
      · obtain ⟨x, -⟩ := D.nonempty_supp
        subst hA
        exact False.elim (Finset.notMem_empty x.1 x.2)
    · obtain ⟨S₁, hS₁_sub, hS₁_card, hS₁_bal⟩ := exists_finset_subset_balanced hfree A
      by_cases hall : ∀ D : (G.induce ((A \ S₁ : Finset V) : Set V)).ConnectedComponent,
          3 * (Z ∩ compFinset D).card ≤ 2 * Z.card
      · refine ⟨S₁, hS₁_sub, ?_, fun D ↦ ⟨hS₁_bal D, hall D⟩⟩
        have hnonneg : (0 : ℝ) ≤ (h : ℝ) * Real.sqrt (A.card : ℝ) := by positivity
        linarith
      · push Not at hall
        obtain ⟨D₀, hD₀_heavy⟩ := hall
        let A₁ : Finset V := compFinset D₀
        change 2 * Z.card < 3 * (Z ∩ A₁).card at hD₀_heavy
        have hA₁_sub : A₁ ⊆ A \ S₁ := compFinset_subset D₀
        have hA₁_bal : 3 * A₁.card ≤ 2 * A.card := hS₁_bal D₀
        have hA₁_lt : A₁.card < k := by omega
        have hother : ∀ D : (G.induce ((A \ S₁ : Finset V) : Set V)).ConnectedComponent,
            D ≠ D₀ → 3 * (Z ∩ compFinset D).card ≤ 2 * Z.card := fun D hne ↦ by
          have hdisj : Disjoint (Z ∩ compFinset D) (Z ∩ A₁) :=
            (disjoint_compFinset hne).inf_left' Z |>.inf_right' Z
          have hle_Z : (Z ∩ compFinset D).card + (Z ∩ A₁).card ≤ Z.card := by
            rw [← Finset.card_union_of_disjoint hdisj]
            exact Finset.card_le_card
              (Finset.union_subset Finset.inter_subset_left Finset.inter_subset_left)
          omega
        obtain ⟨S₂, hS₂_sub, hS₂_card, hS₂_bal⟩ := ih A₁.card hA₁_lt A₁ rfl
        let S : Finset V := S₁ ∪ S₂
        refine ⟨S, Finset.union_subset hS₁_sub (hS₂_sub.trans (hA₁_sub.trans Finset.sdiff_subset)),
          ?_, fun F ↦ ?_⟩
        · have hsq : (A₁.card : ℝ) ≤ ((9 / 11 : ℝ) * Real.sqrt (A.card : ℝ)) ^ 2 := by
            have hcast : 3 * (A₁.card : ℝ) ≤ 2 * (A.card : ℝ) := by exact_mod_cast hA₁_bal
            have hn0 : (0 : ℝ) ≤ (A.card : ℝ) := Nat.cast_nonneg _
            have hsqrt_sq : Real.sqrt (A.card : ℝ) ^ 2 = (A.card : ℝ) := Real.sq_sqrt hn0
            nlinarith
          have hsqrt_A₁ : Real.sqrt (A₁.card : ℝ) ≤ (9 / 11 : ℝ) * Real.sqrt (A.card : ℝ) := by
            rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ (9 / 11 : ℝ) * Real.sqrt (A.card : ℝ))]
            exact Real.sqrt_le_sqrt hsq
          have hS₂_bound : (S₂.card : ℝ) ≤
              (231 / 2 : ℝ) * (h : ℝ) * ((9 / 11 : ℝ) * Real.sqrt (A.card : ℝ)) :=
            hS₂_card.trans (mul_le_mul_of_nonneg_left hsqrt_A₁ (by positivity))
          have hScard_nat : (S.card : ℝ) ≤ (S₁.card : ℝ) + (S₂.card : ℝ) := by
            exact_mod_cast Finset.card_union_le S₁ S₂
          linarith
        · have hF_sub₁ : compFinset F ⊆ A \ S₁ :=
            (compFinset_subset F).trans (Finset.sdiff_subset_sdiff le_rfl Finset.subset_union_left)
          obtain ⟨D, hFD⟩ := exists_compFinset_subset F hF_sub₁
          have hcard₁ : 3 * (compFinset F).card ≤ 2 * A.card := by
            have hle := Finset.card_le_card hFD
            have := hS₁_bal D
            omega
          refine ⟨hcard₁, ?_⟩
          by_cases hDD₀ : D = D₀
          · subst hDD₀
            have hF_sub₂ : compFinset F ⊆ A₁ \ S₂ := fun v hv ↦ by
              have hvAS : v ∈ A \ S := compFinset_subset F hv
              exact Finset.mem_sdiff.mpr ⟨hFD hv,
                fun hvS₂ ↦ (Finset.mem_sdiff.mp hvAS).2 (Finset.mem_union_right S₁ hvS₂)⟩
            obtain ⟨E, hFE⟩ := exists_compFinset_subset F hF_sub₂
            have hleE : (Z ∩ compFinset F).card ≤ (Z ∩ compFinset E).card :=
              Finset.card_le_card (Finset.inter_subset_inter_left hFE)
            have := (hS₂_bal E).2
            omega
          · have hleD : (Z ∩ compFinset F).card ≤ (Z ∩ compFinset D).card :=
              Finset.card_le_card (Finset.inter_subset_inter_left hFD)
            have := hother D hDD₀
            omega

end Helpers

/-! ### 2. Main Sublinear Treewidth Theorems -/

section PublicTheorems

variable {V : Type*}

/-- **Simultaneous vertex- and adhesion-balanced separator lemma**: in any finite simple graph `G`
excluding $K_h$ (`completeGraph (Fin h)`) as a minor, for every pair of subsets `A, Z : Set V`,
there exists a subset `S ⊆ A` with `S.ncard ≤ (231 / 2) * h * √(A.ncard)` such that every
connected component `D` of `G.induce (A \ S)` satisfies both `3 * |D| ≤ 2 * |A|` and
`3 * |Z ∩ D| ≤ 2 * |Z|`. -/
theorem exists_joint_balanced_separator_of_not_isMinor_completeGraph [Finite V]
    {G : SimpleGraph V} {h : ℕ} (hfree : ¬ IsMinor (completeGraph (Fin h)) G) (A Z : Set V) :
    ∃ S : Set V, S ⊆ A ∧
      (S.ncard : ℝ) ≤ (231 / 2 : ℝ) * (h : ℝ) * Real.sqrt (A.ncard : ℝ) ∧
      ∀ D : (G.induce (A \ S)).ConnectedComponent,
        3 * (Subtype.val '' D.supp).ncard ≤ 2 * A.ncard ∧
        3 * (Z ∩ Subtype.val '' D.supp).ncard ≤ 2 * Z.ncard := by
  cases nonempty_fintype V
  classical
  let A' : Finset V := A.toFinset
  let Z' : Finset V := Z.toFinset
  obtain ⟨S', hS'A, hS'card, hS'bal⟩ :=
    exists_joint_balanced_separator_aux hfree Z' A'.card A' rfl
  have hAS_eq : ((A' \ S' : Finset V) : Set V) = A \ (S' : Set V) := by
    rw [Finset.coe_sdiff, Set.coe_toFinset]
  refine ⟨(S' : Set V), ?_, ?_, fun D ↦ ?_⟩
  · exact (Finset.coe_subset.mpr hS'A).trans (by simp [A'])
  · have hAcard : A.ncard = A'.card := by
      rw [← Set.coe_toFinset A, Set.ncard_coe_finset]
    simpa only [Set.ncard_coe_finset, hAcard] using hS'card
  · obtain ⟨x₀, hx₀⟩ := D.nonempty_supp
    have hx₀' : x₀.1 ∈ ((A' \ S' : Finset V) : Set V) := by
      rw [hAS_eq]; exact x₀.2
    let φ : G.induce (A \ (S' : Set V)) →g G.induce ((A' \ S' : Finset V) : Set V) :=
      { toFun := fun x ↦ ⟨x.1, by rw [hAS_eq]; exact x.2⟩
        map_rel' := fun hadj ↦ hadj }
    let D' := (G.induce ((A' \ S' : Finset V) : Set V)).connectedComponentMk ⟨x₀.1, hx₀'⟩
    have hsub : Subtype.val '' D.supp ⊆ (compFinset D' : Set V) := by
      rw [coe_compFinset]
      rintro v ⟨y, hy, rfl⟩
      have hreach : (G.induce (A \ (S' : Set V))).Reachable x₀ y :=
        ConnectedComponent.exact
          (((D.mem_supp_iff x₀).mp hx₀).trans ((D.mem_supp_iff y).mp hy).symm)
      exact ⟨φ y, (D'.mem_supp_iff _).mpr (ConnectedComponent.eq.mpr (hreach.map φ).symm), rfl⟩
    obtain ⟨h1, h2⟩ := hS'bal D'
    have hAcard : A.ncard = A'.card := by
      rw [← Set.coe_toFinset A, Set.ncard_coe_finset]
    have hZcard : Z.ncard = Z'.card := by
      rw [← Set.coe_toFinset Z, Set.ncard_coe_finset]
    have hDle : (Subtype.val '' D.supp).ncard ≤ (compFinset D').card := by
      rw [← Set.ncard_coe_finset]
      exact Set.ncard_le_ncard hsub (Set.toFinite _)
    have hZsub : Z ∩ Subtype.val '' D.supp ⊆ ((Z' ∩ compFinset D' : Finset V) : Set V) := by
      rw [Finset.coe_inter, Set.coe_toFinset]
      exact Set.inter_subset_inter_right Z hsub
    have hZle : (Z ∩ Subtype.val '' D.supp).ncard ≤ (Z' ∩ compFinset D').card := by
      rw [← Set.ncard_coe_finset]
      exact Set.ncard_le_ncard hZsub (Set.toFinite _)
    omega

end PublicTheorems
end TreewidthMinorFree
end SimpleGraph
end
end Unit338
section Unit339
-- PlaneEuler433.K5Obstruction
/-! K5 cannot be a connected branch-set minor of a planar rotation graph.
The finite obstruction is proved by Euler face counting. -/

open scoped Classical
namespace SimpleGraph
private abbrev KG := completeGraph (Fin 5)
private theorem edge_count : KG.edgeSet.ncard = 10 := by
  rw [← KG.coe_edgeFinset, Set.ncard_coe_finset]
  change (⊤ : SimpleGraph (Fin 5)).edgeFinset.card = 10
  simpa [Nat.choose] using (card_edgeFinset_top_eq_card_choose_two (V := Fin 5))
private theorem iso_count : isoCount KG = 0 := by
  unfold isoCount
  rw [Nat.card_eq_fintype_card, Fintype.card_eq_zero_iff]
  refine ⟨fun ⟨v, hv⟩ => ?_⟩
  have h0 := hv 0
  have h1 := hv 1
  simp only [KG, top_adj, not_not] at h0 h1
  have h01 : (0 : Fin 5) = 1 := h0.symm.trans h1
  norm_num at h01
private theorem component_count : compCount KG = 1 := by
  have hconn : KG.Connected := connected_top
  letI : Subsingleton KG.ConnectedComponent := hconn.preconnected.subsingleton_connectedComponent
  unfold compCount
  letI : Nonempty KG.ConnectedComponent := ⟨KG.connectedComponentMk 0⟩
  exact Nat.card_unique

theorem k5_no_planar_rotation (R : KG.RotationScheme) : ¬ R.IsPlanarMap := by
  classical
  intro hp
  letI : Fintype R.Face := Fintype.ofFinite _
  have hF : Fintype.card R.Face = 7 := by
    have he : Nat.card KG.edgeSet = 10 := by
      rw [Nat.card_coe_set_eq]
      exact edge_count
    have ho : permOrbitCount R.facePerm = Fintype.card R.Face :=
      Nat.card_eq_fintype_card
    unfold RotationScheme.IsPlanarMap RotationScheme.eulerChar
      RotationScheme.faceCount at hp
    rw [he, component_count, iso_count, ho] at hp
    simp only [Nat.card_eq_fintype_card, Fintype.card_fin] at hp
    omega
  have hconn : KG.Connected := connected_top
  have hnotshort (t : R.Face) : ¬ (R.fiber t).card < 3 := by
    intro ht
    have hall (u : R.Face) : u = t := by
      have hr : KG.Reachable t.out.fst u.out.fst := hconn.preconnected _ _
      have hq := R.short_inj t.out u.out (R.short_fixed t ht) hr
      calc
        u = R.q u.out := (Quotient.out_eq u).symm
        _ = R.q t.out := hq.symm
        _ = t := Quotient.out_eq t
    have hOne : Fintype.card R.Face = 1 :=
      Fintype.card_eq_one_iff.mpr ⟨t, hall⟩
    omega
  have hf : Fintype.card KG.Dart = ∑ t : R.Face, (R.fiber t).card := by
    let S : Finset KG.Dart := Finset.univ
    let T : Finset R.Face := Finset.univ
    have h := Finset.card_eq_sum_card_fiberwise (s := S) (t := T)
      (f := R.q) (fun _ _ => Finset.mem_univ _)
    calc
      Fintype.card KG.Dart = S.card := by simp [S]
      _ = ∑ t ∈ T, (S.filter (fun d => R.q d = t)).card := h
      _ = ∑ t : R.Face, (R.fiber t).card := by
        change (∑ t : R.Face, (S.filter (fun d => R.q d = t)).card) = ∑ t : R.Face, (R.fiber t).card
        apply Finset.sum_congr rfl
        intro t _
        congr 1
        ext d
        simp [S, RotationScheme.fiber]
  have hface : 3 * Fintype.card R.Face ≤ Fintype.card KG.Dart := by
    calc
      3 * Fintype.card R.Face = ∑ _t : R.Face, 3 := by simp [mul_comm]
      _ ≤ ∑ t : R.Face, (R.fiber t).card := by
        apply Finset.sum_le_sum
        intro t _
        have ht := hnotshort t
        omega
      _ = Fintype.card KG.Dart := hf.symm
  have hD : Fintype.card KG.Dart = 20 := by
    rw [KG.dart_card_eq_twice_card_edges]
    have hE : KG.edgeFinset.card = 10 := by
      have hE := edge_count
      rw [← KG.coe_edgeFinset, Set.ncard_coe_finset] at hE
      exact hE
    omega
  omega
end SimpleGraph

namespace SimpleGraph
/-- A graph admitting a planar rotation has no explicit connected branch-set K5 minor. -/
theorem planar_rotation_no_k5_branch_minor
    {V : Type*} [Finite V] {G : SimpleGraph V} {R : G.RotationScheme}
    (hP : R.IsPlanarMap) :
    ¬ ∃ B : Fin 5 → Set V,
      (∀ w, (B w).Nonempty) ∧
      (∀ w, (G.induce (B w)).Connected) ∧
      (∀ {w₁ w₂}, w₁ ≠ w₂ → Disjoint (B w₁) (B w₂)) ∧
      (∀ {w₁ w₂}, (completeGraph (Fin 5)).Adj w₁ w₂ →
        ∃ u ∈ B w₁, ∃ v ∈ B w₂, G.Adj u v) := by
  rintro ⟨B, hne, hconn, hdisj, hadj⟩
  obtain ⟨RK, hRK⟩ := hP.exists_of_branchSets B hne hconn hdisj hadj
  exact k5_no_planar_rotation RK hRK
end SimpleGraph
end Unit339
section Unit340
-- ryo.TargetPlaneK5
/-! The official plane witness excludes K5 branch-set models. -/

namespace ryo.Planar.TargetPlaneK5

open ryo.PlaneDrawingBridge

/-- A simple graph with the official plane witness has no connected branch-set K5 minor. -/
theorem no_k5_branch_minor_of_plane {n : ℕ} (g : AtlasA.Graph n)
    (hs : AtlasA.simple g) (hp : AtlasA.plane g) :
    ¬ ∃ B : Fin 5 → Set (Fin n),
      (∀ w, (B w).Nonempty) ∧
      (∀ w, ((graph g).induce (B w)).Connected) ∧
      (∀ {w₁ w₂}, w₁ ≠ w₂ → Disjoint (B w₁) (B w₂)) ∧
      (∀ {w₁ w₂}, (SimpleGraph.completeGraph (Fin 5)).Adj w₁ w₂ →
        ∃ u ∈ B w₁, ∃ v ∈ B w₂, (graph g).Adj u v) := by
  obtain ⟨pos, hdraw⟩ := straightLineDrawing_of_plane g hs hp
  have hdraw' : (graph g).IsStraightLinePlanarDrawing pos := hdraw
  exact SimpleGraph.planar_rotation_no_k5_branch_minor
    (SimpleGraph.isPlanarMap_geomCCWRotationScheme (graph g) pos hdraw')

/-- The official plane witness excludes the connected-branch-set K5 minor. -/
theorem no_k5_minor_of_plane {n : ℕ} (g : AtlasA.Graph n)
    (hs : AtlasA.simple g) (hp : AtlasA.plane g) :
    ¬ SimpleGraph.IsMinor (SimpleGraph.completeGraph (Fin 5)) (graph g) := by
  intro hminor
  rcases hminor with ⟨B, hne, hconn, hdisj, hadj⟩
  apply no_k5_branch_minor_of_plane g hs hp
  refine ⟨B, hne, hconn, ?_, ?_⟩
  · intro w₁ w₂ hne'
    exact hdisj hne'
  · intro w₁ w₂ hedge
    exact hadj hedge

end ryo.Planar.TargetPlaneK5
end Unit340
section Unit341
-- ryo.TargetJointSeparatorTransfer433
namespace ryo.Planar.TargetJointSeparatorTransfer433
open scoped Classical
open ryo.Planar.TargetFinalSelectedPieces
open ryo.Planar.TargetChoice
open ryo.Planar.TargetFinalMarkedCut
open ryo.QuotientTransfer

/-- The AST representative-balanced separator applied to the actual terminal quotient. -/
theorem public_final_separator_of_k5_free
    {n : ℕ} {g : AtlasA.Graph n}
    (b : PublicBounds) (P : PublicPhysicalData g b)
    (τ : ℝ) (hτ : 0 < τ)
    (U : Finset (Active (finalHeavyCut P.round.state τ)))
    (hfree : ¬ SimpleGraph.IsMinor (SimpleGraph.completeGraph (Fin 5))
      (ryo.PlaneDrawingBridge.graph g)) :
    let X := finalHeavyCut P.round.state τ
    let d := ⌈((2 ^ b.exponent : ℕ) : ℝ) / τ⌉₊
    let G := ryo.PlaneDrawingBridge.graph g
    ∃ Q : Active X → Finset (Fin n), ∃ A Y : Finset (Fin n),
      A = U.biUnion Q ∧
      A.card ≤ (1 + d * (b.diameter + 1)) * U.card ∧
      Y ⊆ A ∧
      (Y.card : ℝ) ≤ (231 / 2 : ℝ) * (5 : ℝ) * Real.sqrt (A.card : ℝ) ∧
      (badBags U Y Q).card ≤ (b.degree + 1) * Y.card ∧
      ∀ K : ((activeQuotient X).induce
        (↑(U \ badBags U Y Q) : Set (Active X))).ConnectedComponent,
        3 * K.supp.ncard ≤ 2 * U.card := by
  classical
  let X := finalHeavyCut P.round.state τ
  let G := ryo.PlaneDrawingBridge.graph g
  obtain ⟨Q, A, hAeq, hAsize, htransfer⟩ :=
    ryo.Planar.TargetFinalSeparatorTransfer.public_final_separator_transfer b P τ hτ U
  let Z : Set (Fin n) := activeRep X '' (↑U : Set (Active X))
  obtain ⟨S, hSA, hScard, hSbalance⟩ :=
    SimpleGraph.exists_joint_balanced_separator_of_not_isMinor_completeGraph
      (G := G) (h := 5) hfree (A : Set (Fin n)) Z
  let Y : Finset (Fin n) := S.toFinset
  have hYcoe : (Y : Set (Fin n)) = S := Set.coe_toFinset S
  have hYsub : Y ⊆ A := by
    apply Finset.coe_subset.mp
    rw [hYcoe]
    exact hSA
  have hYcard : (Y.card : ℝ) ≤
      (231 / 2 : ℝ) * (5 : ℝ) * Real.sqrt (A.card : ℝ) := by
    change ((S.toFinset.card : ℝ) ≤ _)
    rw [← Set.ncard_coe_finset, Set.coe_toFinset]
    simpa using hScard
  have hZcard : Z.ncard = U.card := by
    dsimp [Z]
    rw [Set.ncard_image_of_injective _ (activeRep_injective X), Set.ncard_coe_finset]
  have hrepsep : ∀ E : (G.induce (↑(A \ Y) : Set (Fin n))).ConnectedComponent,
      3 * ((Subtype.val '' E.supp) ∩ Z).ncard ≤ 2 * U.card := by
    have hbalanced' :
        ∀ E : (G.induce (↑(A \ Y) : Set (Fin n))).ConnectedComponent,
          3 * (Z ∩ Subtype.val '' E.supp).ncard ≤ 2 * Z.ncard := by
      rw [Finset.coe_sdiff, hYcoe]
      exact fun E => (hSbalance E).2
    intro E
    simpa only [Set.inter_comm, hZcard] using hbalanced' E
  obtain ⟨hbad, hquot⟩ := htransfer Y (by simpa only [Z] using hrepsep)
  refine ⟨Q, A, Y, hAeq, hAsize, hYsub, hYcard, hbad, hquot⟩

/-- The joint separator applies to every terminal public state of an official simple plane graph. -/
theorem public_final_separator_of_plane
    {n : ℕ} {g : AtlasA.Graph n}
    (hs : AtlasA.simple g) (hp : AtlasA.plane g)
    (b : PublicBounds) (P : PublicPhysicalData g b)
    (τ : ℝ) (hτ : 0 < τ)
    (U : Finset (Active (finalHeavyCut P.round.state τ))) :
    let X := finalHeavyCut P.round.state τ
    let d := ⌈((2 ^ b.exponent : ℕ) : ℝ) / τ⌉₊
    ∃ Q : Active X → Finset (Fin n), ∃ A Y : Finset (Fin n),
      A = U.biUnion Q ∧
      A.card ≤ (1 + d * (b.diameter + 1)) * U.card ∧
      Y ⊆ A ∧
      (Y.card : ℝ) ≤ (231 / 2 : ℝ) * (5 : ℝ) * Real.sqrt (A.card : ℝ) ∧
      (badBags U Y Q).card ≤ (b.degree + 1) * Y.card ∧
      ∀ K : ((activeQuotient X).induce
        (↑(U \ badBags U Y Q) : Set (Active X))).ConnectedComponent,
        3 * K.supp.ncard ≤ 2 * U.card := by
  exact public_final_separator_of_k5_free b P τ hτ U
    (ryo.Planar.TargetPlaneK5.no_k5_minor_of_plane g hs hp)

end ryo.Planar.TargetJointSeparatorTransfer433
end Unit341
section Unit342
-- ryo.TargetSeparatorRecursion
/-! The finite separator recursion is adapted from
`formalization/tcs500/PaperLib436/Hyperfinite.lean`, an experimental
Lean 4.36 development based on PaperLib. This official-version module
does not assume a planar separator theorem. It accepts a separator
witness for every induced vertex set and derives a uniform small
vertex cut. The source development records the PaperLib provenance
and Apache-2.0 license in its README. -/

open SimpleGraph
open scoped Classical
namespace ryo.Planar.TargetSeparatorRecursion

noncomputable def componentSet {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (A : Finset V)
    (D : (G.induce (A : Set V)).ConnectedComponent) : Finset V :=
  (Subtype.val '' D.supp).toFinset

noncomputable def componentSets {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (A : Finset V) : Finset (Finset V) :=
  Finset.univ.image (componentSet G A)

theorem componentSet_subset {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (A : Finset V)
    (D : (G.induce (A : Set V)).ConnectedComponent) :
    componentSet G A D ⊆ A := by
  intro v hv
  have hv' : v ∈ Subtype.val '' D.supp := by
    simpa only [componentSet, Set.mem_toFinset] using hv
  obtain ⟨x, hx, rfl⟩ := hv'
  exact x.2

theorem componentSets_cover {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (A : Finset V) {v : V} (hv : v ∈ A) :
    ∃ B ∈ componentSets G A, v ∈ B := by
  let D := (G.induce (A : Set V)).connectedComponentMk ⟨v, hv⟩
  refine ⟨componentSet G A D, Finset.mem_image.mpr ⟨D, Finset.mem_univ _, rfl⟩, ?_⟩
  apply Set.mem_toFinset.mpr
  exact ⟨⟨v, hv⟩, (D.mem_supp_iff _).mpr rfl, rfl⟩

theorem componentSets_pairwise_disjoint {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (A : Finset V) :
    ∀ B ∈ componentSets G A, ∀ C ∈ componentSets G A,
      B ≠ C → Disjoint B C := by
  intro B hB C hC hBC
  obtain ⟨D, hD, rfl⟩ := Finset.mem_image.mp hB
  obtain ⟨E, hE, rfl⟩ := Finset.mem_image.mp hC
  rw [Finset.disjoint_left]
  intro v hvD hvE
  have hvD' : v ∈ Subtype.val '' D.supp := Set.mem_toFinset.mp hvD
  have hvE' : v ∈ Subtype.val '' E.supp := Set.mem_toFinset.mp hvE
  obtain ⟨x, hxD, rfl⟩ := hvD'
  obtain ⟨y, hyE, hxy⟩ := hvE'
  have heq : x = y := Subtype.ext hxy.symm
  subst y
  have hDE : D = E :=
    ((D.mem_supp_iff x).mp hxD).symm.trans ((E.mem_supp_iff x).mp hyE)
  exact hBC (by rw [hDE])

theorem componentSets_member_subset {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (A : Finset V) {B : Finset V}
    (hB : B ∈ componentSets G A) : B ⊆ A := by
  obtain ⟨D, hD, hEq⟩ := Finset.mem_image.mp hB
  rw [← hEq]
  exact componentSet_subset G A D

theorem componentSet_lift {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (X Y : Finset V)
    (D : (G.induce (X : Set V)).ConnectedComponent)
    (hDY : componentSet G X D ⊆ Y) :
    ∃ E : (G.induce (Y : Set V)).ConnectedComponent,
      componentSet G X D ⊆ componentSet G Y E := by
  induction D using SimpleGraph.ConnectedComponent.ind with
  | _ x =>
    let toY : ((G.induce (X : Set V)).connectedComponentMk x).toSimpleGraph →g
        G.induce (Y : Set V) := {
      toFun := fun z => ⟨z.1.1, hDY (by
        apply Set.mem_toFinset.mpr
        exact ⟨z.1, z.2, rfl⟩)⟩
      map_rel' := by intro u v h; exact h }
    have hxD : x.1 ∈ componentSet G X
        ((G.induce (X : Set V)).connectedComponentMk x) := by
      apply Set.mem_toFinset.mpr
      exact ⟨x, (SimpleGraph.ConnectedComponent.mem_supp_iff _ _).mpr rfl, rfl⟩
    let xx : (Y : Set V) := ⟨x.1, hDY hxD⟩
    refine ⟨(G.induce (Y : Set V)).connectedComponentMk xx, ?_⟩
    intro w hw
    have hw' : w ∈ Subtype.val ''
        ((G.induce (X : Set V)).connectedComponentMk x).supp :=
      Set.mem_toFinset.mp hw
    obtain ⟨z, hz, rfl⟩ := hw'
    have hreach := ((G.induce (X : Set V)).connectedComponentMk x).reachable_toSimpleGraph
      ((SimpleGraph.ConnectedComponent.mem_supp_iff _ _).mpr rfl) hz
    have hreachY := hreach.map toY
    apply Set.mem_toFinset.mpr
    refine ⟨⟨z.1, hDY hw⟩, ?_, rfl⟩
    apply (SimpleGraph.ConnectedComponent.mem_supp_iff _ _).mpr
    have hEq : toY ⟨x, (SimpleGraph.ConnectedComponent.mem_supp_iff _ _).mpr rfl⟩ = xx := rfl
    have hEq' : toY ⟨z, hz⟩ = ⟨z.1, hDY hw⟩ := by apply Subtype.ext; rfl
    rw [← hEq, ← hEq']
    exact SimpleGraph.ConnectedComponent.sound hreachY.symm

theorem componentSupport_lift {V : Type*} [Fintype V] [DecidableEq V]
    (H G : SimpleGraph V) (hHG : H ≤ G) (Y : Finset V)
    (C : H.ConnectedComponent) (hCY : C.supp.toFinset ⊆ Y) :
    ∃ E : (G.induce (Y : Set V)).ConnectedComponent,
      C.supp.toFinset ⊆ componentSet G Y E := by
  induction C using SimpleGraph.ConnectedComponent.ind with
  | _ x =>
    let toY : ((H.connectedComponentMk x).toSimpleGraph) →g G.induce (Y : Set V) := {
      toFun := fun z => ⟨z.1, hCY (Set.mem_toFinset.mpr z.2)⟩
      map_rel' := by intro u v h; exact hHG h }
    have hx : x ∈ (H.connectedComponentMk x).supp :=
      (SimpleGraph.ConnectedComponent.mem_supp_iff _ _).mpr rfl
    let xx : (Y : Set V) := ⟨x, hCY (Set.mem_toFinset.mpr hx)⟩
    refine ⟨(G.induce (Y : Set V)).connectedComponentMk xx, ?_⟩
    intro w hw
    have hw' := Set.mem_toFinset.mp hw
    have hreach := (H.connectedComponentMk x).reachable_toSimpleGraph hx hw'
    have hreachY := hreach.map toY
    apply Set.mem_toFinset.mpr
    refine ⟨⟨w, hCY hw⟩, ?_, rfl⟩
    apply (SimpleGraph.ConnectedComponent.mem_supp_iff _ _).mpr
    have hEq : toY ⟨x, hx⟩ = xx := rfl
    have hEq' : toY ⟨w, hw'⟩ = ⟨w, hCY hw⟩ := by apply Subtype.ext; rfl
    rw [← hEq, ← hEq']
    exact SimpleGraph.ConnectedComponent.sound hreachY.symm

inductive CutTree {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (cSep : ℝ) (K : ℕ) : Finset V → Type _ where
  | leaf (A : Finset V) (hA : A.card ≤ K) : CutTree G cSep K A
  | node (A S : Finset V) (hA : K < A.card) (hS : S ⊆ A)
      (hcost : (S.card : ℝ) ≤ cSep * Real.sqrt (A.card : ℝ))
      (hbal : ∀ B ∈ componentSets G (A \ S), 3 * B.card ≤ 2 * A.card)
      (kids : ∀ B ∈ componentSets G (A \ S), CutTree G cSep K B) :
      CutTree G cSep K A

variable {cSep : ℝ}

noncomputable def CutTree.deleted {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {K : ℕ} {A : Finset V} : CutTree G cSep K A → Finset V
  | .leaf _ _ => ∅
  | .node A S _ _ _ _ kids =>
      S ∪ (componentSets G (A \ S)).attach.biUnion
        (fun B => (kids B.1 B.2).deleted)

noncomputable def CutTree.charge {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {K : ℕ} {A : Finset V} : CutTree G cSep K A → V → ℝ
  | .leaf _ _ => fun _ => 0
  | .node A S _ _ _ _ kids => fun v =>
      (if v ∈ A then cSep / Real.sqrt (A.card : ℝ) else 0) +
        ∑ B : (componentSets G (A \ S)), (kids B.1 B.2).charge v

theorem CutTree.charge_eq_zero_of_not_mem {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {K : ℕ} {A : Finset V}
    (T : CutTree G cSep K A) {v : V} (hv : v ∉ A) : T.charge v = 0 := by
  induction T with
  | leaf A hA => simp [CutTree.charge]
  | node A S hA hS hcost hbal kids ih =>
    simp only [CutTree.charge, if_neg hv, zero_add]
    apply Finset.sum_eq_zero
    intro B hB
    have hsub : B.1 ⊆ A := by
      obtain ⟨D, hD, hEq⟩ := Finset.mem_image.mp B.2
      rw [← hEq]
      exact (componentSet_subset G (A \ S) D).trans (Finset.sdiff_subset)
    exact ih B.1 B.2 (fun hmem => hv (hsub hmem))

theorem sum_child_charge_eq_zero {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (K : ℕ) (A S : Finset V)
    (kids : ∀ B ∈ componentSets G (A \ S), CutTree G cSep K B)
    (v : V) (hv : v ∉ A \ S) :
    (∑ B : (componentSets G (A \ S)), (kids B.1 B.2).charge v) = 0 := by
  apply Finset.sum_eq_zero
  intro B hB
  apply CutTree.charge_eq_zero_of_not_mem (kids B.1 B.2)
  intro hmem
  exact hv (componentSets_member_subset G (A \ S) B.2 hmem)

theorem sum_child_charge_eq_one {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (K : ℕ) (A S : Finset V)
    (kids : ∀ B ∈ componentSets G (A \ S), CutTree G cSep K B)
    (v : V) (hv : v ∈ A \ S) :
    ∃ B : (componentSets G (A \ S)), v ∈ B.1 ∧
      (∑ D : (componentSets G (A \ S)), (kids D.1 D.2).charge v) =
        (kids B.1 B.2).charge v := by
  obtain ⟨B, hB, hvB⟩ := componentSets_cover G (A \ S) hv
  let BB : (componentSets G (A \ S)) := ⟨B, hB⟩
  refine ⟨BB, hvB, ?_⟩
  calc
    (∑ D : (componentSets G (A \ S)), (kids D.1 D.2).charge v) =
        (kids BB.1 BB.2).charge v := by
      apply Finset.sum_eq_single BB
      · intro D hD hne
        apply CutTree.charge_eq_zero_of_not_mem (kids D.1 D.2)
        intro hvD
        have hdis := componentSets_pairwise_disjoint G (A \ S)
          B hB D.1 D.2 (by exact fun hEq => hne (Subtype.ext hEq.symm))
        exact Finset.disjoint_left.mp hdis hvB hvD
      · simp

private theorem inv_sqrt_ratio (x y : ℝ)
    (hx : 0 < x) (hy : 0 < y) (h : 3 * y ≤ 2 * x) :
    6 / Real.sqrt x ≤ 5 / Real.sqrt y := by
  have hsx : 0 < Real.sqrt x := Real.sqrt_pos.2 hx
  have hsy : 0 < Real.sqrt y := Real.sqrt_pos.2 hy
  have hxy : 36 * y ≤ 25 * x := by linarith
  have hs : 6 * Real.sqrt y ≤ 5 * Real.sqrt x := by
    nlinarith [Real.sq_sqrt hx.le, Real.sq_sqrt hy.le]
  exact (div_le_div_iff₀ hsx hsy).2 (by nlinarith)

theorem CutTree.charge_internal_bound {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {K : ℕ} {A : Finset V}
    (T : CutTree G cSep K A) (hcSep : 0 ≤ cSep) (hK : 0 < K) (hi : K < A.card)
    {v : V} (hv : v ∈ A) :
    T.charge v ≤ cSep *
      (6 / Real.sqrt (K : ℝ) - 5 / Real.sqrt (A.card : ℝ)) := by
  induction T with
  | leaf A hA => omega
  | node A S hA hS hcost hbal kids ih =>
    have hKr : (0 : ℝ) < K := by exact_mod_cast hK
    have hAr : (0 : ℝ) < A.card := by exact_mod_cast (lt_trans hK hA)
    have hKA : (K : ℝ) ≤ A.card := by exact_mod_cast hA.le
    have hroot : 1 / Real.sqrt (A.card : ℝ) ≤ 1 / Real.sqrt (K : ℝ) := by
      exact one_div_le_one_div_of_le (Real.sqrt_pos.2 hKr)
        (Real.sqrt_le_sqrt hKA)
    have hbase : cSep / Real.sqrt (A.card : ℝ) ≤
        cSep * (6 / Real.sqrt (K : ℝ) -
          5 / Real.sqrt (A.card : ℝ)) := by
      simp only [div_eq_mul_inv, one_mul] at hroot ⊢
      nlinarith [hroot]
    by_cases hvs : v ∈ S
    · have hvnot : v ∉ A \ S := by simp [hvs]
      have hsum := sum_child_charge_eq_zero G K A S kids v hvnot
      simp only [CutTree.charge, if_pos hv, hsum, add_zero]
      exact hbase
    · have hvres : v ∈ A \ S := Finset.mem_sdiff.mpr ⟨hv, hvs⟩
      obtain ⟨B, hvB, hsum⟩ := sum_child_charge_eq_one G K A S kids v hvres
      simp only [CutTree.charge, if_pos hv, hsum]
      by_cases hBi : K < B.1.card
      · have hchild := ih B.1 B.2 hBi hvB
        have hBr : (0 : ℝ) < B.1.card := by exact_mod_cast (lt_trans hK hBi)
        have hbalance : 3 * (B.1.card : ℝ) ≤ 2 * (A.card : ℝ) := by
          exact_mod_cast hbal B.1 B.2
        have hratio := inv_sqrt_ratio (A.card : ℝ) (B.1.card : ℝ)
          hAr hBr hbalance
        simp only [div_eq_mul_inv] at hratio hchild ⊢
        nlinarith [hchild, hratio]
      · have hleaf : (kids B.1 B.2).charge v = 0 := by
          cases ht : kids B.1 B.2 with
          | leaf _ _ => simp [CutTree.charge]
          | node _ _ hB _ _ _ _ => omega
        rw [hleaf]
        simpa only [add_zero] using hbase

private theorem root_charge_sum {V : Type*} [Fintype V] [DecidableEq V]
    (A : Finset V) (cSep : ℝ) (hA : A.Nonempty) :
    (∑ v : V, if v ∈ A then cSep / Real.sqrt (A.card : ℝ) else 0) =
      cSep * Real.sqrt (A.card : ℝ) := by
  have hm : (0 : ℝ) < A.card := by exact_mod_cast hA.card_pos
  have hs : Real.sqrt (A.card : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.2 hm)
  have hs2 := Real.sq_sqrt hm.le
  have hsum : (∑ v : V, if v ∈ A then cSep / Real.sqrt (A.card : ℝ) else 0) =
      (A.card : ℝ) * (cSep / Real.sqrt (A.card : ℝ)) := by
    rw [← Finset.sum_filter]
    have heq : Finset.univ.filter (· ∈ A) = A := by ext v; simp
    rw [heq]
    simp
  rw [hsum]
  field_simp
  nlinarith [congrArg (fun x : ℝ => x * cSep) hs2]

theorem CutTree.deleted_card_le_charge_sum {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {K : ℕ} {A : Finset V}
    (T : CutTree G cSep K A) :
    (T.deleted.card : ℝ) ≤ ∑ v : V, T.charge v := by
  induction T with
  | leaf A hA => simp [CutTree.deleted, CutTree.charge]
  | node A S hA hS hcost hbal kids ih =>
    have hApos : A.Nonempty := Finset.card_pos.mp (lt_of_le_of_lt (Nat.zero_le K) hA)
    have hroot := root_charge_sum A cSep hApos
    have hcard :
        ((S ∪ (componentSets G (A \ S)).attach.biUnion
          (fun B => (kids B.1 B.2).deleted)).card : ℝ) ≤
        (S.card : ℝ) + ∑ B : componentSets G (A \ S),
          ((kids B.1 B.2).deleted.card : ℝ) := by
      have h1 := Finset.card_union_le S
        ((componentSets G (A \ S)).attach.biUnion
          (fun B => (kids B.1 B.2).deleted))
      have h2 := Finset.card_biUnion_le (s := (componentSets G (A \ S)).attach)
        (t := fun B => (kids B.1 B.2).deleted)
      have h2' : ((componentSets G (A \ S)).attach.biUnion
          (fun B => (kids B.1 B.2).deleted)).card ≤
          ∑ B : componentSets G (A \ S), (kids B.1 B.2).deleted.card := by
        simpa using h2
      exact_mod_cast (Nat.le_trans h1 (Nat.add_le_add_left h2' _))
    have hchild : (∑ B : componentSets G (A \ S),
        ((kids B.1 B.2).deleted.card : ℝ)) ≤
        ∑ B : componentSets G (A \ S),
          ∑ v : V, (kids B.1 B.2).charge v := by
      apply Finset.sum_le_sum
      intro B hB
      exact ih B.1 B.2
    calc
      ((CutTree.node A S hA hS hcost hbal kids).deleted.card : ℝ) =
          ((S ∪ (componentSets G (A \ S)).attach.biUnion
            (fun B => (kids B.1 B.2).deleted)).card : ℝ) := rfl
      _ ≤ (S.card : ℝ) + ∑ B : componentSets G (A \ S),
            ((kids B.1 B.2).deleted.card : ℝ) := hcard
      _ ≤ cSep * Real.sqrt (A.card : ℝ) +
            ∑ B : componentSets G (A \ S),
              ∑ v : V, (kids B.1 B.2).charge v := by linarith
      _ = ∑ v : V, (CutTree.node A S hA hS hcost hbal kids).charge v := by
        rw [← hroot]
        rw [Finset.sum_comm, ← Finset.sum_add_distrib]
        rfl

theorem CutTree.deleted_subset {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {K : ℕ} {A : Finset V}
    (T : CutTree G cSep K A) : T.deleted ⊆ A := by
  induction T with
  | leaf A hA => simp [CutTree.deleted]
  | node A S hA hS hcost hbal kids ih =>
    intro v hv
    simp only [CutTree.deleted, Finset.mem_union, Finset.mem_biUnion] at hv
    rcases hv with hv | ⟨B, hB, hv⟩
    · exact hS hv
    · exact Finset.sdiff_subset (componentSets_member_subset G (A \ S) B.2 (ih B.1 B.2 hv))

theorem CutTree.charge_uniform_bound {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {K : ℕ} {A : Finset V}
    (T : CutTree G cSep K A) (hcSep : 0 ≤ cSep) (hK : 0 < K) (v : V) :
    T.charge v ≤ if v ∈ A then cSep * 6 / Real.sqrt (K : ℝ) else 0 := by
  by_cases hv : v ∈ A
  · rw [if_pos hv]
    by_cases hi : K < A.card
    · have hb := T.charge_internal_bound hcSep hK hi hv
      have hnonneg : 0 ≤ cSep *
          (5 / Real.sqrt (A.card : ℝ)) := by positivity
      calc
        T.charge v ≤ cSep *
          (6 / Real.sqrt (K : ℝ) - 5 / Real.sqrt (A.card : ℝ)) := hb
        _ = cSep * 6 / Real.sqrt (K : ℝ) -
              cSep * (5 / Real.sqrt (A.card : ℝ)) := by ring
        _ ≤ cSep * 6 / Real.sqrt (K : ℝ) := sub_le_self _ hnonneg
    · cases T with
      | leaf A hA => simp [CutTree.charge]; positivity
      | node A S hA hS hcost hbal kids => omega
  · rw [if_neg hv, T.charge_eq_zero_of_not_mem hv]

theorem CutTree.deleted_card_bound {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {K : ℕ} {A : Finset V}
    (T : CutTree G cSep K A) (hcSep : 0 ≤ cSep) (hK : 0 < K) :
    (T.deleted.card : ℝ) ≤
      cSep * 6 / Real.sqrt (K : ℝ) * A.card := by
  let c : ℝ := cSep * 6 / Real.sqrt (K : ℝ)
  have hsum : (∑ v : V, if v ∈ A then c else 0) = A.card * c := by
    rw [← Finset.sum_filter]
    have heq : Finset.univ.filter (· ∈ A) = A := by ext v; simp
    rw [heq]
    simp
  calc
    (T.deleted.card : ℝ) ≤ ∑ v : V, T.charge v := T.deleted_card_le_charge_sum
    _ ≤ ∑ v : V, if v ∈ A then c else 0 := by
      apply Finset.sum_le_sum
      intro v hv
      exact T.charge_uniform_bound hcSep hK v
    _ = A.card * c := hsum
    _ = c * A.card := by ring

theorem CutTree.terminal_component_bound {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {K : ℕ} {A : Finset V}
    (T : CutTree G cSep K A)
    (D : (G.induce ((A \ T.deleted : Finset V) : Set V)).ConnectedComponent) :
    (componentSet G (A \ T.deleted) D).card ≤ K := by
  induction T with
  | leaf A hA =>
    exact (Finset.card_le_card
      (componentSet_subset G (A \ (CutTree.leaf A hA).deleted) D |>.trans
        Finset.sdiff_subset)).trans hA
  | node A S hA hS hcost hbal kids ih =>
    let T : CutTree G cSep K A := .node A S hA hS hcost hbal kids
    let X := A \ T.deleted
    have hXAS : X ⊆ A \ S := by
      intro v hv
      have hvA := (Finset.mem_sdiff.mp hv).1
      have hvR := (Finset.mem_sdiff.mp hv).2
      exact Finset.mem_sdiff.mpr ⟨hvA, fun hvS => hvR (by
        simp only [T, CutTree.deleted, Finset.mem_union]
        exact Or.inl hvS)⟩
    have hCX : componentSet G X D ⊆ X := componentSet_subset G X D
    obtain ⟨E, hCE⟩ := componentSet_lift G X (A \ S) D (hCX.trans hXAS)
    let B := componentSet G (A \ S) E
    have hB : B ∈ componentSets G (A \ S) :=
      Finset.mem_image.mpr ⟨E, Finset.mem_univ _, rfl⟩
    have hCB : componentSet G X D ⊆ B := hCE
    have hCChild : componentSet G X D ⊆ B \ (kids B hB).deleted := by
      intro v hv
      apply Finset.mem_sdiff.mpr
      refine ⟨hCB hv, ?_⟩
      intro hvChild
      have hvR : v ∈ T.deleted := by
        simp only [T, CutTree.deleted, Finset.mem_union, Finset.mem_biUnion]
        exact Or.inr ⟨⟨B,hB⟩, (by simp), hvChild⟩
      exact (Finset.mem_sdiff.mp (hCX hv)).2 hvR
    obtain ⟨F, hCF⟩ := componentSet_lift G X
      (B \ (kids B hB).deleted) D hCChild
    exact (Finset.card_le_card hCF).trans (ih B hB F)

/-- The separator recursion is purely finite once a balanced separator
is available for every induced vertex set. -/
noncomputable def buildCutTree
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (cSep : ℝ) (K : ℕ)
    (hsep : ∀ A : Finset V,
      ∃ S : Finset V, S ⊆ A ∧
        (S.card : ℝ) ≤ cSep * Real.sqrt (A.card : ℝ) ∧
        ∀ B ∈ componentSets G (A \ S), 3 * B.card ≤ 2 * A.card)
    (A : Finset V) : CutTree G cSep K A := by
  by_cases hA : A.card ≤ K
  · exact .leaf A hA
  · have hA' : K < A.card := Nat.lt_of_not_ge hA
    let S := Classical.choose (hsep A)
    have hSA := (Classical.choose_spec (hsep A)).1
    have hScost := (Classical.choose_spec (hsep A)).2.1
    have hSbal := (Classical.choose_spec (hsep A)).2.2
    refine .node A S hA' hSA hScost hSbal ?_
    intro B hB
    exact buildCutTree G cSep K hsep B
termination_by A.card
decreasing_by
  have hb := hSbal B hB
  omega

theorem exists_hyperfinite_vertex_cut_with_constant
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (cSep : ℝ) (hcSep : 0 ≤ cSep) (K : ℕ) (hK : 0 < K)
    (hsep : ∀ A : Finset V,
      ∃ S : Finset V, S ⊆ A ∧
        (S.card : ℝ) ≤ cSep * Real.sqrt (A.card : ℝ) ∧
        ∀ B ∈ componentSets G (A \ S), 3 * B.card ≤ 2 * A.card)
    (A : Finset V) :
    ∃ R : Finset V, R ⊆ A ∧
      (R.card : ℝ) ≤ cSep * 6 /
        Real.sqrt (K : ℝ) * A.card ∧
      ∀ D : (G.induce ((A \ R : Finset V) : Set V)).ConnectedComponent,
        (componentSet G (A \ R) D).card ≤ K := by
  let T := buildCutTree G cSep K hsep A
  refine ⟨T.deleted, T.deleted_subset, T.deleted_card_bound hcSep hK, ?_⟩
  intro D
  exact T.terminal_component_bound D

noncomputable def incidentEdges {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (S : Finset V) : Finset (Sym2 V) :=
  S.biUnion fun v => Finset.univ.filter (fun e : Sym2 V => e ∈ G.incidenceSet v)

theorem components_small_of_isolated {V : Type*} [Fintype V] [DecidableEq V]
    (H G : SimpleGraph V) (R : Finset V) (K : ℕ) (hK : 0 < K)
    (hHG : H ≤ G) (hnoadj : ∀ u ∈ R, ∀ v, ¬H.Adj u v)
    (hcomp : ∀ D : (G.induce ((Finset.univ \ R : Finset V) : Set V)).ConnectedComponent,
      (componentSet G (Finset.univ \ R) D).card ≤ K) :
    ∀ C : H.ConnectedComponent, C.supp.toFinset.card ≤ K := by
  intro C
  by_cases hhit : ∃ u ∈ C.supp.toFinset, u ∈ R
  · obtain ⟨u, huC, huR⟩ := hhit
    have huCs : u ∈ C.supp := Set.mem_toFinset.mp huC
    have hsmall : C.supp.toFinset ⊆ {u} := by
      intro v hv
      have hvC : v ∈ C.supp := Set.mem_toFinset.mp hv
      have hreach : H.Reachable u v := C.reachable_of_mem_supp huCs hvC
      by_contra hnot
      have hne : u ≠ v := Ne.symm (by simpa using hnot)
      obtain ⟨w, hw⟩ := hreach.nonempty_neighborSet_left hne
      exact hnoadj u huR w hw
    have hc : C.supp.toFinset.card ≤ 1 := by
      calc
        C.supp.toFinset.card ≤ ({u} : Finset V).card := Finset.card_le_card hsmall
        _ = 1 := by simp
    omega
  · have hCY : C.supp.toFinset ⊆ Finset.univ \ R := by
      intro v hv
      apply Finset.mem_sdiff.mpr
      refine ⟨Finset.mem_univ _, ?_⟩
      intro hvR
      apply hhit
      exact ⟨v, hv, hvR⟩
    obtain ⟨D, hCD⟩ := componentSupport_lift H G hHG (Finset.univ \ R) C hCY
    exact (Finset.card_le_card hCD).trans (hcomp D)

noncomputable def edgeCutGraph {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (R : Finset V) : SimpleGraph V :=
  G.deleteEdges (incidentEdges G R : Set (Sym2 V))

attribute [irreducible] edgeCutGraph

theorem edgeCutGraph_eq_deleteEdges {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (R : Finset V) :
    edgeCutGraph G R = G.deleteEdges (incidentEdges G R : Set (Sym2 V)) := by
  unfold edgeCutGraph
  rfl

theorem delete_incidentEdges_components_small {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (R : Finset V) (K : ℕ) (hK : 0 < K)
    (hcomp : ∀ D : (G.induce ((Finset.univ \ R : Finset V) : Set V)).ConnectedComponent,
      (componentSet G (Finset.univ \ R) D).card ≤ K) :
    ∀ C : (edgeCutGraph G R).ConnectedComponent,
      C.supp.toFinset.card ≤ K := by
  have hHG : edgeCutGraph G R ≤ G := by
    intro u v huv
    rw [edgeCutGraph_eq_deleteEdges] at huv
    exact (SimpleGraph.deleteEdges_adj.mp huv).1
  have hnoadj : ∀ u ∈ R, ∀ v, ¬(edgeCutGraph G R).Adj u v := by
    intro u hu v huv
    rw [edgeCutGraph_eq_deleteEdges] at huv
    have hG := (SimpleGraph.deleteEdges_adj.mp huv).1
    have hF : s(u, v) ∈ incidentEdges G R := by
      unfold incidentEdges
      apply Finset.mem_biUnion.mpr
      refine ⟨u, hu, ?_⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact (G.mem_incidenceSet u v).mpr hG
    exact (SimpleGraph.deleteEdges_adj.mp huv).2 hF
  exact components_small_of_isolated (edgeCutGraph G R) G R K hK hHG hnoadj hcomp

end ryo.Planar.TargetSeparatorRecursion
end Unit342
section Unit343
-- ryo.TargetWeightedBandShift
open scoped Classical BigOperators

namespace ryo.Planar.TargetWeightedBandShift

noncomputable def edgeWeight {V : Type*} (m : V → ℝ) : Sym2 V → ℝ :=
  Sym2.lift ⟨fun x y => min (m x) (m y), by intro x y; simp [min_comm]⟩

theorem edgeWeight_nonneg {V : Type*} (m : V → ℝ)
    (hm : ∀ v, 0 ≤ m v) (e : Sym2 V) : 0 ≤ edgeWeight m e := by
  induction e using Sym2.ind with
  | _ x y => simp [edgeWeight, hm]

theorem edgeWeight_le_incident_mass {V : Type*} (m : V → ℝ)
    (G : SimpleGraph V) (v : V) (e : Sym2 V)
    (he : e ∈ G.incidenceSet v) : edgeWeight m e ≤ m v := by
  induction e using Sym2.ind with
  | _ x y =>
    obtain ⟨_, hv⟩ := G.mk'_mem_incidenceSet_iff.mp he
    rcases hv with rfl | rfl
    · simp [edgeWeight]
    · simp [edgeWeight, min_comm]

private theorem sum_biUnion_le
    {I E : Type*} [DecidableEq I] [DecidableEq E]
    (S : Finset I) (t : I → Finset E) (w : E → ℝ)
    (hw : ∀ e ∈ S.biUnion t, 0 ≤ w e) :
    (∑ e ∈ S.biUnion t, w e) ≤ ∑ i ∈ S, ∑ e ∈ t i, w e := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih =>
    have hrest : ∀ e ∈ S.biUnion t, 0 ≤ w e := by
      intro e he
      exact hw e (by simp [he])
    have hinter : 0 ≤ ∑ e ∈ t a ∩ S.biUnion t, w e := by
      apply Finset.sum_nonneg
      intro e he
      exact hw e (by simp [Finset.mem_inter.mp he |>.1])
    have hunion := Finset.sum_union_inter
      (s₁ := t a) (s₂ := S.biUnion t) (f := w)
    simp only [Finset.biUnion_insert, Finset.sum_insert ha] at *
    linarith [ih hrest]

/-- Deleting every edge incident to a vertex set charges at most `d` times
the mass of that set when the graph has maximum degree `d`. -/
theorem incident_edge_weight_le_degree_mass
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (m : V → ℝ) (hm : ∀ v, 0 ≤ m v)
    (R : Finset V) (d : ℕ) (hdeg : ∀ v, G.degree v ≤ d) :
    (∑ e ∈ ryo.Planar.TargetSeparatorRecursion.incidentEdges G R,
      edgeWeight m e) ≤ (d : ℝ) * ∑ v ∈ R, m v := by
  classical
  let t : V → Finset (Sym2 V) := fun v =>
    Finset.univ.filter (fun e => e ∈ G.incidenceSet v)
  have ht : ∀ v, (t v).card = G.degree v := by
    intro v
    have heq : t v = (G.incidenceSet v).toFinset := by
      ext e
      simp [t]
    rw [heq, ← Set.ncard_eq_toFinset_card']
    simp only [← Set.fintypeCard_eq_ncard, G.card_incidenceSet_eq_degree]
  calc
    (∑ e ∈ ryo.Planar.TargetSeparatorRecursion.incidentEdges G R,
      edgeWeight m e) = ∑ e ∈ R.biUnion t, edgeWeight m e := rfl
    _ ≤ ∑ v ∈ R, ∑ e ∈ t v, edgeWeight m e := by
      apply sum_biUnion_le
      intro e he
      exact edgeWeight_nonneg m hm e
    _ ≤ ∑ v ∈ R, (d : ℝ) * m v := by
      apply Finset.sum_le_sum
      intro v hv
      calc
        (∑ e ∈ t v, edgeWeight m e) ≤ ∑ _e ∈ t v, m v := by
          apply Finset.sum_le_sum
          intro e he
          exact edgeWeight_le_incident_mass m G v e
            (Finset.mem_filter.mp he).2
        _ = ((t v).card : ℝ) * m v := by simp
        _ = (G.degree v : ℝ) * m v := by rw [ht]
        _ ≤ (d : ℝ) * m v :=
          mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hdeg v)) (hm v)
    _ = (d : ℝ) * ∑ v ∈ R, m v := by rw [Finset.mul_sum]

/-- A uniformly shifted strip of `q` mass levels has average mass at most
`q/T` of the total mass. This version applies to every induced vertex set. -/
theorem total_boundary_mass_le
    {V : Type*} [Fintype V] [DecidableEq V]
    (U : Finset V) (m : V → ℝ) (level : V → ℕ)
    (T q : ℕ) (hm : ∀ v ∈ U, 0 ≤ m v) :
    (∑ s : Fin T, ∑ v ∈ U.filter
      (fun v => (level v + s.val) % T < q), m v) ≤
      (q : ℝ) * ∑ v ∈ U, m v := by
  classical
  have hcount : ∀ v ∈ U,
      (∑ s : Fin T, if (level v + s.val) % T < q then m v else 0) ≤
        (q : ℝ) * m v := by
    intro v hv
    have hcard := ryo.Planar.BinBoundary.badShifts_card_le T q (level v)
    calc
      _ = ((ryo.Planar.BinBoundary.badShifts T q (level v)).card : ℝ) * m v := by
        simp [ryo.Planar.BinBoundary.badShifts, Finset.sum_ite,
          Finset.sum_const_zero, Finset.sum_const]
      _ ≤ (q : ℝ) * m v :=
        mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard) (hm v hv)
  calc
    _ = ∑ v ∈ U,
        ∑ s : Fin T, if (level v + s.val) % T < q then m v else 0 := by
      simp only [Finset.sum_filter]
      rw [Finset.sum_comm]
    _ ≤ ∑ v ∈ U, (q : ℝ) * m v := by
      apply Finset.sum_le_sum
      intro v hv
      exact hcount v hv
    _ = (q : ℝ) * ∑ v ∈ U, m v := by rw [Finset.mul_sum]

theorem exists_shift_boundary_mass_le
    {V : Type*} [Fintype V] [DecidableEq V]
    (U : Finset V) (m : V → ℝ) (level : V → ℕ)
    (T q : ℕ) (hT : 0 < T) (hm : ∀ v ∈ U, 0 ≤ m v) :
    ∃ s : Fin T,
      (∑ v ∈ U.filter (fun v => (level v + s.val) % T < q), m v) ≤
        (q : ℝ) / T * ∑ v ∈ U, m v := by
  let f : Fin T → ℝ := fun s =>
    ∑ v ∈ U.filter (fun v => (level v + s.val) % T < q), m v
  let c : ℝ := (q : ℝ) / T * ∑ v ∈ U, m v
  have htotal : (∑ s : Fin T, f s) ≤ (q : ℝ) * ∑ v ∈ U, m v :=
    total_boundary_mass_le U m level T q hm
  have hc : (∑ _s : Fin T, c) = (q : ℝ) * ∑ v ∈ U, m v := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    dsimp [c]
    have hT' : (T : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hT)
    field_simp
  by_contra hn
  push Not at hn
  have hne : (Finset.univ : Finset (Fin T)).Nonempty :=
    ⟨⟨0, hT⟩, Finset.mem_univ _⟩
  have hlt : (∑ s : Fin T, c) < ∑ s : Fin T, f s :=
    Finset.sum_lt_sum_of_nonempty hne (by
      intro s hs
      exact hn s)
  exact (not_lt_of_ge htotal) (hc ▸ hlt)

/-- Comparable positive integer masses stay in the same shifted logarithmic
band when neither endpoint lies in the boundary strip. -/
theorem same_band_of_comparable_masses
    (a b s T k : ℕ) (hT : 0 < T) (hk : k < T)
    (ha : 0 < a) (hb : 0 < b)
    (hab : a ≤ b * 2 ^ k) (hba : b ≤ a * 2 ^ k)
    (hgooda : ¬((Nat.log2 a + s + k) % T < 2 * k + 1))
    (hgoodb : ¬((Nat.log2 b + s + k) % T < 2 * k + 1)) :
    (Nat.log2 a + s) / T = (Nat.log2 b + s) / T := by
  exact ryo.Planar.BinBoundary.same_bin_of_two_good
    (Nat.log2 a) (Nat.log2 b) s T k hT hk
    (ryo.Planar.BinBoundary.log2_le_add_of_le_mul_two_pow b a k hb hab)
    (ryo.Planar.BinBoundary.log2_le_add_of_le_mul_two_pow a b k ha hba)
    hgooda hgoodb

/-- A cardinality cut estimate becomes a mass-weighted estimate within one
band. The explicit factor `ratio` is the cost of the band width. -/
theorem band_cut_cost_le
    {V E : Type*} [DecidableEq V] [DecidableEq E]
    (U : Finset V) (F : Finset E) (m : V → ℝ) (w : E → ℝ)
    (base ratio eps : ℝ)
    (hbase : 0 ≤ base) (hratio : 0 ≤ ratio) (heps : 0 ≤ eps)
    (hm : ∀ v ∈ U, base ≤ m v)
    (hw : ∀ e ∈ F, w e ≤ ratio * base)
    (hcard : (F.card : ℝ) ≤ eps * U.card) :
    (∑ e ∈ F, w e) ≤ eps * ratio * ∑ v ∈ U, m v := by
  have hmass : (U.card : ℝ) * base ≤ ∑ v ∈ U, m v := by
    calc
      (U.card : ℝ) * base = ∑ _v ∈ U, base := by simp
      _ ≤ ∑ v ∈ U, m v := by
        apply Finset.sum_le_sum
        intro v hv
        exact hm v hv
  have hcost : (∑ e ∈ F, w e) ≤ (F.card : ℝ) * (ratio * base) := by
    calc
      (∑ e ∈ F, w e) ≤ ∑ _e ∈ F, ratio * base := by
        apply Finset.sum_le_sum
        intro e he
        exact hw e he
      _ = (F.card : ℝ) * (ratio * base) := by simp
  calc
    (∑ e ∈ F, w e) ≤ (F.card : ℝ) * (ratio * base) := hcost
    _ ≤ (eps * U.card) * (ratio * base) :=
      mul_le_mul_of_nonneg_right hcard (mul_nonneg hratio hbase)
    _ = (eps * ratio) * ((U.card : ℝ) * base) := by ring
    _ ≤ (eps * ratio) * ∑ v ∈ U, m v :=
      mul_le_mul_of_nonneg_left hmass (mul_nonneg heps hratio)
    _ = eps * ratio * ∑ v ∈ U, m v := by ring

end ryo.Planar.TargetWeightedBandShift
end Unit343
section Unit344
-- ryo.TargetBandMassUnion
open scoped Classical BigOperators
namespace ryo.Planar.TargetBandMassUnion

/-- A boundary strip and disjoint band cuts charge without repeated mass. -/
theorem mass_boundary_union_band_cuts
    {V I : Type*} [DecidableEq V] [DecidableEq I]
    (U R₀ : Finset V) (J : Finset I)
    (B R : I → Finset V) (m : V → ℝ) (c : ℝ)
    (hpairB : (↑J : Set I).PairwiseDisjoint B)
    (hcover : J.biUnion B = U \ R₀)
    (hRi : ∀ i ∈ J, R i ⊆ B i)
    (hcost : ∀ i ∈ J, (∑ v ∈ R i, m v) ≤ c * ∑ v ∈ B i, m v) :
    (∑ v ∈ R₀ ∪ J.biUnion R, m v) ≤
      (∑ v ∈ R₀, m v) + c * ∑ v ∈ U \ R₀, m v := by
  classical
  have hpairR : (↑J : Set I).PairwiseDisjoint R := by
    intro i hi j hj hij
    have hijB := hpairB hi hj hij
    change Disjoint (B i) (B j) at hijB
    change Disjoint (R i) (R j)
    rw [Finset.disjoint_left] at hijB ⊢
    intro v hvi hvj
    exact hijB (hRi i hi hvi) (hRi j hj hvj)
  have hRsub : J.biUnion R ⊆ U \ R₀ := by
    intro v hv
    obtain ⟨i, hi, hvi⟩ := Finset.mem_biUnion.mp hv
    rw [← hcover]
    exact Finset.mem_biUnion.mpr ⟨i, hi, hRi i hi hvi⟩
  have hdisj : Disjoint R₀ (J.biUnion R) := by
    rw [Finset.disjoint_left]
    intro v hv0 hvR
    exact (Finset.mem_sdiff.mp (hRsub hvR)).2 hv0
  calc
    (∑ v ∈ R₀ ∪ J.biUnion R, m v) =
        (∑ v ∈ R₀, m v) + ∑ v ∈ J.biUnion R, m v :=
      Finset.sum_union hdisj
    _ = (∑ v ∈ R₀, m v) + ∑ i ∈ J, ∑ v ∈ R i, m v := by
      rw [Finset.sum_biUnion hpairR]
    _ ≤ (∑ v ∈ R₀, m v) +
        ∑ i ∈ J, c * ∑ v ∈ B i, m v := by
      gcongr
      exact hcost _ ‹_›
    _ = (∑ v ∈ R₀, m v) + c * ∑ v ∈ U \ R₀, m v := by
      rw [← Finset.mul_sum, ← Finset.sum_biUnion hpairB, hcover]

end ryo.Planar.TargetBandMassUnion
end Unit344
section Unit345
-- ryo.TargetBandComponents
open scoped Classical
namespace ryo.Planar.TargetBandComponents

/-- A label constant across edges is constant along every finite walk. -/
theorem label_eq_of_reachable
    {V I : Type*} (G : SimpleGraph V) (label : V → I)
    (hedge : ∀ x y, G.Adj x y → label x = label y)
    {u v : V} (hreach : G.Reachable u v) :
    label u = label v := by
  obtain ⟨p⟩ := hreach
  induction p with
  | nil => rfl
  | cons h p ih =>
    rename_i x y z
    exact (hedge x y h).trans ih

theorem component_label_constant
    {V I : Type*} (G : SimpleGraph V) (label : V → I)
    (hedge : ∀ x y, G.Adj x y → label x = label y)
    (C : G.ConnectedComponent) {u v : V}
    (hu : u ∈ C.supp) (hv : v ∈ C.supp) :
    label u = label v := by
  have hreach : G.Reachable u v :=
    SimpleGraph.ConnectedComponent.exact
      (((C.mem_supp_iff u).mp hu).trans ((C.mem_supp_iff v).mp hv).symm)
  exact label_eq_of_reachable G label hedge hreach

end ryo.Planar.TargetBandComponents
end Unit345
section Unit346
-- ryo.TargetBandResidual
open scoped Classical
namespace ryo.Planar.TargetBandResidual
open ryo.Planar.TargetSeparatorRecursion
open ryo.Planar.TargetBandComponents

theorem residual_components_small_of_fiber_cuts
    {V I : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (A : Finset V)
    (label : V → I) (band cut : I → Finset V) (K : ℕ)
    (hedge : ∀ u ∈ A, ∀ v ∈ A, G.Adj u v → label u = label v)
    (hband : ∀ v ∈ A, v ∈ band (label v))
    (hcut : ∀ v ∈ A, v ∉ cut (label v))
    (hsmall : ∀ i : I,
      ∀ E : (G.induce (((band i) \ (cut i) : Finset V) : Set V)).ConnectedComponent,
        (componentSet G (band i \ cut i) E).card ≤ K) :
    ∀ D : (G.induce (A : Set V)).ConnectedComponent,
      (componentSet G A D).card ≤ K := by
  classical
  have hedge' : ∀ x y : (A : Set V),
      (G.induce (A : Set V)).Adj x y → label x.1 = label y.1 := by
    intro x y hxy
    exact hedge x.1 x.2 y.1 y.2 hxy
  intro D
  obtain ⟨x, hx⟩ := D.nonempty_supp
  let i := label x.1
  have hC : componentSet G A D ⊆ band i \ cut i := by
    intro w hw
    have hw' : w ∈ Subtype.val '' D.supp := Set.mem_toFinset.mp hw
    obtain ⟨y, hy, rfl⟩ := hw'
    have hlabel : label y.1 = i :=
      (component_label_constant (G.induce (A : Set V))
        (fun z => label z.1) hedge' D hx hy).symm
    have hb := hband y.1 y.2
    have hc := hcut y.1 y.2
    exact Finset.mem_sdiff.mpr ⟨by simpa [hlabel] using hb,
      by simpa [hlabel] using hc⟩
  obtain ⟨E, hDE⟩ := componentSet_lift G A (band i \ cut i) D hC
  exact (Finset.card_le_card hDE).trans (hsmall i E)

end ryo.Planar.TargetBandResidual
end Unit346
section Unit347
-- ryo.TargetWeightedVertexCutBridge
/-! Convert an actual vertex deletion in each induced graph to the
edge-weighted hereditary small-cut condition used by the private rounds. -/

open scoped Classical BigOperators

namespace ryo.Planar.TargetWeightedBandShift

open ryo.Planar.TargetSeparatorRecursion
open ryo.Planar.TargetIntrinsicCutComponents

/-- The cost of deleting every edge incident to `R`, measured by the
minimum endpoint mass on each actual graph edge. -/
theorem weighted_edgeCutGraph_cost
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (m : V → ℝ) (hm : ∀ v, 0 ≤ m v)
    (R : Finset V) (d : ℕ) (hdeg : ∀ v, G.degree v ≤ d) :
    (∑ e : G.edgeFinset,
      if (edgeCutGraph G R).Adj e.1.out.1 e.1.out.2 then 0 else
        min (m e.1.out.1) (m e.1.out.2)) ≤
      (d : ℝ) * ∑ v ∈ R, m v := by
  classical
  let F := incidentEdges G R
  have hsub : F ⊆ G.edgeFinset := by
    intro e he
    obtain ⟨v, hv, hinc⟩ := Finset.mem_biUnion.mp he
    have hinc' : e ∈ G.incidenceSet v := (Finset.mem_filter.mp hinc).2
    exact SimpleGraph.mem_edgeFinset.mpr (G.incidenceSet_subset v hinc')
  have hsym (e : G.edgeFinset) :
      s(e.1.out.1, e.1.out.2) = e.1 := Quot.out_eq _
  have hmem (e : G.edgeFinset) :
      ¬(edgeCutGraph G R).Adj e.1.out.1 e.1.out.2 ↔ e.1 ∈ F := by
    rw [edgeCutGraph_eq_deleteEdges, SimpleGraph.deleteEdges_adj]
    have hG : G.Adj e.1.out.1 e.1.out.2 := by
      change s(e.1.out.1, e.1.out.2) ∈ G.edgeSet
      rw [hsym e]
      exact SimpleGraph.mem_edgeFinset.mp e.2
    simp only [hG, true_and]
    rw [hsym e]
    simp [F]
  have hcost :
      (∑ e : G.edgeFinset,
        if (edgeCutGraph G R).Adj e.1.out.1 e.1.out.2 then 0 else
          min (m e.1.out.1) (m e.1.out.2)) =
      ∑ e ∈ F, edgeWeight m e := by
    have hpoint (e : G.edgeFinset) :
        (if (edgeCutGraph G R).Adj e.1.out.1 e.1.out.2 then 0 else
          min (m e.1.out.1) (m e.1.out.2)) =
        if e.1 ∈ F then edgeWeight m e.1 else 0 := by
      have hw : edgeWeight m e.1 = min (m e.1.out.1) (m e.1.out.2) := by
        conv_lhs => rw [← hsym e]
        simp only [edgeWeight, Sym2.lift_mk]
      by_cases ha : (edgeCutGraph G R).Adj e.1.out.1 e.1.out.2
      · have hn : e.1 ∉ F := fun h => (hmem e).mpr h |>.elim ha
        simp [ha, hn]
      · have hf : e.1 ∈ F := (hmem e).mp ha
        simp [ha, hf, hw]
    simp_rw [hpoint]
    rw [← Finset.sum_subtype G.edgeFinset (fun _ => Iff.rfl)
      (fun e => if e ∈ F then edgeWeight m e else 0)]
    rw [← Finset.sum_filter]
    congr 1
    ext e
    simp [hsub]
  rw [hcost]
  exact incident_edge_weight_le_degree_mass G m hm R d hdeg

/-- A weighted vertex cut in every induced graph supplies the actual
hereditary edge cut required by the #172 private-round construction. The
vertex-cut hypothesis remains to be proved from excluded-minor separation. -/
theorem hereditarySmallCutAt_of_weighted_vertex_cuts
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (m : V → ℝ) (hm : ∀ v, 0 ≤ m v)
    (b : ℝ) (K d : ℕ) (hK : 0 < K)
    (hdeg : ∀ (U : Finset V) (v : (↑U : Set V)),
      (G.induce (↑U : Set V)).degree v ≤ d)
    (hcuts : ∀ U : Finset V,
      ∃ R : Finset (↑U : Set V),
        (d : ℝ) * (∑ v ∈ R, m v.1) ≤
          (b / 8) * ∑ v : (↑U : Set V), m v.1 ∧
        ∀ D : ((G.induce (↑U : Set V)).induce
            ((Finset.univ \ R : Finset (↑U : Set V)) : Set (↑U : Set V))).ConnectedComponent,
          (componentSet (G.induce (↑U : Set V)) (Finset.univ \ R) D).card ≤ K) :
    HereditarySmallCutAt G m b K := by
  intro U
  let GU := G.induce (↑U : Set V)
  let μ : (↑U : Set V) → ℝ := fun v => m v.1
  obtain ⟨R, hmass, hcomp⟩ := hcuts U
  refine ⟨edgeCutGraph GU R, ?_, ?_, ?_⟩
  · intro u v huv
    rw [edgeCutGraph_eq_deleteEdges] at huv
    exact (SimpleGraph.deleteEdges_adj.mp huv).1
  · exact (weighted_edgeCutGraph_cost GU μ (fun v => hm v.1) R d (hdeg U)).trans hmass
  · exact delete_incidentEdges_components_small GU R K hK hcomp

end ryo.Planar.TargetWeightedBandShift
end Unit347
section Unit348
-- ryo.TargetBandFull
namespace ryo.Planar.TargetBandRatio

theorem same_band_mass_ratio
    (a b s T : ℕ) (hb : 0 < b) (hT : 0 < T)
    (hband : (Nat.log2 a + s) / T = (Nat.log2 b + s) / T) :
    a ≤ b * 2 ^ T := by
  let q := (Nat.log2 a + s) / T
  have hdiva : Nat.log2 a + s = (Nat.log2 a + s) % T + T * q := by
    simpa [q, Nat.mul_comm] using (Nat.mod_add_div (Nat.log2 a + s) T).symm
  have hdivb : Nat.log2 b + s = (Nat.log2 b + s) % T + T * q := by
    simpa [q, hband, Nat.mul_comm] using (Nat.mod_add_div (Nat.log2 b + s) T).symm
  have hloga : Nat.log2 a < Nat.log2 b + T := by
    have hr1 := Nat.mod_lt (Nat.log2 a + s) hT
    have hr2 := Nat.mod_lt (Nat.log2 b + s) hT
    omega
  have hpow : a < 2 ^ (Nat.log2 b + T) := by
    apply Nat.lt_pow_of_log_lt Nat.one_lt_two
    simpa [Nat.log2_eq_log_two] using hloga
  have hbase : 2 ^ Nat.log2 b ≤ b := by
    simpa [Nat.log2_eq_log_two] using Nat.pow_log_le_self 2 (Nat.ne_of_gt hb)
  calc
    a ≤ 2 ^ (Nat.log2 b + T) := Nat.le_of_lt hpow
    _ = 2 ^ Nat.log2 b * 2 ^ T := pow_add 2 _ _
    _ ≤ b * 2 ^ T := Nat.mul_le_mul_right (2 ^ T) hbase

/-- Convert a uniform cardinal cut within one shifted logarithmic band into
an integer-mass cut without choosing an explicit power-of-two base. -/
theorem same_band_vertex_cut_mass_le
    {V : Type*} [DecidableEq V]
    (B R : Finset V) (m : V → ℕ) (s T i : ℕ) (eps : ℝ)
    (hB : B.Nonempty) (hT : 0 < T) (heps : 0 ≤ eps)
    (hpos : ∀ v ∈ B, 0 < m v)
    (hband : ∀ v ∈ B, (Nat.log2 (m v) + s) / T = i)
    (hR : R ⊆ B)
    (hcard : (R.card : ℝ) ≤ eps * B.card) :
    (∑ v ∈ R, (m v : ℝ)) ≤ eps * (2 ^ T : ℝ) * ∑ v ∈ B, (m v : ℝ) := by
  obtain ⟨v₀, hv₀, hmin⟩ := Finset.exists_min_image B m hB
  have hbase : (0 : ℝ) ≤ (m v₀ : ℝ) := by positivity
  have hratio : (0 : ℝ) ≤ (2 ^ T : ℝ) := by positivity
  have hmin' : ∀ v ∈ B, (m v₀ : ℝ) ≤ (m v : ℝ) := by
    intro v hv
    exact_mod_cast hmin v hv
  have hmax : ∀ v ∈ R, (m v : ℝ) ≤ (2 ^ T : ℝ) * (m v₀ : ℝ) := by
    intro v hv
    have hvB := hR hv
    have hband' : (Nat.log2 (m v) + s) / T =
        (Nat.log2 (m v₀) + s) / T := (hband v hvB).trans (hband v₀ hv₀).symm
    have hnat := same_band_mass_ratio (m v) (m v₀) s T (hpos v₀ hv₀) hT hband'
    exact_mod_cast (show m v ≤ 2 ^ T * m v₀ by simpa [Nat.mul_comm] using hnat)
  exact ryo.Planar.TargetWeightedBandShift.band_cut_cost_le B R
    (fun v => (m v : ℝ)) (fun v => (m v : ℝ))
    (m v₀ : ℝ) (2 ^ T : ℝ) eps hbase hratio heps hmin' hmax hcard

end ryo.Planar.TargetBandRatio

namespace ryo.Planar.TargetBandBudget

theorem exists_T_with_strip_budget
    (d q : ℕ) (b : ℝ) (hb : 0 < b) :
    ∃ T : ℕ, q < T ∧ (d : ℝ) * q / T ≤ b / 16 := by
  obtain ⟨T, hTreal⟩ := exists_nat_gt ((q : ℝ) +
    (16 * (d : ℝ) * q) / b + 1)
  have hT : q < T := by
    have hnonneg : (0 : ℝ) ≤ (16 * (d : ℝ) * q) / b := by positivity
    exact_mod_cast (show (q : ℝ) < T by linarith)
  have hTpos : (0 : ℝ) < T := by exact_mod_cast (Nat.zero_lt_of_lt hT)
  have hbound : (16 * (d : ℝ) * q) / b < T := by
    have hq : (0 : ℝ) ≤ q := by positivity
    linarith
  have hbound' : 16 * (d : ℝ) * q ≤ b * T := by
    have h := (div_lt_iff₀ hb).mp hbound
    nlinarith
  refine ⟨T, hT, ?_⟩
  apply (div_le_iff₀ hTpos).mpr
  nlinarith [hbound']

theorem exists_K_with_band_budget
    (C b : ℝ) (hC : 0 ≤ C) (hb : 0 < b) :
    ∃ K : ℕ, 0 < K ∧ C / Real.sqrt K ≤ b / 16 := by
  obtain ⟨N, hNreal⟩ := exists_nat_gt (16 * C / b + 1)
  have hN : 0 < N := by
    have hnonneg : (0 : ℝ) ≤ 16 * C / b := by positivity
    exact_mod_cast (show (0 : ℝ) < N by linarith)
  refine ⟨N ^ 2, pow_pos hN _, ?_⟩
  have hroot : Real.sqrt ((N ^ 2 : ℕ) : ℝ) = N := by
    rw [Nat.cast_pow, Real.sqrt_sq_eq_abs]
    exact abs_of_nonneg (by positivity)
  rw [hroot]
  have hbound : 16 * C ≤ b * N := by
    have hlt : 16 * C / b < N := by linarith
    have h := (div_lt_iff₀ hb).mp hlt
    nlinarith
  apply (div_le_iff₀ (by exact_mod_cast hN : (0 : ℝ) < N)).mpr
  nlinarith [hbound]

end ryo.Planar.TargetBandBudget

open scoped Classical BigOperators
namespace ryo.Planar.TargetBandFull
open ryo.Planar.TargetSeparatorRecursion
open ryo.Planar.TargetWeightedBandShift
open ryo.Planar.TargetBandMassUnion
open ryo.Planar.TargetBandResidual
open ryo.Planar.TargetBandRatio

theorem exists_weighted_vertex_cut_of_balanced_separators
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (m : V → ℕ)
    (d k T K : ℕ) (cSep b : ℝ)
    (hpos : ∀ v, 0 < m v)
    (hratio : ∀ u v, G.Adj u v →
      m u ≤ m v * 2 ^ k ∧ m v ≤ m u * 2 ^ k)
    (hcSep : 0 ≤ cSep) (hK : 0 < K) (hT : 2 * k + 1 < T)
    (hstripBudget : (d : ℝ) * ((2 * k + 1 : ℕ) : ℝ) / T ≤ b / 16)
    (hbandBudget : (d : ℝ) * (cSep * 6 / Real.sqrt K * (2 ^ T : ℝ)) ≤ b / 16)
    (hsep : ∀ A : Finset V,
      ∃ S : Finset V, S ⊆ A ∧
        (S.card : ℝ) ≤ cSep * Real.sqrt (A.card : ℝ) ∧
        ∀ B ∈ componentSets G (A \ S), 3 * B.card ≤ 2 * A.card) :
    ∃ R : Finset V,
      (d : ℝ) * (∑ v ∈ R, (m v : ℝ)) ≤
        (b / 8) * ∑ v : V, (m v : ℝ) ∧
      ∀ D : (G.induce ((Finset.univ \ R : Finset V) : Set V)).ConnectedComponent,
        (componentSet G (Finset.univ \ R) D).card ≤ K := by
  classical
  have hTpos : 0 < T := by omega
  let q : ℕ := 2 * k + 1
  let level : V → ℕ := fun v => Nat.log2 (m v) + k
  obtain ⟨s, hs⟩ := exists_shift_boundary_mass_le Finset.univ
    (fun v => (m v : ℝ)) level T q hTpos
    (fun v _ => by exact_mod_cast Nat.zero_le (m v))
  let R₀ : Finset V := Finset.univ.filter (fun v => (level v + s.val) % T < q)
  let good : Finset V := Finset.univ \ R₀
  let label : V → ℕ := fun v => (Nat.log2 (m v) + s.val) / T
  let B : ℕ → Finset V := fun i => good.filter (fun v => label v = i)
  let J : Finset ℕ := good.image label
  have hstrip : (∑ v ∈ R₀, (m v : ℝ)) ≤
      (q : ℝ) / T * ∑ v : V, (m v : ℝ) := by
    simpa [R₀, level] using hs
  have hpairB : (↑J : Set ℕ).PairwiseDisjoint B := by
    intro i hi j hj hij
    change Disjoint (B i) (B j)
    rw [Finset.disjoint_left]
    intro v hvi hvj
    have heqi := (Finset.mem_filter.mp hvi).2
    have heqj := (Finset.mem_filter.mp hvj).2
    exact hij (heqi.symm.trans heqj)
  have hcover : J.biUnion B = good := by
    ext v
    constructor
    · intro hv
      obtain ⟨i, hi, hvi⟩ := Finset.mem_biUnion.mp hv
      exact (Finset.mem_filter.mp hvi).1
    · intro hv
      exact Finset.mem_biUnion.mpr
        ⟨label v, Finset.mem_image.mpr ⟨v, hv, rfl⟩,
          Finset.mem_filter.mpr ⟨hv, rfl⟩⟩
  let eps : ℝ := cSep * 6 / Real.sqrt K
  have heps : 0 ≤ eps := by
    dsimp [eps]
    positivity
  let cutWitness : ∀ i : ℕ, ∃ R : Finset V, R ⊆ B i ∧
      (R.card : ℝ) ≤ eps * (B i).card ∧
      ∀ D : (G.induce (((B i) \ R : Finset V) : Set V)).ConnectedComponent,
        (componentSet G ((B i) \ R) D).card ≤ K := by
    intro i
    simpa [eps] using exists_hyperfinite_vertex_cut_with_constant
      G cSep hcSep K hK hsep (B i)
  let cut : ℕ → Finset V := fun i => Classical.choose (cutWitness i)
  have hcutsub (i : ℕ) : cut i ⊆ B i :=
    (Classical.choose_spec (cutWitness i)).1
  have hcutcard (i : ℕ) : (cut i).card ≤ eps * (B i).card :=
    (Classical.choose_spec (cutWitness i)).2.1
  have hcutsmall (i : ℕ) :
      ∀ D : (G.induce (((B i) \ cut i : Finset V) : Set V)).ConnectedComponent,
        (componentSet G ((B i) \ cut i) D).card ≤ K :=
    (Classical.choose_spec (cutWitness i)).2.2
  have hcutmass (i : ℕ) (hi : i ∈ J) :
      (∑ v ∈ cut i, (m v : ℝ)) ≤
        (eps * (2 ^ T : ℝ)) * ∑ v ∈ B i, (m v : ℝ) := by
    have hBi : (B i).Nonempty := by
      obtain ⟨v, hv, heq⟩ := Finset.mem_image.mp hi
      exact ⟨v, Finset.mem_filter.mpr ⟨hv, heq⟩⟩
    have hband : ∀ v ∈ B i, (Nat.log2 (m v) + s.val) / T = i := by
      intro v hv
      exact (Finset.mem_filter.mp hv).2
    exact same_band_vertex_cut_mass_le (B i) (cut i) m s.val T i eps
      hBi hTpos heps (fun v _ => hpos v) hband (hcutsub i) (hcutcard i)
  let R : Finset V := R₀ ∪ J.biUnion cut
  have hmass : (∑ v ∈ R, (m v : ℝ)) ≤
      (∑ v ∈ R₀, (m v : ℝ)) +
        (eps * (2 ^ T : ℝ)) * ∑ v ∈ good, (m v : ℝ) := by
    simpa [R, good] using mass_boundary_union_band_cuts
      Finset.univ R₀ J B cut (fun v => (m v : ℝ))
      (eps * (2 ^ T : ℝ)) hpairB hcover (fun i _ => hcutsub i) hcutmass
  have hgoodmass : (∑ v ∈ good, (m v : ℝ)) ≤ ∑ v : V, (m v : ℝ) := by
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · exact Finset.sdiff_subset
    · intro v _ _
      exact_mod_cast Nat.zero_le (m v)
  have htotalmass : (0 : ℝ) ≤ ∑ v : V, (m v : ℝ) := by positivity
  have hbudget : (d : ℝ) * (∑ v ∈ R, (m v : ℝ)) ≤
      (b / 8) * ∑ v : V, (m v : ℝ) := by
    have hcoeff : (d : ℝ) * ((q : ℝ) / T + eps * (2 ^ T : ℝ)) ≤ b / 8 := by
      have h1 : (d : ℝ) * ((q : ℝ) / T) ≤ b / 16 := by
        simpa [q, mul_div_assoc] using hstripBudget
      have h2 : (d : ℝ) * (eps * (2 ^ T : ℝ)) ≤ b / 16 := by
        simpa [eps] using hbandBudget
      calc
        (d : ℝ) * ((q : ℝ) / T + eps * (2 ^ T : ℝ)) =
            (d : ℝ) * ((q : ℝ) / T) + (d : ℝ) * (eps * (2 ^ T : ℝ)) := by ring
        _ ≤ b / 16 + b / 16 := add_le_add h1 h2
        _ = b / 8 := by ring
    have hmass2 : (∑ v ∈ R, (m v : ℝ)) ≤
        ((q : ℝ) / T + eps * (2 ^ T : ℝ)) * ∑ v : V, (m v : ℝ) := by
      have hnonneg : 0 ≤ eps * (2 ^ T : ℝ) := by positivity
      nlinarith [mul_le_mul_of_nonneg_left hgoodmass hnonneg, hstrip]
    calc
      (d : ℝ) * (∑ v ∈ R, (m v : ℝ)) ≤
          (d : ℝ) * (((q : ℝ) / T + eps * (2 ^ T : ℝ)) * ∑ v : V, (m v : ℝ)) :=
        mul_le_mul_of_nonneg_left hmass2 (by positivity)
      _ = ((d : ℝ) * ((q : ℝ) / T + eps * (2 ^ T : ℝ))) *
          ∑ v : V, (m v : ℝ) := by ring
      _ ≤ (b / 8) * ∑ v : V, (m v : ℝ) :=
        mul_le_mul_of_nonneg_right hcoeff htotalmass
  have hedge : ∀ u ∈ (Finset.univ \ R : Finset V),
      ∀ v ∈ (Finset.univ \ R : Finset V), G.Adj u v → label u = label v := by
    intro u hu v hv huv
    have hu0 : u ∉ R₀ := by
      intro h
      exact (Finset.mem_sdiff.mp hu).2 (Finset.mem_union.mpr (Or.inl h))
    have hv0 : v ∉ R₀ := by
      intro h
      exact (Finset.mem_sdiff.mp hv).2 (Finset.mem_union.mpr (Or.inl h))
    have hgoodu : ¬((Nat.log2 (m u) + s.val + k) % T < 2 * k + 1) := by
      simpa [R₀, level, q, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hu0
    have hgoodv : ¬((Nat.log2 (m v) + s.val + k) % T < 2 * k + 1) := by
      simpa [R₀, level, q, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hv0
    exact same_band_of_comparable_masses (m u) (m v) s.val T k
      hTpos (by omega) (hpos u) (hpos v) (hratio u v huv).1
      (hratio u v huv).2 hgoodu hgoodv
  have hband : ∀ v ∈ (Finset.univ \ R : Finset V),
      v ∈ B (label v) := by
    intro v hv
    have hv0 : v ∉ R₀ := by
      intro h
      exact (Finset.mem_sdiff.mp hv).2 (Finset.mem_union.mpr (Or.inl h))
    exact Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hv0⟩, rfl⟩
  have hcut : ∀ v ∈ (Finset.univ \ R : Finset V),
      v ∉ cut (label v) := by
    intro v hv hc
    have hi : label v ∈ J := Finset.mem_image.mpr
      ⟨v, (Finset.mem_filter.mp (hband v hv)).1, rfl⟩
    have hvR : v ∈ J.biUnion cut := Finset.mem_biUnion.mpr ⟨label v, hi, hc⟩
    exact (Finset.mem_sdiff.mp hv).2 (Finset.mem_union.mpr (Or.inr hvR))
  refine ⟨R, hbudget, ?_⟩
  exact residual_components_small_of_fiber_cuts G (Finset.univ \ R)
    label B cut K hedge hband hcut hcutsmall

theorem degree_induce_le
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (U : Finset V) (v : (↑U : Set V)) :
    (G.induce (↑U : Set V)).degree v ≤ G.degree v.1 := by
  classical
  let f : (↑U : Set V) ↪ V := Function.Embedding.subtype _
  have hsub : ((G.induce (↑U : Set V)).neighborFinset v).map f ⊆
      G.neighborFinset v.1 := by
    intro w hw
    obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp hw
    have hadj : (G.induce (↑U : Set V)).Adj v x := by
      simpa using hx
    exact (G.mem_neighborFinset v.1 x.1).mpr hadj
  have hc := Finset.card_le_card hsub
  simp only [Finset.card_map, G.card_neighborFinset_eq_degree,
    (G.induce (↑U : Set V)).card_neighborFinset_eq_degree] at hc
  exact hc

theorem hereditarySmallCutAt_of_balanced_separators
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (m : V → ℕ)
    (d k T K : ℕ) (cSep b : ℝ)
    (hpos : ∀ v, 0 < m v)
    (hdeg : ∀ v, G.degree v ≤ d)
    (hratio : ∀ u v, G.Adj u v →
      m u ≤ m v * 2 ^ k ∧ m v ≤ m u * 2 ^ k)
    (hcSep : 0 ≤ cSep) (hK : 0 < K) (hT : 2 * k + 1 < T)
    (hstripBudget : (d : ℝ) * ((2 * k + 1 : ℕ) : ℝ) / T ≤ b / 16)
    (hbandBudget : (d : ℝ) * (cSep * 6 / Real.sqrt K * (2 ^ T : ℝ)) ≤ b / 16)
    (hsep : ∀ (U : Finset V) (A : Finset (↑U : Set V)),
      ∃ S : Finset (↑U : Set V), S ⊆ A ∧
        (S.card : ℝ) ≤ cSep * Real.sqrt (A.card : ℝ) ∧
        ∀ B ∈ componentSets (G.induce (↑U : Set V)) (A \ S),
          3 * B.card ≤ 2 * A.card) :
    ryo.Planar.TargetIntrinsicCutComponents.HereditarySmallCutAt
      G (fun v => (m v : ℝ)) b K := by
  classical
  have hdegLocal : ∀ (U : Finset V) (v : (↑U : Set V)),
      (G.induce (↑U : Set V)).degree v ≤ d := by
    intro U v
    exact (degree_induce_le G U v).trans (hdeg v.1)
  have hcuts : ∀ U : Finset V,
      ∃ R : Finset (↑U : Set V),
        (d : ℝ) * (∑ v ∈ R, (m v.1 : ℝ)) ≤
          (b / 8) * ∑ v : (↑U : Set V), (m v.1 : ℝ) ∧
        ∀ D : ((G.induce (↑U : Set V)).induce
            ((Finset.univ \ R : Finset (↑U : Set V)) : Set (↑U : Set V))).ConnectedComponent,
          (componentSet (G.induce (↑U : Set V)) (Finset.univ \ R) D).card ≤ K := by
    intro U
    exact exists_weighted_vertex_cut_of_balanced_separators
      (G.induce (↑U : Set V)) (fun v => m v.1) d k T K cSep b
      (fun v => hpos v.1) (fun u v huv => hratio u.1 v.1 huv)
      hcSep hK hT hstripBudget hbandBudget (hsep U)
  exact ryo.Planar.TargetWeightedBandShift.hereditarySmallCutAt_of_weighted_vertex_cuts
    G (fun v => (m v : ℝ)) (fun v => by exact_mod_cast Nat.zero_le (m v))
    b K d hK hdegLocal hcuts

end ryo.Planar.TargetBandFull
end Unit348
section Unit349
-- ryo.TargetHereditary433
namespace ryo.Planar.TargetHereditary433
open scoped Classical
open SimpleGraph TargetSeparatorRecursion TargetFinalSelectedPieces TargetChoice
open TargetFinalMarkedCut ryo.QuotientTransfer

theorem nested_balance {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (c : ℝ)
    (h : ∀ A : Finset V, ∃ S : Finset V,
      (S.card : ℝ) ≤ c * Real.sqrt A.card ∧
      ∀ D : (G.induce (↑(A \ S) : Set V)).ConnectedComponent,
        3 * D.supp.ncard ≤ 2 * A.card)
    (U : Finset V) (A : Finset (↑U : Set V)) :
    ∃ S : Finset (↑U : Set V), S ⊆ A ∧
      (S.card : ℝ) ≤ c * Real.sqrt A.card ∧
      ∀ B ∈ componentSets (G.induce (↑U : Set V)) (A \ S),
        3 * B.card ≤ 2 * A.card := by
  let W := A.image Subtype.val
  have hw : W.card = A.card := Finset.card_image_of_injective _ Subtype.val_injective
  obtain ⟨T, ht, hb⟩ := h W
  let S := A.filter fun x => x.val ∈ T
  have hs : S.image Subtype.val ⊆ T := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
    exact (Finset.mem_filter.mp hy).2
  have hc := Finset.card_le_card hs
  rw [Finset.card_image_of_injective _ Subtype.val_injective] at hc
  rw [hw] at ht hb
  refine ⟨S, Finset.filter_subset _ _, le_trans (by exact_mod_cast hc) ht, ?_⟩
  intro B hB
  obtain ⟨D, _, rfl⟩ := Finset.mem_image.mp hB
  let f : ((G.induce (↑U : Set V)).induce (↑(A \ S) : Set (↑U : Set V))) →g
      G.induce (↑(W \ T) : Set V) :=
    { toFun := fun x => ⟨x.val.val, by
        obtain ⟨ha, hn⟩ := Finset.mem_sdiff.mp x.property
        exact Finset.mem_sdiff.mpr ⟨Finset.mem_image_of_mem _ ha,
          fun hx => hn (Finset.mem_filter.mpr ⟨ha, hx⟩)⟩⟩
      map_rel' := fun {_ _} he => he }
  have hf : Function.Injective f := by
    intro x y e
    have he := congrArg Subtype.val e
    exact Subtype.ext (Subtype.ext he)
  have hi : f '' D.supp ⊆ (D.map f).supp := by
    rintro _ ⟨x, hx, rfl⟩
    rw [ConnectedComponent.mem_supp_iff] at hx ⊢
    rw [← hx, ConnectedComponent.map_mk]
  have hn := Set.ncard_le_ncard hi
  rw [Set.ncard_image_of_injective _ hf] at hn
  unfold componentSet
  rw [← Set.ncard_coe_finset, Set.coe_toFinset, Set.ncard_image_of_injective _ Subtype.val_injective]
  exact (Nat.mul_le_mul_left 3 hn).trans (hb _)

open BagState

theorem public_uniform_cut (b : PublicBounds) (τ ε : ℝ) (hτ : 0 < τ) (he : 0 < ε) :
    ∃ K : ℕ, 0 < K ∧ ∀ {n : ℕ} {g : AtlasA.Graph n}, AtlasA.simple g → AtlasA.plane g →
      ∀ P : PublicPhysicalData g b,
      let X := finalHeavyCut P.round.state τ
      TargetIntrinsicCutComponents.HereditarySmallCutAt
        (activeQuotient X) (fun x => (X.mass x.val : ℝ)) ε K := by
  let d := ⌈((2 ^ b.exponent : ℕ) : ℝ) / τ⌉₊
  let L := 1 + d * (b.diameter + 1)
  let c : ℝ := ((b.degree + 1 : ℕ) : ℝ) * (231 / 2 * 5) * Real.sqrt L
  have hc : 0 ≤ c := by unfold c; positivity
  obtain ⟨T, ht, hs⟩ := TargetBandBudget.exists_T_with_strip_budget d (2 * b.exponent + 1) ε he
  obtain ⟨K, hk, hb⟩ := TargetBandBudget.exists_K_with_band_budget
    ((d : ℝ) * (c * 6 * (2 ^ T : ℝ))) ε (by positivity) he
  refine ⟨K, hk, ?_⟩
  intro n g hg hp P
  let X := finalHeavyCut P.round.state τ
  have ratio (x y : Active X) (h : (activeQuotient X).Adj x y) :
      X.mass x.val ≤ X.mass y.val * 2 ^ b.exponent := by
    have hm : (quotient X.H X.active X.bag).Adj x.val y.val := h
    unfold X at hm ⊢
    rw [finalHeavyCut_quotient] at hm
    have hm' : (finalMarkedCut P.round.state).marked.Adj x.val y.val :=
      (SimpleGraph.deleteEdges_adj.mp hm).1
    rw [finalMarkedCut_marked] at hm'
    simp only [finalHeavyCut, State.cutLinks_mass, finalMarkedCut_mass]
    simpa only [P.exponent_eq] using P.round.mark_mass_le x.val y.val hm'
  refine TargetBandFull.hereditarySmallCutAt_of_balanced_separators
    (activeQuotient X) (fun x => X.mass x.val) d b.exponent T K c ε
    (fun x => ExceptionalActualCenters.active_mass_pos X x.property)
    (fun x => ?_) (fun x y h => ⟨ratio x y h, ratio y x h.symm⟩)
    hc hk ht hs ?_ (nested_balance _ _ ?_)
  · simpa only [d, P.exponent_eq] using final_active_degree_uniform P.round τ hτ x
  · convert hb using 1
    ring
  intro W
  obtain ⟨Q, A, Y, _, ha, _, hy, hbad, hbal⟩ :=
    TargetJointSeparatorTransfer433.public_final_separator_of_plane hg hp b P τ hτ W
  refine ⟨badBags W Y Q, ?_, hbal⟩
  have ha' : (A.card : ℝ) ≤ (L : ℝ) * W.card := by exact_mod_cast ha
  have hr := Real.sqrt_le_sqrt ha'
  rw [Real.sqrt_mul (by positivity)] at hr
  calc
    _ ≤ ((b.degree + 1 : ℕ) : ℝ) * Y.card := by exact_mod_cast hbad
    _ ≤ ((b.degree + 1 : ℕ) : ℝ) * (231 / 2 * 5 * (Real.sqrt L * Real.sqrt W.card)) :=
      mul_le_mul_of_nonneg_left (hy.trans (mul_le_mul_of_nonneg_left hr (by positivity))) (by positivity)
    _ = _ := by unfold c; ring

end ryo.Planar.TargetHereditary433
end Unit349
section Unit350
-- ryo.TargetPrivateCutCharge
/-! Deterministic cost of cutting around disjoint selected parts. -/
namespace ryo.Planar.TargetPrivateCutCharge

open scoped Classical BigOperators
open ryo.Planar.BoundedPartition
open ryo.Planar.TargetPrivateCandidateSlots

theorem selected_boundary_union_le
    {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E]
    (src dst : E → V) (w : E → ℝ) (hw : ∀ e, 0 ≤ w e)
    (S : Finset (Finset V)) :
    (∑ e : E, if ∃ P ∈ S, (src e ∈ P) ≠ (dst e ∈ P) then w e else 0) ≤
      ∑ P ∈ S, ∑ e : E,
        if (src e ∈ P) ≠ (dst e ∈ P) then w e else 0 := by
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro e _
  by_cases he : ∃ P ∈ S, (src e ∈ P) ≠ (dst e ∈ P)
  · obtain ⟨P, hP, hcross⟩ := he
    simp only [if_pos (show ∃ P ∈ S,
      (src e ∈ P) ≠ (dst e ∈ P) from ⟨P, hP, hcross⟩)]
    calc
      w e = (if (src e ∈ P) ≠ (dst e ∈ P) then w e else 0) := by simp [hcross]
      _ ≤ ∑ Q ∈ S,
          if (src e ∈ Q) ≠ (dst e ∈ Q) then w e else 0 := by
        exact Finset.single_le_sum (s := S)
          (f := fun Q : Finset V =>
            if (src e ∈ Q) ≠ (dst e ∈ Q) then w e else 0)
          (by intro Q hQ; split_ifs <;> simp [hw e]) hP
  · simp only [if_neg he]
    apply Finset.sum_nonneg
    intro P _
    split_ifs <;> simp [hw e]

/-- Selected eligible parts pay for all newly exposed boundary links at
most `b/2` of their own removed vertex mass. Double-counting an edge between two
selected parts only strengthens the bound. -/
theorem selected_eligible_cut_le
    {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E]
    (src dst : E → V) (w : E → ℝ) (hw : ∀ e, 0 ≤ w e)
    (μ : V → ℝ)
    (S : Finset (Finset V))
    (hdis : Set.PairwiseDisjoint (S : Set (Finset V)) id)
    (b : ℝ)
    (helig : ∀ P ∈ S,
      (∑ e : E, if (src e ∈ P) ≠ (dst e ∈ P) then w e else 0) ≤
        (b / 2) * ∑ v ∈ P, μ v) :
    (∑ e : E, if ∃ P ∈ S, (src e ∈ P) ≠ (dst e ∈ P) then w e else 0) ≤
      (b / 2) * ∑ v ∈ S.biUnion id, μ v := by
  calc
    _ ≤ ∑ P ∈ S, ∑ e : E,
        if (src e ∈ P) ≠ (dst e ∈ P) then w e else 0 :=
          selected_boundary_union_le src dst w hw S
    _ ≤ ∑ P ∈ S, (b / 2) * ∑ v ∈ P, μ v := by
      apply Finset.sum_le_sum
      intro P hP
      exact helig P hP
    _ = (b / 2) * ∑ P ∈ S, ∑ v ∈ P, μ v := by rw [Finset.mul_sum]
    _ = (b / 2) * ∑ v ∈ S.biUnion id, μ v := by
      rw [Finset.sum_biUnion (s := S) (t := id) (f := μ) hdis]
      simp only [id_eq]

/-- The concrete strict-priority selected family pays at most `b/2` of
the mass actually removed in boundary links. This holds for every label outcome,
including outcomes with colliding base marks. -/
theorem actual_strict_selected_cut_le
    {V : Type*} [Fintype V] [DecidableEq V]
    {q p : ℕ} (G : SimpleGraph V)
    (μ : V → ℝ)
    (w : G.edgeFinset → ℝ) (hw : ∀ e, 0 ≤ w e)
    (b : ℝ) (k : ℕ)
    (label : V → Fin q × (Finset (Fin q) → Fin p)) :
    let massSet : Finset V → ℝ := fun P => ∑ v ∈ P, μ v
    let boundarySet : Finset V → ℝ := fun P =>
      ∑ e : G.edgeFinset,
        if (e.1.out.1 ∈ P) ≠ (e.1.out.2 ∈ P) then w e else 0
    let cand := eligibleSets G boundarySet massSet b k
    let S := cand.filter fun P =>
      ∃ hP : P.Nonempty, strictSelected label cand P hP
    (∑ e : G.edgeFinset,
      if ∃ P ∈ S, (e.1.out.1 ∈ P) ≠ (e.1.out.2 ∈ P)
        then w e else 0) ≤ (b / 2) * ∑ v ∈ S.biUnion id, μ v := by
  classical
  dsimp only
  let massSet : Finset V → ℝ := fun P => ∑ v ∈ P, μ v
  let boundarySet : Finset V → ℝ := fun P =>
    ∑ e : G.edgeFinset,
      if (e.1.out.1 ∈ P) ≠ (e.1.out.2 ∈ P) then w e else 0
  let cand := eligibleSets G boundarySet massSet b k
  let S := cand.filter fun P =>
    ∃ hP : P.Nonempty, strictSelected label cand P hP
  have hdis : Set.PairwiseDisjoint (S : Set (Finset V)) id := by
    intro P hP Q hQ hneq
    obtain ⟨_, hPne, hselP⟩ := Finset.mem_filter.mp hP
    obtain ⟨_, hQne, hselQ⟩ := Finset.mem_filter.mp hQ
    exact strictSelected_pairwise_disjoint label cand hPne hQne
      hselP hselQ hneq
  have helig (P : Finset V) (hP : P ∈ S) :
      boundarySet P ≤ (b / 2) * massSet P := by
    have hPcand := (Finset.mem_filter.mp hP).1
    exact (Finset.mem_filter.mp hPcand).2.2.2.2
  exact selected_eligible_cut_le
    (fun e : G.edgeFinset => e.1.out.1)
    (fun e : G.edgeFinset => e.1.out.2)
    w hw μ S hdis b helig

end ryo.Planar.TargetPrivateCutCharge
end Unit350
section Unit351
-- ryo.TargetPrivateRemovedCharge
/-! Disjointness of vertices removed by the concrete residual process. -/
namespace ryo.Planar.TargetPrivateRemovedCharge

open scoped Classical BigOperators
open ryo.Planar.TargetPrivateIteration
open ryo.Planar.TargetPrivateResidualStep
open ryo.Planar.TargetPrivateRoundCompose
open ryo.Planar.TargetPrivateLabelEquiv
open ryo.Planar.BoundedPartition
open ryo.Planar.TargetPrivateCutCharge

theorem selectedFamily_union_iff
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (m : V → ℝ)
    (b : ℝ) (d k : ℕ) (U : Finset V)
    (label : V → VertexLabel d k) (v : (↑U : Set V)) :
    v ∈ (selectedFamily G m b d k U label).biUnion id ↔
      let GU := G.induce (↑U : Set V)
      let μ : (↑U : Set V) → ℝ := fun v => m v.1
      let w : GU.edgeFinset → ℝ := fun e =>
        min (μ e.1.out.1) (μ e.1.out.2)
      let massSet : Finset (↑U : Set V) → ℝ := fun P => ∑ u ∈ P, μ u
      let boundarySet : Finset (↑U : Set V) → ℝ := fun P =>
        ∑ e : GU.edgeFinset,
          if (e.1.out.1 ∈ P) ≠ (e.1.out.2 ∈ P) then w e else 0
      ∃ P ∈ eligibleSets GU boundarySet massSet b k,
        selected GU boundarySet massSet b d k
          (sampleEquiv.symm (fun u => label u.1)) P ∧ v ∈ P := by
  classical
  unfold selectedFamily
  simp only [Finset.mem_biUnion, id_eq, Finset.mem_filter]
  constructor
  · rintro ⟨P, ⟨hP, hsel⟩, hv⟩
    exact ⟨P, hP, hsel, hv⟩
  · rintro ⟨P, hP, hsel, hv⟩
    exact ⟨P, ⟨hP, hsel⟩, hv⟩

theorem subtype_image_complement
    {V : Type*} [DecidableEq V]
    (U : Finset V) (S : Finset (↑U : Set V)) :
    S.image Subtype.val = U \ (Finset.univ \ S).image Subtype.val := by
  classical
  ext v
  constructor
  · intro hv
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hv
    apply Finset.mem_sdiff.mpr
    refine ⟨u.2, ?_⟩
    intro hnot
    obtain ⟨u', hu', heq⟩ := Finset.mem_image.mp hnot
    have hsame : u' = u := Subtype.ext heq
    subst u'
    exact (Finset.mem_sdiff.mp hu').2 hu
  · intro hv
    obtain ⟨hvU, hnot⟩ := Finset.mem_sdiff.mp hv
    let u : (↑U : Set V) := ⟨v, hvU⟩
    apply Finset.mem_image.mpr
    refine ⟨u, ?_, rfl⟩
    by_contra hu
    apply hnot
    exact Finset.mem_image.mpr
      ⟨u, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hu⟩, rfl⟩

theorem nextResidual_eq_complement_selected
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (m : V → ℝ)
    (b : ℝ) (d k : ℕ) (U : Finset V)
    (label : V → VertexLabel d k) :
    nextResidual G m b d k U label =
      (Finset.univ \ (selectedFamily G m b d k U label).biUnion id).image
        Subtype.val := by
  classical
  unfold nextResidual
  apply congrArg (fun S : Finset (↑U : Set V) => S.image Subtype.val)
  ext v
  simp only [Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_sdiff]
  exact not_congr (selectedFamily_union_iff G m b d k U label v).symm

theorem selected_removed_eq
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (m : V → ℝ)
    (b : ℝ) (d k : ℕ) (U : Finset V)
    (label : V → VertexLabel d k) :
    ((selectedFamily G m b d k U label).biUnion id).image
        Subtype.val = U \ nextResidual G m b d k U label := by
  rw [nextResidual_eq_complement_selected]
  exact subtype_image_complement U _

noncomputable def roundCutCost
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (m : V → ℝ)
    (b : ℝ) (d k : ℕ) (U : Finset V)
    (label : V → VertexLabel d k) : ℝ :=
  let GU := G.induce (↑U : Set V)
  let μ : (↑U : Set V) → ℝ := fun v => m v.1
  let w : GU.edgeFinset → ℝ := fun e =>
    min (μ e.1.out.1) (μ e.1.out.2)
  let S := selectedFamily G m b d k U label
  ∑ e : GU.edgeFinset,
    if ∃ P ∈ S, (e.1.out.1 ∈ P) ≠ (e.1.out.2 ∈ P)
    then w e else 0

set_option maxHeartbeats 400000 in
theorem roundCutCost_le_removed_mass
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (m : V → ℝ)
    (b : ℝ) (d k : ℕ) (U : Finset V)
    (label : V → VertexLabel d k)
    (hm : ∀ v, 0 ≤ m v) :
    roundCutCost G m b d k U label ≤
      (b / 2) * ∑ v ∈ U \ nextResidual G m b d k U label, m v := by
  classical
  let GU := G.induce (↑U : Set V)
  let μ : (↑U : Set V) → ℝ := fun v => m v.1
  let w : GU.edgeFinset → ℝ := fun e =>
    min (μ e.1.out.1) (μ e.1.out.2)
  let S := selectedFamily G m b d k U label
  have hw : ∀ e : GU.edgeFinset, 0 ≤ w e := by
    intro e
    exact le_min (hm e.1.out.1.1) (hm e.1.out.2.1)
  have hS : S =
      (eligibleSets GU
        (fun P : Finset (↑U : Set V) =>
          ∑ e : GU.edgeFinset,
            if (e.1.out.1 ∈ P) ≠ (e.1.out.2 ∈ P) then w e else 0)
        (fun P : Finset (↑U : Set V) => ∑ v ∈ P, μ v) b k).filter
        (fun P => ∃ hP : P.Nonempty,
          TargetPrivateCandidateSlots.strictSelected
            (fun v => label v.1)
            (eligibleSets GU
              (fun P : Finset (↑U : Set V) =>
                ∑ e : GU.edgeFinset,
                  if (e.1.out.1 ∈ P) ≠ (e.1.out.2 ∈ P) then w e else 0)
              (fun P : Finset (↑U : Set V) => ∑ v ∈ P, μ v) b k)
            P hP) := by
    simp only [S, selectedFamily, selected]
    congr 1
  have hcost : roundCutCost G m b d k U label ≤
      (b / 2) * ∑ v ∈ S.biUnion id, μ v := by
    have h := actual_strict_selected_cut_le GU μ w hw b k
      (fun v => label v.1)
    change (∑ e : GU.edgeFinset,
      if ∃ P ∈ S, (e.1.out.1 ∈ P) ≠ (e.1.out.2 ∈ P)
      then w e else 0) ≤ (b / 2) * ∑ v ∈ S.biUnion id, μ v
    rw [hS]
    exact h
  have hmass : (∑ v ∈ S.biUnion id, μ v) =
      ∑ v ∈ U \ nextResidual G m b d k U label, m v := by
    rw [← Finset.sum_image (fun u _ v _ h => Subtype.ext h)]
    exact congrArg (fun T : Finset V => ∑ v ∈ T, m v)
      (selected_removed_eq G m b d k U label)
  rw [hmass] at hcost
  exact hcost

end ryo.Planar.TargetPrivateRemovedCharge
end Unit351
section Unit352
-- ryo.TargetPrivateResidualEdgeCost
/-! Edges left inside the final residual set are charged by its vertex mass. -/
namespace ryo.Planar.TargetPrivateResidualEdgeCost

open scoped Classical BigOperators

theorem ordered_residual_edge_cost_le
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (m : V → ℝ) (R : Finset V) (d : ℕ)
    (hm : ∀ v, 0 ≤ m v) (hdeg : ∀ v, G.degree v ≤ d) :
    (∑ uv : V × V,
      if uv.1 ∈ R ∧ uv.2 ∈ R ∧ G.Adj uv.1 uv.2 then
        min (m uv.1) (m uv.2) else 0) ≤
      (d : ℝ) * ∑ v ∈ R, m v := by
  classical
  have hinner (u : V) :
      (∑ v : V,
        if u ∈ R ∧ v ∈ R ∧ G.Adj u v then min (m u) (m v) else 0) ≤
      if u ∈ R then (d : ℝ) * m u else 0 := by
    by_cases hu : u ∈ R
    · have hpoint (v : V) :
          (if u ∈ R ∧ v ∈ R ∧ G.Adj u v then
            min (m u) (m v) else 0) ≤
          if G.Adj u v then m u else 0 := by
        by_cases hadj : G.Adj u v
        · by_cases hv : v ∈ R
          · simp [hu, hv, hadj, min_le_left]
          · simp [hu, hv, hadj, hm u]
        · simp [hadj]
      have hsum : (∑ v : V, if G.Adj u v then m u else 0) =
          (G.degree u : ℝ) * m u := by
        rw [← Finset.sum_filter]
        rw [← SimpleGraph.neighborFinset_eq_filter]
        simp [SimpleGraph.card_neighborFinset_eq_degree]
      calc
        _ ≤ ∑ v : V, if G.Adj u v then m u else 0 :=
          Finset.sum_le_sum (by intro v _; exact hpoint v)
        _ = (G.degree u : ℝ) * m u := hsum
        _ ≤ (d : ℝ) * m u := by
          apply mul_le_mul_of_nonneg_right _ (hm u)
          exact_mod_cast hdeg u
        _ = _ := by simp [hu]
    · simp [hu]
  rw [Fintype.sum_prod_type]
  calc
    (∑ u : V, ∑ v : V,
      if u ∈ R ∧ v ∈ R ∧ G.Adj u v then
        min (m u) (m v) else 0) ≤
        ∑ u : V, if u ∈ R then (d : ℝ) * m u else 0 :=
          Finset.sum_le_sum (by intro u _; exact hinner u)
    _ = (d : ℝ) * ∑ v ∈ R, m v := by
      simp only [Finset.mul_sum, ← Finset.sum_filter]
      simp

end ryo.Planar.TargetPrivateResidualEdgeCost
end Unit352
section Unit353
-- ryo.TargetPrivatePartitionCost
/-! The actual round costs telescope against the mass of the residual set. -/
namespace ryo.Planar.TargetPrivatePartitionCost

open scoped Classical BigOperators
open ryo.Planar.TargetPrivateIteration
open ryo.Planar.TargetPrivateResidualStep
open ryo.Planar.TargetPrivateRemovedCharge
open ryo.Planar.TargetPrivateResidualEdgeCost
open ryo.Planar.TargetPrivateLabelEquiv
open ryo.Planar.TargetPrivateRoundCompose
open ryo.Planar.TargetIntrinsicCutComponents

noncomputable def historyRoundCost
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (m : V → ℝ) (b : ℝ) (d k : ℕ) :
    (n : ℕ) → History (V → VertexLabel d k) n → ℝ
  | 0, _ => 0
  | n + 1, h =>
      historyRoundCost G m b d k n h.1 +
        roundCutCost G m b d k (residual G m b d k n h.1) h.2

private theorem mass_sdiff_add
    {V : Type*} [Fintype V] [DecidableEq V]
    (m : V → ℝ) (U R : Finset V) (hR : R ⊆ U) :
    (∑ v ∈ U \ R, m v) + (∑ v ∈ R, m v) =
      ∑ v ∈ U, m v := by
  classical
  rw [← Finset.sum_union (Finset.disjoint_sdiff.symm)]
  congr 1
  simpa [Finset.sdiff_union_self_eq_union, hR]

theorem history_round_cost_telescope
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (m : V → ℝ)
    (b : ℝ) (hb : 0 ≤ b) (d k : ℕ)
    (hm : ∀ v, 0 ≤ m v) (n : ℕ)
    (h : History (V → VertexLabel d k) n) :
    historyRoundCost G m b d k n h +
        (b / 2) * (∑ v ∈ residual G m b d k n h, m v) ≤
      (b / 2) * ∑ v : V, m v := by
  induction n with
  | zero =>
      change 0 + (b / 2) * (∑ v ∈ (Finset.univ : Finset V), m v) ≤ _
      simp
  | succ n ih =>
      obtain ⟨hprev, label⟩ := h
      let U := residual G m b d k n hprev
      let R := nextResidual G m b d k U label
      have hsub : R ⊆ U := nextResidual_subset G m b d k U label
      have hcost := roundCutCost_le_removed_mass G m b d k U label hm
      have hmass := mass_sdiff_add m U R hsub
      have hIH := ih hprev
      change historyRoundCost G m b d k n hprev +
          roundCutCost G m b d k U label +
          (b / 2) * (∑ v ∈ R, m v) ≤ _
      calc
        _ ≤ historyRoundCost G m b d k n hprev +
            (b / 2) * (∑ v ∈ U \ R, m v) +
            (b / 2) * (∑ v ∈ R, m v) := by linarith
        _ = historyRoundCost G m b d k n hprev +
            (b / 2) * ((∑ v ∈ U \ R, m v) + (∑ v ∈ R, m v)) := by ring
        _ = historyRoundCost G m b d k n hprev +
            (b / 2) * (∑ v ∈ U, m v) := by rw [hmass]
        _ ≤ _ := hIH

theorem actual_cost_le_boundary_plus_residual
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (m : V → ℝ)
    (b : ℝ) (hb : 0 ≤ b) (d k : ℕ)
    (hm : ∀ v, 0 ≤ m v)
    (hdeg : ∀ v, G.degree v ≤ d)
    (n : ℕ) (h : History (V → VertexLabel d k) n) :
    historyRoundCost G m b d k n h +
        (∑ uv : V × V,
          if uv.1 ∈ residual G m b d k n h ∧
              uv.2 ∈ residual G m b d k n h ∧
              G.Adj uv.1 uv.2 then
            min (m uv.1) (m uv.2) else 0) ≤
      (b / 2) * (∑ v : V, m v) +
        (d : ℝ) * (∑ v ∈ residual G m b d k n h, m v) := by
  have hround := history_round_cost_telescope G m b hb d k hm n h
  have hedge := ordered_residual_edge_cost_le G m
    (residual G m b d k n h) d hm hdeg
  have hmassNonneg : 0 ≤ ∑ v ∈ residual G m b d k n h, m v := by
    exact Finset.sum_nonneg (fun v _ => hm v)
  have htermNonneg : 0 ≤ (b / 2) *
      (∑ v ∈ residual G m b d k n h, m v) :=
    mul_nonneg (div_nonneg hb (by norm_num)) hmassNonneg
  linarith

noncomputable def historyCost
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (m : V → ℝ) (b : ℝ) (d k : ℕ)
    (n : ℕ) (h : History (V → VertexLabel d k) n) : ℝ :=
  historyRoundCost G m b d k n h +
    (∑ uv : V × V,
      if uv.1 ∈ residual G m b d k n h ∧
          uv.2 ∈ residual G m b d k n h ∧ G.Adj uv.1 uv.2 then
        min (m uv.1) (m uv.2) else 0)

/-- Expected concrete selected-boundary plus final-residual edge cost,
cross-multiplied to avoid division by the size of the sample space. -/
theorem history_expected_cost
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (m : V → ℝ)
    (b : ℝ) (hb : 0 < b) (d k : ℕ)
    (hm : ∀ v, 0 ≤ m v)
    (hdeg : ∀ v, G.degree v ≤ d)
    (hhered : HereditarySmallCutAt G m b k)
    (n : ℕ) :
    let Γ := V → VertexLabel d k
    let C : ℝ := 2 * ((8 * conflictCap d k : ℕ) : ℝ)
    C ^ n * (∑ h : History Γ n, historyCost G m b d k n h) ≤
      ((b / 2) * C ^ n + (d : ℝ) * (C - 1) ^ n) *
        (Fintype.card Γ : ℝ) ^ n * (∑ v : V, m v) := by
  classical
  let Γ := V → VertexLabel d k
  let C : ℝ := 2 * ((8 * conflictCap d k : ℕ) : ℝ)
  let A : ℝ := Fintype.card Γ
  let M : ℝ := ∑ v : V, m v
  let S : ℝ := ∑ h : History Γ n, ∑ v ∈ residual G m b d k n h, m v
  have hpoint (h : History Γ n) : historyCost G m b d k n h ≤
      (b / 2) * M + (d : ℝ) *
        (∑ v ∈ residual G m b d k n h, m v) :=
    actual_cost_le_boundary_plus_residual G m b hb.le d k hm hdeg n h
  have hsum := Finset.sum_le_sum (s := Finset.univ)
    (fun h _ => hpoint h)
  have hsum' : (∑ h : History Γ n, historyCost G m b d k n h) ≤
      A ^ n * ((b / 2) * M) + (d : ℝ) * S := by
    calc
      _ ≤ ∑ h : History Γ n,
          ((b / 2) * M + (d : ℝ) *
            (∑ v ∈ residual G m b d k n h, m v)) := hsum
      _ = _ := by
        simp [S, A, history_card, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hC : 0 ≤ C ^ n := pow_nonneg (by dsimp [C]; positivity) n
  have hgeom := history_mass_geometric G m b hb k d hm hdeg hhered n
  change C ^ n * S ≤ (C - 1) ^ n * A ^ n * M at hgeom
  have hmul := mul_le_mul_of_nonneg_left hsum' hC
  have hd : 0 ≤ (d : ℝ) := Nat.cast_nonneg _
  have hgeom' := mul_le_mul_of_nonneg_left hgeom hd
  dsimp only
  calc
    C ^ n * (∑ h : History Γ n, historyCost G m b d k n h) ≤
      C ^ n * (A ^ n * ((b / 2) * M) + (d : ℝ) * S) := hmul
    _ ≤ ((b / 2) * C ^ n + (d : ℝ) * (C - 1) ^ n) * A ^ n * M := by
      nlinarith [hgeom']

private theorem geometric_round_count (C b : ℝ) (d : ℕ)
    (hC : 1 < C) (hb : 0 < b) :
    ∃ n : ℕ, (d : ℝ) * (C - 1) ^ n ≤
      (b / 2) * C ^ n := by
  let r : ℝ := (C - 1) / C
  have hCpos : 0 < C := by linarith
  have hr1 : r < 1 := by
    dsimp [r]
    exact (div_lt_one hCpos).2 (by linarith)
  have heps : 0 < b / (2 * ((d : ℝ) + 1)) := by positivity
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one heps hr1
  refine ⟨n, ?_⟩
  have hpow : 0 < C ^ n := pow_pos hCpos _
  have hrpow : r ^ n = (C - 1) ^ n / C ^ n := by
    dsimp [r]
    rw [div_pow]
  rw [hrpow] at hn
  have hh : ((d : ℝ) + 1) * (C - 1) ^ n <
      (b / 2) * C ^ n := by
    have h := (div_lt_iff₀ hpow).mp hn
    have hd1 : 0 < (d : ℝ) + 1 := by positivity
    calc
      _ < ((d : ℝ) + 1) *
          ((b / (2 * ((d : ℝ) + 1))) * C ^ n) :=
        mul_lt_mul_of_pos_left h hd1
      _ = (b / 2) * C ^ n := by
        have hnz : (d : ℝ) + 1 ≠ 0 := ne_of_gt hd1
        field_simp
  have hnonneg : 0 ≤ (C - 1) ^ n := pow_nonneg (by linarith) _
  nlinarith

/-- The same round count works simultaneously for every finite graph
satisfying the degree and hereditary small-cut hypotheses. -/
theorem uniform_low_cost_round_count
    (b : ℝ) (hb : 0 < b) (d k : ℕ) :
    ∃ n : ℕ, ∀ {V : Type*} [Fintype V] [DecidableEq V]
      (G : SimpleGraph V) (m : V → ℝ),
      (∀ v, 0 ≤ m v) → (∀ v, G.degree v ≤ d) →
      HereditarySmallCutAt G m b k →
      let Γ := V → VertexLabel d k
      let C : ℝ := 2 * ((8 * conflictCap d k : ℕ) : ℝ)
      C ^ n * (∑ h : History Γ n, historyCost G m b d k n h) ≤
        b * C ^ n * (Fintype.card Γ : ℝ) ^ n *
          (∑ v : V, m v) := by
  classical
  let C : ℝ := 2 * ((8 * conflictCap d k : ℕ) : ℝ)
  have hC : 1 < C := by
    have hL : 0 < conflictCap d k := by
      dsimp [conflictCap]
      positivity
    dsimp [C]
    exact_mod_cast (show 1 < 2 * (8 * conflictCap d k) by omega)
  obtain ⟨n, hn⟩ := geometric_round_count C b d hC hb
  refine ⟨n, ?_⟩
  intro V _ _ G m hm hdeg hhered
  let Γ := V → VertexLabel d k
  have hM : 0 ≤ ∑ v : V, m v :=
    Finset.sum_nonneg (fun v _ => hm v)
  have hA : 0 ≤ (Fintype.card Γ : ℝ) ^ n := pow_nonneg (Nat.cast_nonneg _) _
  have hproduct : 0 ≤ (Fintype.card Γ : ℝ) ^ n * (∑ v : V, m v) :=
    mul_nonneg hA hM
  have hcoeff : (b / 2) * C ^ n + (d : ℝ) * (C - 1) ^ n ≤
      b * C ^ n := by linarith
  have hc := history_expected_cost G m b hb d k hm hdeg hhered n
  have hmul := mul_le_mul_of_nonneg_right hcoeff hproduct
  calc
    C ^ n * (∑ h : History Γ n, historyCost G m b d k n h) ≤
      ((b / 2) * C ^ n + (d : ℝ) * (C - 1) ^ n) *
        (Fintype.card Γ : ℝ) ^ n * (∑ v : V, m v) := hc
    _ ≤ b * C ^ n * (Fintype.card Γ : ℝ) ^ n * (∑ v : V, m v) := by
      nlinarith [hmul]

end ryo.Planar.TargetPrivatePartitionCost
end Unit353
section Unit354
-- ryo.TargetTerminalCost433
namespace ryo.Planar.TargetTerminalCost433
open scoped Classical
open TargetFinalSelectedPieces TargetChoice TargetFinalMarkedCut
open TargetPrivatePartitionCost TargetPrivateIteration TargetPrivateRoundCompose
open TargetPrivateLabelEquiv

/-- Both parameters are chosen before the order, graph, and public history.
The cost includes all selected boundaries and the final residual edges. -/
theorem uniform_private_cost (b : PublicBounds) (τ ε : ℝ) (hτ : 0 < τ) (he : 0 < ε) :
    let d := ⌈((2 ^ b.exponent : ℕ) : ℝ) / τ⌉₊
    ∃ K r : ℕ, 0 < K ∧ ∀ {n : ℕ} {g : AtlasA.Graph n}, AtlasA.simple g → AtlasA.plane g →
      ∀ P : PublicPhysicalData g b,
      let X := finalHeavyCut P.round.state τ
      let Γ := Active X → VertexLabel d K
      let m := fun x : Active X => (X.mass x.val : ℝ)
      (∑ h : History Γ r, historyCost (activeQuotient X) m ε d K r h) ≤
        (Fintype.card (History Γ r) : ℝ) * ε * (∑ x, m x) := by
  let d := ⌈((2 ^ b.exponent : ℕ) : ℝ) / τ⌉₊
  obtain ⟨K, hk, hc⟩ := TargetHereditary433.public_uniform_cut b τ ε hτ he
  obtain ⟨r, hr⟩ := uniform_low_cost_round_count.{0} ε he d K
  refine ⟨K, r, hk, ?_⟩
  intro n g hg hp P
  let X := finalHeavyCut P.round.state τ
  let m := fun x : Active X => (X.mass x.val : ℝ)
  have hd : ∀ x, (activeQuotient X).degree x ≤ d := fun x => by
    simpa only [d, P.exponent_eq] using final_active_degree_uniform P.round τ hτ x
  have H := hr (activeQuotient X) m (fun x => Nat.cast_nonneg _) hd (hc hg hp P)
  let C : ℝ := 2 * ((8 * conflictCap d K : ℕ) : ℝ)
  have hC : 0 < C := by unfold C conflictCap; positivity
  dsimp only
  apply le_of_mul_le_mul_left _ (pow_pos hC r)
  rw [history_card, Nat.cast_pow (Fintype.card (Active X → VertexLabel d K)) r]
  refine H.trans (le_of_eq ?_)
  dsimp only [C, m, X, d]
  ring

end ryo.Planar.TargetTerminalCost433
end Unit354
section Unit355
-- ryo.TargetPhysicalDeletion433
namespace ryo.Planar.TargetPhysicalDeletion433
open scoped Classical
open BagState TargetFinalSelectedPieces TargetChoice TargetFinalMarkedCut
open TargetPrivatePartitionCost TargetPrivateIteration TargetPrivateRemovedCharge
open TargetPrivateLabelEquiv

variable {n : ℕ} {G : SimpleGraph (Fin n)} (X : State G)

noncomputable def pair (x y : Active X) :=
  X.H.edgeFinset.filter (· ∈ cutPairEdges X.bag x.val y.val)

theorem pair_le (x y : Active X) :
    ((pair X x y).card : ℝ) ≤ min (mass X x) (mass X y) := by
  have one (a b : Active X) :
      ryo.BagMass.linkWeight X.H X.bag a.val b.val ≤ X.mass a.val := by
    have h := (Finset.single_le_sum (f := fun z => ryo.BagMass.linkWeight
      X.H X.activeBag a.val z) (fun _ _ => Nat.zero_le _) (Finset.mem_univ b.val)).trans
      (X.activeBag_linkWeight_sum_le_mass a.val a.property)
    have ha : a.val ∈ X.active := a.property
    have hb : b.val ∈ X.active := b.property
    simpa only [ryo.BagMass.linkWeight, State.activeBag, if_pos ha, if_pos hb] using h
  have h := X.cutPair_card_le_weight x.val y.val
  have hx := h.trans (one x y)
  rw [ryo.BagMass.linkWeight_symm] at h
  have hy := h.trans (one y x)
  unfold pair mass
  exact le_min (by exact_mod_cast hx) (by exact_mod_cast hy)

noncomputable def roundEdges (ε : ℝ) (d k : ℕ) (U : Finset (Active X))
    (label : Active X → VertexLabel d k) :=
  let J := (activeQuotient X).induce (↑U : Set (Active X))
  let S := selectedFamily (activeQuotient X) (mass X) ε d k U label
  Finset.univ.biUnion fun e : J.edgeFinset =>
    if ∃ P ∈ S, (e.val.out.1 ∈ P) ≠ (e.val.out.2 ∈ P)
    then pair X e.val.out.1.val e.val.out.2.val else ∅

theorem round_le (ε : ℝ) (d k : ℕ) (U : Finset (Active X))
    (label : Active X → VertexLabel d k) :
    ((roundEdges X ε d k U label).card : ℝ) ≤
      roundCutCost (activeQuotient X) (mass X) ε d k U label := by
  unfold roundEdges roundCutCost
  dsimp only
  refine (Nat.cast_le.mpr (Finset.card_biUnion_le)).trans ?_
  rw [Nat.cast_sum]
  apply Finset.sum_le_sum
  intro e _
  split
  · exact pair_le X _ _
  · simp

noncomputable def accumulated (ε : ℝ) (d k : ℕ) :
    (r : ℕ) → History (Active X → VertexLabel d k) r → Finset (Sym2 (Fin n))
  | 0, _ => ∅
  | r + 1, h => accumulated ε d k r h.1 ∪ roundEdges X ε d k
      (residual (activeQuotient X) (mass X) ε d k r h.1) h.2

theorem accumulated_le (ε : ℝ) (d k r : ℕ)
    (h : History (Active X → VertexLabel d k) r) :
    ((accumulated X ε d k r h).card : ℝ) ≤
      historyRoundCost (activeQuotient X) (mass X) ε d k r h := by
  induction r with
  | zero => simp [accumulated, historyRoundCost]
  | succ r ih =>
    rw [accumulated, historyRoundCost]
    refine (Nat.cast_le.mpr (Finset.card_union_le _ _)).trans ?_
    rw [Nat.cast_add]
    exact add_le_add (ih h.1) (round_le X _ _ _ _ _)

noncomputable def cleanup (U : Finset (Active X)) :=
  Finset.univ.biUnion fun z : Active X × Active X =>
    if z.1 ∈ U ∧ z.2 ∈ U ∧ (activeQuotient X).Adj z.1 z.2
    then pair X z.1 z.2 else ∅

noncomputable def deleted (ε : ℝ) (d k r : ℕ)
    (h : History (Active X → VertexLabel d k) r) :=
  accumulated X ε d k r h ∪ cleanup X (residual (activeQuotient X) (mass X) ε d k r h)

theorem deleted_le (ε : ℝ) (d k r : ℕ)
    (h : History (Active X → VertexLabel d k) r) :
    ((deleted X ε d k r h).card : ℝ) ≤
      historyCost (activeQuotient X) (mass X) ε d k r h := by
  unfold deleted historyCost
  refine (Nat.cast_le.mpr (Finset.card_union_le _ _)).trans ?_
  rw [Nat.cast_add]
  refine add_le_add (accumulated_le X ε d k r h) ?_
  unfold cleanup
  refine (Nat.cast_le.mpr Finset.card_biUnion_le).trans ?_
  rw [Nat.cast_sum]
  apply Finset.sum_le_sum
  intro z _
  split
  · exact pair_le X _ _
  · simp

theorem uniform_deleted_cost (b : PublicBounds) (τ ε : ℝ) (hτ : 0 < τ) (he : 0 < ε) :
    let d := ⌈((2 ^ b.exponent : ℕ) : ℝ) / τ⌉₊
    ∃ K r : ℕ, 0 < K ∧ ∀ {N : ℕ} {g : AtlasA.Graph N}, AtlasA.simple g → AtlasA.plane g →
      ∀ P : PublicPhysicalData g b,
      let Y := finalHeavyCut P.round.state τ
      let Ω := History (Active Y → VertexLabel d K) r
      (∑ h : Ω, ((deleted Y ε d K r h).card : ℝ)) ≤
        (Fintype.card Ω : ℝ) * ε * originalMass g := by
  obtain ⟨K, r, hk, H⟩ := TargetTerminalCost433.uniform_private_cost b τ ε hτ he
  refine ⟨K, r, hk, ?_⟩
  intro N g hg hp P
  let Y := finalHeavyCut P.round.state τ
  have hm : (∑ x : Active Y, mass Y x) ≤ originalMass g := by
    have h : (∑ x : Active Y, mass Y x) = ∑ x ∈ Y.active, (Y.mass x : ℝ) :=
      Finset.sum_attach Y.active (fun x => (Y.mass x : ℝ))
    rw [h]
    exact Y.total_active_mass_le_original
  refine le_trans (Finset.sum_le_sum (fun h _ => deleted_le Y ε _ K r h)) ?_
  exact (H hg hp P).trans (mul_le_mul_of_nonneg_left hm (by positivity))

end ryo.Planar.TargetPhysicalDeletion433

namespace ryo.Planar.TargetPhysicalDeletion433
open ryo.PlaneDrawingBridge TargetChoice TargetFinalMarkedCut TargetFinalSelectedPieces
open TargetPrivateIteration TargetPrivateLabelEquiv
open scoped Classical

theorem originalMass_le_seven {n : ℕ} {g : AtlasA.Graph n}
    (hs : AtlasA.simple g) (hp : AtlasA.plane g) : originalMass g ≤ 7 * n := by
  obtain ⟨p, hd⟩ := straightLineDrawing_of_plane g hs hp
  have he := SimpleGraph.RotationScheme.edge_bound _
    (SimpleGraph.isPlanarMap_geomCCWRotationScheme (graph g) p hd)
  rw [← (graph g).coe_edgeFinset, Set.ncard_coe_finset, Fintype.card_fin] at he
  unfold originalMass
  rw [← Nat.cast_sum, Finset.sum_add_distrib, (graph g).sum_degrees_eq_twice_card_edges]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
  exact_mod_cast (show n + 2 * (graph g).edgeFinset.card ≤ 7 * n by omega)

theorem uniform_deleted_linear (b : PublicBounds) (τ δ : ℝ) (hτ : 0 < τ) (hd : 0 < δ) :
    let d := ⌈((2 ^ b.exponent : ℕ) : ℝ) / τ⌉₊
    ∃ K r : ℕ, 0 < K ∧ ∀ {n : ℕ} {g : AtlasA.Graph n}, AtlasA.simple g → AtlasA.plane g →
      ∀ P : PublicPhysicalData g b,
      let Y := finalHeavyCut P.round.state τ
      let Ω := History (Active Y → VertexLabel d K) r
      (∑ h : Ω, ((deleted Y (δ / 7) d K r h).card : ℝ)) ≤
        (Fintype.card Ω : ℝ) * δ * n := by
  obtain ⟨K, r, hk, H⟩ := uniform_deleted_cost b τ (δ / 7) hτ (by positivity)
  refine ⟨K, r, hk, ?_⟩
  intro n g hs hp P
  refine (H hs hp P).trans ?_
  refine (mul_le_mul_of_nonneg_left (originalMass_le_seven hs hp) (by positivity :
    0 ≤ (Fintype.card _ : ℝ) * (δ / 7))).trans ?_
  exact le_of_eq (by ring)

end ryo.Planar.TargetPhysicalDeletion433
end Unit355
section Unit356
-- ryo.TargetActiveResidual433
namespace ryo.Planar.TargetActiveResidual433
open scoped Classical
open SimpleGraph TargetPrivateCandidateTransport TargetPrivateBoundaryTransport
open TargetPrivateSubtypeBridge TargetPrivateResidualStep TargetPrivateRemovedCharge
open TargetPrivateIteration TargetPrivateLabelEquiv TargetPrivateRestrictedView
open BagState TargetFinalSelectedPieces TargetPhysicalDeletion433 BoundedPartition

variable {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]

open TargetPrivateCandidateSlots

def event (J : SimpleGraph V) (m : V → ℝ) (b : ℝ) (d k : ℕ)
    (l : V → VertexLabel d k) (v : V) (R : Finset V → Prop) : Prop :=
  ∃ P, ∃ _hp : P ∈ eligibleSets J (edgeBoundary J m) (vertexMass m) b k,
    ∃ hv : v ∈ P, R P ∧ strictSelected l
      (eligibleSets J (edgeBoundary J m) (vertexMass m) b k) P ⟨v,hv⟩

theorem event_iso (J : SimpleGraph V) (J' : SimpleGraph W)
    (f : V ≃ W) (m : V → ℝ) (m' : W → ℝ)
    (b : ℝ) (d k : ℕ) (l : V → VertexLabel d k) (l' : W → VertexLabel d k)
    (ha : ∀ x y, J.Adj x y ↔ J'.Adj (f x) (f y))
    (hm : ∀ x, m' (f x) = m x) (hl : ∀ x, l' (f x) = l x) (v : V)
    (R : Finset V → Prop) (R' : Finset W → Prop)
    (hr : ∀ P, R P ↔ R' (P.image f)) :
    event J m b d k l v R ↔ event J' m' b d k l' (f v) R' := by
  let E := eligibleSets J (edgeBoundary J m) (vertexMass m) b k
  let E' := eligibleSets J' (edgeBoundary J' m') (vertexMass m') b k
  have he (P : Finset V) : P ∈ E ↔ P.image f ∈ E' :=
    eligible_candidate_image_iff J J' f m m' b k P (fun x _ y _ => ha x y)
      (edgeBoundary_transport_local J J' f m m' P (fun x y _ => ha x y)
        (fun x y _ _ => ⟨(hm x).symm, (hm y).symm⟩))
      (vertexMass_iso f m m' hm P)
  constructor
  · rintro ⟨P, hp, hv, hrp, hs⟩
    exact ⟨P.image f, (he P).mp hp, Finset.mem_image_of_mem _ hv, (hr P).mp hrp,
      (strictSelected_relabel_local f E E' l l' P ⟨v,hv⟩ hp
        (fun Q _ => he Q) (fun _ _ _ x _ => hl x)).mp hs⟩
  · rintro ⟨Q, hq, hv, hrq, hs⟩
    let P := Q.image f.symm
    have eq : P.image f = Q := by simp [P, Finset.image_image]
    have hp : P ∈ E := (he P).mpr (eq.symm ▸ (show Q ∈ E' from hq))
    have hvp : v ∈ P := by simpa [P] using Finset.mem_image_of_mem f.symm hv
    refine ⟨P, hp, hvp, (hr P).mpr (by rwa [eq]), (strictSelected_relabel_local f E E' l l' P ⟨v,hvp⟩ hp
      (fun R _ => he R) (fun _ _ _ x _ => hl x)).mpr ?_⟩
    generalize_proofs hne
    simpa only [eq] using hs

theorem carrier_iso (J : SimpleGraph V) (J' : SimpleGraph W)
    (f : V ≃ W) (m : V → ℝ) (m' : W → ℝ)
    (b : ℝ) (d k : ℕ) (l : V → VertexLabel d k) (l' : W → VertexLabel d k)
    (ha : ∀ x y, J.Adj x y ↔ J'.Adj (f x) (f y))
    (hm : ∀ x, m' (f x) = m x) (hl : ∀ x, l' (f x) = l x) (v : V) :
    selectedCarrier J m b k l v ↔ selectedCarrier J' m' b k l' (f v) := by
  have h := event_iso J J' f m m' b d k l l' ha hm hl v (fun _ => True) (fun _ => True)
      (fun _ => Iff.rfl)
  constructor
  · rintro ⟨P, hp, hv, hs⟩
    obtain ⟨Q, hq, hw, _, ht⟩ := h.mp ⟨P,hp,hv,trivial,hs⟩
    exact ⟨Q,hq,hw,ht⟩
  · rintro ⟨Q, hq, hw, ht⟩
    obtain ⟨P, hp, hv, _, hs⟩ := h.mpr ⟨Q,hq,hw,trivial,ht⟩
    exact ⟨P,hp,hv,hs⟩

omit [Fintype V] [DecidableEq V] [Fintype W] in
theorem inj_mem (f : V → W) (hf : Function.Injective f) (U : Finset V) (x : V) :
    f x ∈ U.image f ↔ x ∈ U := by
  constructor
  · intro h
    obtain ⟨y, hy, he⟩ := Finset.mem_image.mp h
    exact hf he ▸ hy
  · exact Finset.mem_image_of_mem _

theorem next_mem (J : SimpleGraph V) (m : V → ℝ) (b : ℝ) (d k : ℕ)
    (U : Finset V) (l : V → VertexLabel d k) (x : (↑U : Set V)) :
    x.val ∈ nextResidual J m b d k U l ↔
      ¬selectedCarrier (J.induce (↑U : Set V)) (m ∘ Subtype.val) b k (l ∘ Subtype.val) x := by
  rw [nextResidual_eq_complement_selected, inj_mem _ Subtype.val_injective,
    Finset.mem_sdiff, and_iff_right (Finset.mem_univ x), selectedFamily_union_iff,
    selectedCarrier_iff_round_selected]
  rfl

theorem next_image (J : SimpleGraph V) (J' : SimpleGraph W) (f : V → W)
    (hf : Function.Injective f) (m : V → ℝ) (m' : W → ℝ)
    (b : ℝ) (d k : ℕ) (l : V → VertexLabel d k) (l' : W → VertexLabel d k)
    (ha : ∀ x y, J.Adj x y ↔ J'.Adj (f x) (f y))
    (hm : ∀ x, m' (f x) = m x) (hl : ∀ x, l' (f x) = l x) (U : Finset V) :
    (nextResidual J m b d k U l).image f = nextResidual J' m' b d k (U.image f) l' := by
  let g : (↑U : Set V) → (↑(U.image f) : Set W) :=
    fun x => ⟨f x.val, Finset.mem_image_of_mem _ x.property⟩
  have bij : Function.Bijective g := by
    constructor
    · intro x y e
      exact Subtype.ext (hf (congrArg Subtype.val e))
    · intro y
      obtain ⟨x,hx,he⟩ := Finset.mem_image.mp y.property
      exact ⟨⟨x,hx⟩, Subtype.ext he⟩
  let e := Equiv.ofBijective g bij
  ext w
  by_cases hw : w ∈ U.image f
  · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hw
    let a : (↑U : Set V) := ⟨x,hx⟩
    rw [inj_mem f hf]
    exact (next_mem J m b d k U l a).trans ((not_congr
      (carrier_iso _ _ e (m ∘ Subtype.val) (m' ∘ Subtype.val) b d k
        (l ∘ Subtype.val) (l' ∘ Subtype.val) (fun x y => ha x.val y.val)
        (fun x => hm x.val) (fun x => hl x.val) a)).trans
          (next_mem J' m' b d k _ l' (e a)).symm)
  · exact iff_of_false (fun h => hw (Finset.image_mono f (nextResidual_subset J m b d k U l) h))
      (fun h => hw (nextResidual_subset J' m' b d k _ l' h))

theorem active_residual_image {n : ℕ} {G : SimpleGraph (Fin n)} (S : State G)
    (b : ℝ) (d k : ℕ) (l : ℕ → Fin n → VertexLabel d k) (t : ℕ) :
    (TargetPrivateIteration.residual (activeQuotient S) (mass S) b d k t
      (historyPrefix (fun j x => l j x.val) t)).image Subtype.val =
      restrictedRounds S S.active b k l t := by
  induction t with
  | zero =>
    rw [TargetPrivateIteration.residual, restrictedRounds]
    ext x
    exact ⟨fun h => by obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp h; exact a.property,
      fun hx => Finset.mem_image.mpr ⟨⟨x,hx⟩, Finset.mem_univ _, rfl⟩⟩
  | succ t ih =>
    rw [TargetPrivateIteration.residual, historyPrefix, restrictedRounds]
    dsimp only
    rw [next_image (activeQuotient S) (quotient S.H S.active S.bag) Subtype.val
      Subtype.val_injective (mass S) (fun x => (S.mass x : ℝ)) b d k _ (l t)
      (fun _ _ => Iff.rfl) (fun _ => rfl) (fun _ => rfl), ih]
    exact nextResidual_eq_restrictedNextActive S _
      (restrictedRounds_subset_initial S S.active b k l t) b d k (l t)

open TargetChoice TargetPrivateCandidateLocality

variable {n : ℕ} {G : SimpleGraph (Fin n)}

end ryo.Planar.TargetActiveResidual433
end Unit356
section Unit359
-- ryo.TargetPrivateClosed433
namespace ryo.Planar.TargetPrivateClosed433
open scoped Classical
open BagState TargetFinalSelectedPieces TargetPrivateIteration TargetPrivateRemovedCharge
open TargetPrivateLabelEquiv TargetPhysicalDeletion433 TargetPrivateResidualStep
open SimpleGraph

variable {n : ℕ} {G : SimpleGraph (Fin n)} (X : State G)

def survives (D : Finset (Sym2 (Fin n))) (x y : Active X) : Prop :=
  (activeQuotient X).Adj x y ∧ ∃ e ∈ pair X x y, e ∉ D

theorem symm {D : Finset (Sym2 (Fin n))} {x y : Active X}
    (h : survives X D x y) : survives X D y x := by
  obtain ⟨ha, e, he, hn⟩ := h
  obtain ⟨hg, u, hu, v, hv, rfl⟩ := Finset.mem_filter.mp he
  exact ⟨ha.symm, _, Finset.mem_filter.mpr ⟨hg, v, hv, u, hu, Sym2.eq_swap⟩, hn⟩

theorem same_piece (ε : ℝ) (d k : ℕ) (U : Finset (Active X))
    (l : Active X → VertexLabel d k) (a b : (↑U : Set (Active X)))
    (h : survives X (roundEdges X ε d k U l) a.val b.val)
    {P} (hp : P ∈ selectedFamily (activeQuotient X) (mass X) ε d k U l)
    (ha : a ∈ P) : b ∈ P := by
  by_contra hb
  let J := (activeQuotient X).induce (↑U : Set (Active X))
  have hadj : J.Adj a b := h.1
  let z : J.edgeFinset := ⟨s(a,b), SimpleGraph.mem_edgeFinset.mpr hadj⟩
  have heq : s(z.val.out.1, z.val.out.2) = s(a,b) := z.val.out_eq
  have hcross : (z.val.out.1 ∈ P) ≠ (z.val.out.2 ∈ P) := by
    rcases Sym2.eq_iff.mp heq with h' | h' <;> simp [h'.1, h'.2, ha, hb]
  have ht : ∃ Q ∈ selectedFamily (activeQuotient X) (mass X) ε d k U l,
      (z.val.out.1 ∈ Q) ≠ (z.val.out.2 ∈ Q) := ⟨P, hp, hcross⟩
  have hr := symm X h
  rcases Sym2.eq_iff.mp heq with h' | h'
  · obtain ⟨e, he, hn⟩ := h.2
    apply hn
    apply Finset.mem_biUnion.mpr
    refine ⟨z, Finset.mem_univ _, ?_⟩
    rw [if_pos ht, h'.1, h'.2]
    exact he
  · obtain ⟨e, he, hn⟩ := hr.2
    apply hn
    apply Finset.mem_biUnion.mpr
    refine ⟨z, Finset.mem_univ _, ?_⟩
    rw [if_pos ht, h'.1, h'.2]
    exact he

end ryo.Planar.TargetPrivateClosed433

namespace ryo.Planar.TargetPrivateClosed433
open scoped Classical
open BagState TargetFinalSelectedPieces TargetPrivateIteration TargetPrivateLabelEquiv
open TargetPhysicalDeletion433 TargetChoice TargetFinalMarkedCut SimpleGraph

variable {n : ℕ} {G : SimpleGraph (Fin n)}

end ryo.Planar.TargetPrivateClosed433

namespace ryo.Planar.TargetPrivateClosed433
open scoped Classical
open TargetFinalSelectedPieces TargetPrivateIteration TargetPrivateLabelEquiv
open TargetPhysicalDeletion433 TargetChoice TargetFinalMarkedCut

end ryo.Planar.TargetPrivateClosed433
end Unit359
section Unit360
-- ryo.TargetPrivateEdge433
namespace ryo.Planar.TargetPrivateEdge433
open scoped Classical
open SimpleGraph BagState TargetPrivateIteration TargetPrivateRemovedCharge
open TargetPrivateLabelEquiv TargetPrivateSubtypeBridge TargetActiveResidual433
open TargetFinalSelectedPieces TargetPhysicalDeletion433 TargetPrivateClosed433
open TargetPrivateRestrictedView TargetChoice

variable {n : ℕ} {G : SimpleGraph (Fin n)} (S : State G)
    {u v : Fin n} {a c : Active S}

theorem pair_owner (hu : u ∈ S.bag a.val) (hv : v ∈ S.bag c.val)
    (x y : Active S) (h : s(u,v) ∈ pair S x y) :
    (x = a ∧ y = c) ∨ (x = c ∧ y = a) := by
  obtain ⟨_, i, hi, j, hj, he⟩ := Finset.mem_filter.mp h
  rcases Sym2.eq_iff.mp he with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact Or.inl ⟨Subtype.ext (S.bag_unique x.property a.property hi hu),
      Subtype.ext (S.bag_unique y.property c.property hj hv)⟩
  · exact Or.inr ⟨Subtype.ext (S.bag_unique x.property c.property hi hv),
      Subtype.ext (S.bag_unique y.property a.property hj hu)⟩

theorem split_forces_cut (hu : u ∈ S.bag a.val) (hv : v ∈ S.bag c.val)
    (hadj : S.H.Adj u v) (b : ℝ) (d k : ℕ) (l : ℕ → Fin n → VertexLabel d k)
    (t : ℕ) (h : splitAtRound S b d k l t a.val c.val) :
    s(u,v) ∈ roundEdges S b d k (live S b d k l t) (fun z => l t z.val) := by
  obtain ⟨x,y,hx,hy,P,hp,hxp,hyp⟩ := h
  have ex : x.val = a := Subtype.ext hx
  have ey : y.val = c := Subtype.ext hy
  subst a c
  have ne : x.val.val ≠ y.val.val := fun he =>
    hyp ((show x = y from Subtype.ext (Subtype.ext he)) ▸ hxp)
  by_contra hn
  exact hyp (same_piece S b d k _ (fun z => l t z.val) x y
    ⟨⟨ne,x.val.property,y.val.property,u,hu,v,hv,hadj⟩,s(u,v),
      Finset.mem_filter.mpr ⟨mem_edgeFinset.mpr hadj,u,hu,v,hv,rfl⟩,hn⟩ hp hxp)

theorem round_iff (hu : u ∈ S.bag a.val) (hv : v ∈ S.bag c.val)
    (hadj : S.H.Adj u v) (b : ℝ) (d k : ℕ) (l : ℕ → Fin n → VertexLabel d k)
    (t : ℕ) :
    s(u,v) ∈ roundEdges S b d k (live S b d k l t) (fun z => l t z.val) ↔
      splitAtRound S b d k l t a.val c.val ∨ splitAtRound S b d k l t c.val a.val := by
  constructor
  · intro h
    obtain ⟨e, _, he⟩ := Finset.mem_biUnion.mp h
    split at he
    next hc =>
      obtain ⟨P,hp,hn⟩ := hc
      let x := e.val.out.1
      let y := e.val.out.2
      have hs : splitAtRound S b d k l t x.val.val y.val.val ∨
          splitAtRound S b d k l t y.val.val x.val.val := by
        by_cases hx : x ∈ P
        · exact Or.inl ⟨x,y,rfl,rfl,P,hp,hx,fun hy => hn (propext (iff_of_true hx hy))⟩
        · exact Or.inr ⟨y,x,rfl,rfl,P,hp,by
            by_contra hy
            exact hn (propext (iff_of_false hx hy)),hx⟩
      rcases pair_owner S hu hv x.val y.val he with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
      · rwa [h₁,h₂] at hs
      · rw [h₁,h₂] at hs
        exact hs.symm
    next => simp at he
  · rintro (h|h)
    · exact split_forces_cut S hu hv hadj b d k l t h
    · rw [Sym2.eq_swap]
      exact split_forces_cut S hv hu hadj.symm b d k l t h

theorem cleanup_iff (hu : u ∈ S.bag a.val) (hv : v ∈ S.bag c.val)
    (hadj : S.H.Adj u v) (U : Finset (Active S)) :
    s(u,v) ∈ cleanup S U ↔ a.val ≠ c.val ∧ a ∈ U ∧ c ∈ U := by
  constructor
  · intro h
    obtain ⟨z, _, he⟩ := Finset.mem_biUnion.mp h
    split at he
    next h =>
      have hn : z.1.val ≠ z.2.val := h.2.2.1
      rcases pair_owner S hu hv z.1 z.2 he with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
      · rw [← h₁,← h₂]
        exact ⟨hn,h.1,h.2.1⟩
      · rw [← h₁,← h₂]
        exact ⟨Ne.symm hn,h.2.1,h.1⟩
    next => simp at he
  · rintro ⟨hn,ha,hc⟩
    have ht : a ∈ U ∧ c ∈ U ∧ (activeQuotient S).Adj a c :=
      ⟨ha,hc,hn,a.property,c.property,u,hu,v,hv,hadj⟩
    apply Finset.mem_biUnion.mpr
    refine ⟨(a,c), Finset.mem_univ _, ?_⟩
    rw [if_pos ht]
    exact Finset.mem_filter.mpr ⟨mem_edgeFinset.mpr hadj,u,hu,v,hv,rfl⟩

noncomputable def bagHistory (d k : ℕ) (l : ℕ → Fin n → VertexLabel d k) (t : ℕ) :=
  historyPrefix (fun j (x : Active S) => l j x.val) t

theorem accumulated_iff (hu : u ∈ S.bag a.val) (hv : v ∈ S.bag c.val)
    (hadj : S.H.Adj u v) (b : ℝ) (d k : ℕ) (l : ℕ → Fin n → VertexLabel d k)
    (r : ℕ) :
    s(u,v) ∈ accumulated S b d k r (bagHistory S d k l r) ↔
      ∃ t < r, splitAtRound S b d k l t a.val c.val ∨
        splitAtRound S b d k l t c.val a.val := by
  induction r with
  | zero => simp [accumulated]
  | succ r ih =>
    rw [accumulated, Finset.mem_union]
    exact (or_congr ih (round_iff S hu hv hadj b d k l r)).trans (by
      constructor
      · rintro (⟨i,hi,h⟩|h)
        · exact ⟨i, by omega,h⟩
        · exact ⟨r,by omega,h⟩
      · rintro ⟨i,hi,h⟩
        rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl|hlt
        · exact Or.inr h
        · exact Or.inl ⟨i,hlt,h⟩)

theorem deleted_iff (hu : u ∈ S.bag a.val) (hv : v ∈ S.bag c.val)
    (hadj : S.H.Adj u v) (b : ℝ) (d k : ℕ) (l : ℕ → Fin n → VertexLabel d k)
    (r : ℕ) :
    s(u,v) ∈ deleted S b d k r (bagHistory S d k l r) ↔
      (∃ t < r, splitAtRound S b d k l t a.val c.val ∨
        splitAtRound S b d k l t c.val a.val) ∨
      (a.val ≠ c.val ∧ a.val ∈ restrictedRounds S S.active b k l r ∧
        c.val ∈ restrictedRounds S S.active b k l r) := by
  rw [deleted, Finset.mem_union, accumulated_iff S hu hv hadj, cleanup_iff S hu hv hadj,
    ← active_residual_image S b d k l r, inj_mem _ Subtype.val_injective,
    inj_mem _ Subtype.val_injective]
  rfl

open ryo.StableTargets

end ryo.Planar.TargetPrivateEdge433
end Unit360
section Unit365
-- ryo.TargetPrivateLaw433
namespace ryo.Planar.TargetPrivateLaw433
open scoped Classical
open SimpleGraph BagState TargetFinalSelectedPieces TargetPrivateIteration
open TargetPrivateLabelEquiv TargetPhysicalDeletion433 TargetChoice TargetPrivateEdge433
open TargetPrivateSubtypeBridge TargetPrivateComponent433 TargetCanonicalComponent433
open TargetPrivateGlobalSampling TargetPrivateClosed433 BoundedPartition TargetPrivateRoundCompose
noncomputable section

variable {n d k t : ℕ} {g g' : AtlasA.Graph n} {B : PublicBounds}

theorem prefix_inj {Γ : Type*} (f h : ℕ → Γ) (r : ℕ)
    (he : historyPrefix f r = historyPrefix h r) : ∀ i < r, f i = h i := by
  induction r with
  | zero => simp
  | succ r ih =>
    have he := Prod.mk.inj (show (historyPrefix f r,f r) = (historyPrefix h r,h r) from he)
    intro i hi
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt|rfl
    · exact ih he.1 i hlt
    · exact he.2

def historyEquiv (V : Type*) [Fintype V] (d k t : ℕ) :
    (V → Fin t → VertexLabel d k) ≃ History (V → VertexLabel d k) t := by
  refine Equiv.ofBijective (fun ω => historyPrefix (stream ω) t)
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨?_,?_⟩)
  · intro ω η he
    funext v i
    simpa [stream,i.isLt] using congrFun (prefix_inj (stream ω) (stream η) t he i i.isLt) v
  · simp only [history_card, Fintype.card_fun, Fintype.card_fin, ← pow_mul, Nat.mul_comm]

theorem transfer {G : SimpleGraph (Fin n)} (S : State G)
    (f : History (Active S → VertexLabel d k) t → ℝ) (M : ℝ)
    (h : (∑ a, f a) ≤ Fintype.card (History (Active S → VertexLabel d k) t) * M) :
    (∑ ω : Sample n d k t, f (bagHistory S d k (stream ω) t)) ≤
      Fintype.card (Sample n d k t) * M := by
  let e := historyEquiv (Active S) d k t
  have ht := projection_crossmul S.active (fun a => f (e a))
  have he : (∑ a, f (e a)) = ∑ a, f a := Fintype.sum_equiv e _ _ (fun _ => rfl)
  change (Fintype.card (Active S → Fin t → VertexLabel d k) : ℝ) *
      (∑ ω : Sample n d k t, f (bagHistory S d k (stream ω) t)) =
    Fintype.card (Sample n d k t) * ∑ a, f (e a) at ht
  haveI : Nonempty (Active S → Fin t → VertexLabel d k) := ⟨fun _ _ => blank d k⟩
  have hc : (0 : ℝ) < Fintype.card (Active S → Fin t → VertexLabel d k) := by
    exact_mod_cast Fintype.card_pos
  apply le_of_mul_le_mul_left _ hc
  rw [ht,he,mul_left_comm, Fintype.card_congr e]
  exact mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _)

end
end ryo.Planar.TargetPrivateLaw433
end Unit365
section Unit380
-- ryo.TargetSeparatedEdges433
namespace ryo.Planar.TargetSeparatedEdges433
open scoped Classical
open SimpleGraph BagState TargetHistogram TargetQuotientPart433 TargetQuotientRounds433
open TargetPrivateLaw433 TargetPrivateEdge433 TargetPhysicalDeletion433 TargetFinalSelectedPieces
open TargetBagObservation433 TargetCanonicalComponent433 ryo.PlaneDrawingBridge TCS500.Full.D
noncomputable section

variable {n : ℕ} {G : SimpleGraph (Fin n)} (S : State G)

theorem endpoints (e : Edge S) :
    src S e ∈ S.active ∧ dst S e ∈ S.active ∧
      ∃ u ∈ S.bag (src S e), ∃ v ∈ S.bag (dst S e), S.H.Adj u v ∧ s(u,v) = e.val :=
  (ends S e).choose_spec.choose_spec

theorem sep_iff {U : Type*} (w : Fin n → U) (e : Edge S) :
    e ∈ separated S w ↔ w (src S e) ≠ w (dst S e) := by simp [separated]

theorem private_loss (b : ℝ) (d k t : ℕ) (ω : Sample n d k t) :
    (separated S (part S b d k t ω)).card ≤
      (deleted S b d k t (bagHistory S d k (stream ω) t)).card := by
  apply Finset.card_le_card_of_injOn Subtype.val _ (Subtype.val_injective.injOn)
  intro e he
  have hn := (sep_iff S _ e).mp he
  obtain ⟨ha,hc,u,hu,v,hv,h,heq⟩ := endpoints S e
  rw [Finset.mem_coe, ← heq, deleted_iff S (a := ⟨src S e,ha⟩) (c := ⟨dst S e,hc⟩) hu hv h]
  by_contra hc'
  have hb : (base S).Adj (src S e) (dst S e) :=
    ⟨fun h => hn (congrArg _ h),ha,hc,u,hu,v,hv,h⟩
  have hkeep : (kept S b (stream ω) t).Adj (src S e) (dst S e) := ⟨hb,hc'⟩
  exact hn (region_eq hkeep.reachable)

end
end ryo.Planar.TargetSeparatedEdges433
end Unit380
section Unit382
-- ryo.TargetRefinedEdit433
namespace ryo.Planar.TargetSeparatedEdges433
open scoped Classical
open SimpleGraph BagState TargetHistogram TargetQuotientRounds433 TargetQuotientPart433
open TargetBagObservation433 ryo.PlaneDrawingBridge TCS500.Full.D TargetPrivateLaw433
open TargetCommonClass433 TargetPhysicalDeletion433 TargetPrivateComponent433 TargetChoice
noncomputable section
variable {n : ℕ} {g : AtlasA.Graph n} (hg : AtlasA.simple g) (S : State (graph g))

theorem private_estimate (B : PublicBounds) (τ δ : ℝ) (hτ : 0 < τ) (hδ : 0 < δ) :
    let d := ⌈((2 ^ B.exponent : ℕ) : ℝ) / τ⌉₊
    ∃ k t : ℕ, 0 < k ∧ ∀ {n : ℕ} {g : AtlasA.Graph n}, AtlasA.simple g → AtlasA.plane g →
      ∀ P : PublicPhysicalData g B,
      let R := terminal P τ
      (∑ ω : Sample n d k t, ((separated R (part R (δ/7) d k t ω)).card : ℝ)) ≤
        Fintype.card (Sample n d k t) * (δ * n) := by
  intro d
  obtain ⟨k,t,hk,H⟩ := uniform_deleted_linear B τ δ hτ hδ
  refine ⟨k,t,hk,?_⟩
  intro n g hs hp P R
  have h := transfer R (fun a => ((deleted R (δ/7) d k t a).card : ℝ)) (δ * n)
    (by rw [← mul_assoc]; exact H hs hp P)
  refine le_trans (Finset.sum_le_sum ?_) h
  intro ω _
  exact_mod_cast private_loss R (δ/7) d k t ω

end
end ryo.Planar.TargetSeparatedEdges433
end Unit382
open scoped Classical BigOperators
open Finset SimpleGraph ryo.Planar ryo.Planar.BagState ryo.Planar.TargetChoice
open ryo.Planar.TargetSeparatedEdges433 ryo.Planar.TargetQuotientPart433 ryo.Planar.TargetPrivateLaw433 ryo.Planar.TargetPrivateComponent433
theorem solution (B : PublicBounds) (τ δ : ℝ) (hτ : 0 < τ) (hδ : 0 < δ) :
    let d := ⌈((2 ^ B.exponent : ℕ) : ℝ) / τ⌉₊
    ∃ k t : ℕ, 0 < k ∧ ∀ {n : ℕ} {g : AtlasA.Graph n}, AtlasA.simple g → AtlasA.plane g →
      ∀ P : PublicPhysicalData g B,
      let R := terminal P τ
      (∑ ω : Sample n d k t, ((separated R (part R (δ/7) d k t ω)).card : ℝ)) ≤
        Fintype.card (Sample n d k t) * (δ * n) :=
  @ryo.Planar.TargetSeparatedEdges433.private_estimate B τ δ hτ hδ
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