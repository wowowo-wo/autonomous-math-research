import Theorems.Thm_ryo4376_PrivateLoss
import Theorems.Thm_ryo4376_PublicRound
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
section Unit0
-- ryo.FiniteUniversalCoupling
/-! Exact permutation counts for finite token couplings of rational distributions.
The token universe is the requested product with `Fin M`. -/

namespace ryo.FiniteUniversalCoupling

open scoped Classical BigOperators

variable {α : Type*} [Fintype α] [DecidableEq α]

private noncomputable def rank : α ≃ Fin (Fintype.card α) := Fintype.equivFin α

def Wins (s : Finset α) (π : Equiv.Perm α) (x : α) : Prop :=
  x ∈ s ∧ ∀ y ∈ s, rank (π x) ≤ rank (π y)

omit [Fintype α] in
private theorem swap_mem_u0 (s : Finset α) {a b : α}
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

private def swapDomain_u0 (a b : α) : Equiv.Perm α ≃ Equiv.Perm α where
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

private theorem wins_swap_u0 (s : Finset α) {a b : α} (ha : a ∈ s)
    (hb : b ∈ s) (π : Equiv.Perm α) :
    Wins s (swapDomain_u0 a b π) a ↔ Wins s π b := by
  constructor
  · intro h
    refine ⟨hb, ?_⟩
    intro z hz
    have hmin := h.2 ((Equiv.swap a b) z) ((swap_mem_u0 s ha hb z).2 hz)
    simpa [swapDomain_u0, Equiv.trans_apply, Equiv.swap_apply_left,
      Equiv.swap_apply_self] using hmin
  · intro h
    refine ⟨ha, ?_⟩
    intro z hz
    have hmin := h.2 ((Equiv.swap a b) z) ((swap_mem_u0 s ha hb z).2 hz)
    change rank (((Equiv.swap a b).trans π) a) ≤
      rank (((Equiv.swap a b).trans π) z)
    simpa only [Equiv.trans_apply, Equiv.swap_apply_left] using hmin

private theorem winner_sum_one_u0 (s : Finset α) (hs : s.Nonempty)
    (π : Equiv.Perm α) :
    (∑ x ∈ s, if Wins s π x then (1 : ℕ) else 0) = 1 := by
  obtain ⟨x, hx, hmin⟩ := s.exists_min_image (fun z => rank (π z)) hs
  have hwin (y : α) (hy : y ∈ s) : Wins s π y ↔ x = y := by
    constructor
    · intro h
      exact π.injective (rank.injective (le_antisymm (hmin y hy) (h.2 x hx)))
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

/-- The eligible token with least permutation rank. -/
noncomputable def firstToken (s : Finset α) (hs : s.Nonempty)
    (π : Equiv.Perm α) : α :=
  Classical.choose (s.exists_min_image (fun z => rank (π z)) hs)

omit [DecidableEq α] in
theorem firstToken_wins (s : Finset α) (hs : s.Nonempty)
    (π : Equiv.Perm α) : Wins s π (firstToken s hs π) := by
  exact Classical.choose_spec (s.exists_min_image (fun z => rank (π z)) hs)

omit [DecidableEq α] in
theorem wins_iff_firstToken (s : Finset α) (hs : s.Nonempty)
    (π : Equiv.Perm α) (x : α) :
    Wins s π x ↔ x = firstToken s hs π := by
  constructor
  · intro hx
    apply π.injective
    apply rank.injective
    exact le_antisymm (hx.2 _ (firstToken_wins s hs π).1)
      ((firstToken_wins s hs π).2 _ hx.1)
  · intro hx
    subst x
    exact firstToken_wins s hs π

noncomputable def winCount (s : Finset α) (x : α) : ℕ :=
  ∑ π : Equiv.Perm α, if Wins s π x then 1 else 0

theorem winCount_eq (s : Finset α) {x y : α} (hx : x ∈ s) (hy : y ∈ s) :
    winCount s x = winCount s y := by
  unfold winCount
  apply Fintype.sum_equiv (swapDomain_u0 y x)
  intro π
  have h := wins_swap_u0 s hy hx π
  simp only [h]

/-- In a uniform random permutation of all candidates, each member of the
nonempty neighborhood wins exactly one share of the permutations. -/
theorem card_mul_winCount (s : Finset α) (hs : s.Nonempty) (x : α)
    (hx : x ∈ s) :
    s.card * winCount s x = Fintype.card (Equiv.Perm α) := by
  have htotal : (∑ y ∈ s, winCount s y) = Fintype.card (Equiv.Perm α) := by
    simp only [winCount]
    rw [Finset.sum_comm]
    simp_rw [winner_sum_one_u0 s hs]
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

/-- Number of permutations whose first token in `s` lies in `t`. -/
noncomputable def subsetWinCount (s t : Finset α) : ℕ :=
  ∑ π : Equiv.Perm α, if ∃ x ∈ t, Wins s π x then 1 else 0

private theorem subsetWinCount_eq_sum (s t : Finset α) :
    subsetWinCount s t = ∑ x ∈ t, winCount s x := by
  unfold subsetWinCount winCount
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro π _
  by_cases h : ∃ x ∈ t, Wins s π x
  · obtain ⟨x, hxt, hx⟩ := h
    rw [if_pos ⟨x, hxt, hx⟩]
    symm
    calc
      (∑ y ∈ t, if Wins s π y then (1 : ℕ) else 0)
          = ∑ y ∈ t, if x = y then (1 : ℕ) else 0 := by
              apply Finset.sum_congr rfl
              intro y _
              have heq : Wins s π y ↔ x = y := by
                constructor
                · exact fun hy => π.injective (rank.injective
                    (le_antisymm (hx.2 y hy.1) (hy.2 x hx.1)))
                · intro hxy
                  subst y
                  exact hx
              simp only [heq]
      _ = 1 := by simp [Finset.sum_ite_eq, hxt]
  · rw [if_neg h]
    symm
    apply Finset.sum_eq_zero
    intro x hxt
    simp [show ¬ Wins s π x from fun hx => h ⟨x, hxt, hx⟩]

/-- Exact integer probability identity for the first token of a nonempty set. -/
theorem card_mul_subsetWinCount (s t : Finset α) (hs : s.Nonempty)
    (hts : t ⊆ s) :
    s.card * subsetWinCount s t = t.card * Fintype.card (Equiv.Perm α) := by
  rw [subsetWinCount_eq_sum, Finset.mul_sum]
  calc
    (∑ x ∈ t, s.card * winCount s x)
        = ∑ x ∈ t, Fintype.card (Equiv.Perm α) := by
            apply Finset.sum_congr rfl
            intro x hx
            exact card_mul_winCount s hs x (hts hx)
    _ = t.card * Fintype.card (Equiv.Perm α) := by simp

def Agree {γ : Type*} (label : α → γ) (s t : Finset α)
    (π : Equiv.Perm α) : Prop :=
  ∃ x y, Wins s π x ∧ Wins t π y ∧ label x = label y

omit [DecidableEq α] in
theorem agree_iff_firstToken {γ : Type*} (label : α → γ)
    (s t : Finset α) (hs : s.Nonempty) (ht : t.Nonempty)
    (π : Equiv.Perm α) :
    Agree label s t π ↔
      label (firstToken s hs π) = label (firstToken t ht π) := by
  constructor
  · rintro ⟨x, y, hx, hy, hxy⟩
    rwa [(wins_iff_firstToken s hs π x).mp hx,
      (wins_iff_firstToken t ht π y).mp hy] at hxy
  · intro h
    exact ⟨_, _, firstToken_wins s hs π, firstToken_wins t ht π, h⟩

noncomputable def agreeCount {γ : Type*} (label : α → γ)
    (s t : Finset α) : ℕ :=
  ∑ π : Equiv.Perm α, if Agree label s t π then 1 else 0

/-- A common token first in the union forces identical outputs. -/
theorem commonFirst_le_agreeCount {γ : Type*} (label : α → γ)
    (s t : Finset α) :
    subsetWinCount (s ∪ t) (s ∩ t) ≤ agreeCount label s t := by
  unfold subsetWinCount agreeCount
  apply Finset.sum_le_sum
  intro π _
  by_cases h : ∃ x ∈ s ∩ t, Wins (s ∪ t) π x
  · obtain ⟨x, hxst, hwin⟩ := h
    have hxs : x ∈ s := (Finset.mem_inter.mp hxst).1
    have hxt : x ∈ t := (Finset.mem_inter.mp hxst).2
    have hs : Wins s π x := ⟨hxs, fun y hy => hwin.2 y (Finset.mem_union_left t hy)⟩
    have ht : Wins t π x := ⟨hxt, fun y hy => hwin.2 y (Finset.mem_union_right s hy)⟩
    have hagree : Agree label s t π := ⟨x, x, hs, ht, rfl⟩
    have hex : ∃ z, (z ∈ s ∧ z ∈ t) ∧ Wins (s ∪ t) π z :=
      ⟨x, ⟨hxs, hxt⟩, hwin⟩
    simp [hex, hagree]
  · have hnot : ¬ ∃ x, (x ∈ s ∧ x ∈ t) ∧ Wins (s ∪ t) π x := by
      intro ⟨x, hst, hw⟩
      exact h ⟨x, Finset.mem_inter.mpr hst, hw⟩
    simp [hnot]

section Tokens

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {M : ℕ}

/-- Eligible tokens occupy the initial segment of each coordinate fiber. -/
def tokenSet (c : ι → ℕ) : Finset (ι × Fin M) :=
  Finset.univ.filter (fun x => x.2.val < c x.1)

omit [Fintype ι] [DecidableEq ι] in
private theorem card_level (c : ι → ℕ) (hc : ∀ i, c i ≤ M) (i : ι) :
    (Finset.univ.filter (fun r : Fin M => r.val < c i)).card = c i := by
  by_cases hEq : c i = M
  · have hfull : (Finset.univ.filter (fun r : Fin M => r.val < c i)) = Finset.univ := by
      ext r
      simp [hEq]
    rw [hfull, Finset.card_fin, hEq]
  · have hlt : c i < M := by
      have hle := hc i
      omega
    let b : Fin M := ⟨c i, hlt⟩
    have hset : (Finset.univ.filter (fun r : Fin M => r.val < c i)) =
        Finset.Iio b := by
      ext r
      simp [b, Fin.lt_def]
    rw [hset, Fin.card_Iio]

omit [DecidableEq ι] in
theorem card_tokenSet (c : ι → ℕ) (hc : ∀ i, c i ≤ M) :
    (tokenSet (M := M) c).card = ∑ i, c i := by
  unfold tokenSet
  rw [Finset.card_filter, ← Finset.univ_product_univ, Finset.sum_product]
  apply Finset.sum_congr rfl
  intro i _
  simpa [← Finset.card_filter] using card_level (M := M) c hc i

/-- The output is the coordinate of the first eligible token. -/
noncomputable def tokenOutput (c : ι → ℕ)
    (hc : (tokenSet (M := M) c).Nonempty)
    (π : Equiv.Perm (ι × Fin M)) : ι :=
  (firstToken (tokenSet c) hc π).1

omit [DecidableEq ι] in
theorem token_agreement_event (c d : ι → ℕ)
    (hc : (tokenSet (M := M) c).Nonempty)
    (hd : (tokenSet (M := M) d).Nonempty)
    (π : Equiv.Perm (ι × Fin M)) :
    Agree Prod.fst (tokenSet c) (tokenSet d) π ↔
      tokenOutput c hc π = tokenOutput d hd π :=
  agree_iff_firstToken Prod.fst _ _ hc hd π

/-- The overlap of two token sets gives an exact lower bound on agreement. -/
theorem token_agreement (c d : ι → ℕ) (hM : 0 < M)
    (hcM : (∑ i, c i) = M) :
    (tokenSet (M := M) c ∩ tokenSet (M := M) d).card *
        Fintype.card (Equiv.Perm (ι × Fin M)) ≤
      (tokenSet (M := M) c ∪ tokenSet (M := M) d).card *
        agreeCount Prod.fst (tokenSet (M := M) c) (tokenSet (M := M) d) := by
  have hc : ∀ i, c i ≤ M := by
    intro j
    rw [← hcM]
    exact Finset.single_le_sum (fun k _ => Nat.zero_le (c k)) (Finset.mem_univ j)
  have hne : (tokenSet (M := M) c).Nonempty := by
    apply Finset.card_pos.mp
    rw [card_tokenSet c hc, hcM]
    exact hM
  have hune : (tokenSet (M := M) c ∪ tokenSet (M := M) d).Nonempty :=
    hne.mono (Finset.subset_union_left)
  have hcount := card_mul_subsetWinCount
    (tokenSet (M := M) c ∪ tokenSet (M := M) d)
    (tokenSet (M := M) c ∩ tokenSet (M := M) d) hune Finset.inter_subset_union
  calc
    _ = (tokenSet (M := M) c ∪ tokenSet (M := M) d).card *
          subsetWinCount _ _ := hcount.symm
    _ ≤ _ := Nat.mul_le_mul_left _ (commonFirst_le_agreeCount Prod.fst _ _)

private theorem token_inter_eq_min (c d : ι → ℕ) :
    tokenSet (M := M) c ∩ tokenSet d =
      tokenSet (fun i => min (c i) (d i)) := by
  ext x
  simp [tokenSet]

private theorem token_union_eq_max (c d : ι → ℕ) :
    tokenSet (M := M) c ∪ tokenSet d =
      tokenSet (fun i => max (c i) (d i)) := by
  ext x
  simp [tokenSet]

/-- The token overlap deficit is exactly the coordinatewise L1 distance. -/
def l1Count (c d : ι → ℕ) : ℕ :=
  ∑ i, (max (c i) (d i) - min (c i) (d i))

theorem token_overlap_deficit (c d : ι → ℕ)
    (hc : ∀ i, c i ≤ M) (hd : ∀ i, d i ≤ M) :
    (tokenSet (M := M) c ∩ tokenSet (M := M) d).card +
        l1Count c d =
      (tokenSet (M := M) c ∪ tokenSet (M := M) d).card := by
  unfold l1Count
  rw [token_inter_eq_min, token_union_eq_max]
  rw [card_tokenSet (fun i => min (c i) (d i))
    (fun i => (min_le_left _ _).trans (hc i))]
  rw [card_tokenSet (fun i => max (c i) (d i))
    (fun i => max_le (hc i) (hd i))]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  exact Nat.add_sub_of_le min_le_max

/-- Integer form of `|A∩B|/|A∪B| ≥ 1 - ‖c-d‖₁/M`. -/
theorem token_overlap_tv (c d : ι → ℕ) (hcM : (∑ i, c i) = M)
    (hdM : (∑ i, d i) = M) :
    (M - l1Count c d) *
        (tokenSet (M := M) c ∪ tokenSet (M := M) d).card ≤
      M * (tokenSet (M := M) c ∩ tokenSet (M := M) d).card := by
  have hc : ∀ i, c i ≤ M := by
    intro i
    rw [← hcM]
    exact Finset.single_le_sum (fun j _ => Nat.zero_le (c j)) (Finset.mem_univ i)
  have hd : ∀ i, d i ≤ M := by
    intro i
    rw [← hdM]
    exact Finset.single_le_sum (fun j _ => Nat.zero_le (d j)) (Finset.mem_univ i)
  let A := tokenSet (M := M) c
  let B := tokenSet (M := M) d
  let I := (A ∩ B).card
  let U := (A ∪ B).card
  let D := l1Count c d
  have hdef : I + D = U := token_overlap_deficit c d hc hd
  have hle : M ≤ U := by
    rw [← hcM, ← card_tokenSet c hc]
    exact Finset.card_le_card Finset.subset_union_left
  change (M - D) * U ≤ M * I
  by_cases hDM : D ≤ M
  · have hsub : (M - D) + D = M := Nat.sub_add_cancel hDM
    have hleft : M - D ≤ I := by omega
    calc
      (M - D) * U = (M - D) * (I + D) := by rw [hdef]
      _ = (M - D) * I + (M - D) * D := Nat.mul_add _ _ _
      _ ≤ (M - D) * I + I * D :=
        Nat.add_le_add_left (Nat.mul_le_mul_right D hleft) _
      _ = ((M - D) + D) * I := by simp [add_mul, Nat.mul_comm]
      _ = M * I := by rw [hsub]
  · have hzero : M - D = 0 := Nat.sub_eq_zero_of_le (Nat.le_of_not_ge hDM)
    simp [hzero]

/-- The finite common-permutation coupling has the `1 - 2 TV` agreement bound. -/
theorem token_agreement_tv (c d : ι → ℕ) (hM : 0 < M)
    (hcM : (∑ i, c i) = M) (hdM : (∑ i, d i) = M) :
    (M - l1Count c d) * Fintype.card (Equiv.Perm (ι × Fin M)) ≤
      M * agreeCount Prod.fst (tokenSet (M := M) c) (tokenSet (M := M) d) := by
  let A := tokenSet (M := M) c
  let B := tokenSet (M := M) d
  let I := (A ∩ B).card
  let U := (A ∪ B).card
  let N := Fintype.card (Equiv.Perm (ι × Fin M))
  let C := agreeCount Prod.fst A B
  have hc : ∀ i, c i ≤ M := by
    intro i
    rw [← hcM]
    exact Finset.single_le_sum (fun j _ => Nat.zero_le (c j)) (Finset.mem_univ i)
  have hU : 0 < U := by
    have hcard : A.card = M := (card_tokenSet c hc).trans hcM
    exact lt_of_lt_of_le hM (hcard ▸ Finset.card_le_card Finset.subset_union_left)
  have h1 : I * N ≤ U * C := token_agreement c d hM hcM
  have h2 : (M - l1Count c d) * U ≤ M * I := token_overlap_tv c d hcM hdM
  apply Nat.le_of_mul_le_mul_left (c := U) ?_ hU
  calc
    U * ((M - l1Count c d) * N) = ((M - l1Count c d) * U) * N := by ac_rfl
    _ ≤ (M * I) * N := Nat.mul_le_mul_right N h2
    _ = M * (I * N) := by ac_rfl
    _ ≤ M * (U * C) := Nat.mul_le_mul_left M h1
    _ = U * (M * C) := by ac_rfl

end Tokens

end ryo.FiniteUniversalCoupling
end Unit0
section Unit1
-- ryo.TargetFiniteLawEdgeCoupling
open Finset
open scoped Classical BigOperators
namespace ryo.Planar.TargetHistogram
open ryo.FiniteUniversalCoupling

/-- Empirical count of one outcome under a shared finite sample. -/
noncomputable def empiricalCount
    {Ω I : Type*} [Fintype Ω] [Fintype I]
    (a : Ω → I) (i : I) : ℕ :=
  (Finset.univ.filter fun ω => a ω = i).card

theorem empiricalCount_total
    {Ω I : Type*} [Fintype Ω] [Fintype I]
    (a : Ω → I) :
    (∑ i : I, empiricalCount a i) = Fintype.card Ω := by
  classical
  simp only [empiricalCount, Finset.card_eq_sum_ones, Finset.sum_filter]
  rw [Finset.sum_comm]
  simp

private theorem sum_left_mismatch_count
    {Ω I : Type*} [Fintype Ω] [Fintype I]
    (a b : Ω → I) :
    (∑ i : I,
      ((Finset.univ.filter fun ω => a ω = i) \
        (Finset.univ.filter fun ω => b ω = i)).card) =
      (Finset.univ.filter fun ω => a ω ≠ b ω).card := by
  classical
  have hset (i : I) :
      (Finset.univ.filter fun ω => a ω = i) \
        (Finset.univ.filter fun ω => b ω = i) =
      Finset.univ.filter (fun ω => a ω = i ∧ b ω ≠ i) := by
    ext ω
    simp
  simp_rw [hset]
  simp only [Finset.card_eq_sum_ones, Finset.sum_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro ω _
  by_cases h : a ω = b ω
  · simp [h]
  · have ht (i : I) : (a ω = i ∧ b ω ≠ i) ↔ i = a ω := by
      constructor
      · exact fun hi => hi.1.symm
      · intro hi
        subst i
        exact ⟨rfl, fun hb => h hb.symm⟩
    simp_rw [ht]
    simp [h]

/-- Coupling two empirical laws with the same sample bounds their L1
    count distance by twice the number of samples where outcomes differ. -/
theorem empirical_l1_le_two_mismatch
    {Ω I : Type*} [Fintype Ω] [Fintype I]
    (a b : Ω → I) :
    l1Count (empiricalCount a) (empiricalCount b) ≤
      2 * (Finset.univ.filter fun ω => a ω ≠ b ω).card := by
  classical
  let A : I → Finset Ω := fun i => Finset.univ.filter fun ω => a ω = i
  let B : I → Finset Ω := fun i => Finset.univ.filter fun ω => b ω = i
  have hpoint (i : I) :
      max (A i).card (B i).card - min (A i).card (B i).card ≤
        (A i \ B i).card + (B i \ A i).card := by
    have ha := Finset.card_sdiff_add_card_inter (A i) (B i)
    have hb := Finset.card_sdiff_add_card_inter (B i) (A i)
    rw [Finset.inter_comm] at hb
    omega
  have hsum : l1Count (empiricalCount a) (empiricalCount b) ≤
      (∑ i : I, (A i \ B i).card) +
        ∑ i : I, (B i \ A i).card := by
    unfold l1Count empiricalCount
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro i _
    exact hpoint i
  have ha := sum_left_mismatch_count a b
  have hb := sum_left_mismatch_count b a
  change (∑ i : I, (A i \ B i).card) = _ at ha
  change (∑ i : I, (B i \ A i).card) = _ at hb
  rw [ha, hb] at hsum
  have hs : (Finset.univ.filter fun ω => b ω ≠ a ω) =
      (Finset.univ.filter fun ω => a ω ≠ b ω) := by
    ext ω
    simp [ne_comm]
  rw [hs] at hsum
  omega

/-- The public token permutation disagrees with probability at most
    the empirical L1 distance divided by the common sample count. -/
theorem token_disagreement_le_empirical_l1
    {I : Type*} [Fintype I] [DecidableEq I]
    (M : ℕ) (hM : 0 < M)
    (c d : I → ℕ) (hcM : (∑ i, c i) = M)
    (hdM : (∑ i, d i) = M) :
    let A := tokenSet (M := M) c
    let B := tokenSet (M := M) d
    let hc : A.Nonempty := by
      have hc' : ∀ i, c i ≤ M := by
        intro i
        rw [← hcM]
        exact Finset.single_le_sum (fun j _ => Nat.zero_le (c j))
          (Finset.mem_univ i)
      exact Finset.card_pos.mp (by rw [card_tokenSet c hc', hcM]; exact hM)
    let hd : B.Nonempty := by
      have hd' : ∀ i, d i ≤ M := by
        intro i
        rw [← hdM]
        exact Finset.single_le_sum (fun j _ => Nat.zero_le (d j))
          (Finset.mem_univ i)
      exact Finset.card_pos.mp (by rw [card_tokenSet d hd', hdM]; exact hM)
    M * (Finset.univ.filter fun π : Equiv.Perm (I × Fin M) =>
      tokenOutput c hc π ≠ tokenOutput d hd π).card ≤
      l1Count c d * Fintype.card (Equiv.Perm (I × Fin M)) := by
  classical
  dsimp only
  let A := tokenSet (M := M) c
  let B := tokenSet (M := M) d
  have hcbound : ∀ i, c i ≤ M := by
    intro i
    rw [← hcM]
    exact Finset.single_le_sum (fun j _ => Nat.zero_le (c j))
      (Finset.mem_univ i)
  have hdbound : ∀ i, d i ≤ M := by
    intro i
    rw [← hdM]
    exact Finset.single_le_sum (fun j _ => Nat.zero_le (d j))
      (Finset.mem_univ i)
  have hc : A.Nonempty :=
    Finset.card_pos.mp (by rw [card_tokenSet c hcbound, hcM]; exact hM)
  have hd : B.Nonempty :=
    Finset.card_pos.mp (by rw [card_tokenSet d hdbound, hdM]; exact hM)
  let good := (Finset.univ.filter fun π : Equiv.Perm (I × Fin M) =>
    tokenOutput c hc π = tokenOutput d hd π)
  let bad := (Finset.univ.filter fun π : Equiv.Perm (I × Fin M) =>
    tokenOutput c hc π ≠ tokenOutput d hd π)
  have hgood : good.card = agreeCount Prod.fst A B := by
    unfold good agreeCount
    simp only [Finset.card_eq_sum_ones, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro π _
    simp only [← token_agreement_event c d hc hd π]
    rfl
  have hpartition : good.card + bad.card =
      Fintype.card (Equiv.Perm (I × Fin M)) := by
    simpa only [good, bad, Finset.card_univ] using
      (Finset.card_filter_add_card_filter_not
        (s := (Finset.univ : Finset (Equiv.Perm (I × Fin M))))
        (p := fun π => tokenOutput c hc π = tokenOutput d hd π))
  have htv := token_agreement_tv c d hM hcM hdM
  rw [← hgood] at htv
  change M * bad.card ≤ l1Count c d *
    Fintype.card (Equiv.Perm (I × Fin M))
  by_cases hD : l1Count c d ≤ M
  · have he : (M - l1Count c d) + l1Count c d = M :=
      Nat.sub_add_cancel hD
    nlinarith [hpartition, htv]
  · have hge : M ≤ l1Count c d := Nat.le_of_not_ge hD
    nlinarith [hpartition, hge]

/-- A shared partition sample and a selected root in each part couple
    the empirical root-type laws at two vertices. -/
theorem empirical_part_l1_le_two_separation
    {Ω V I : Type*} [Fintype Ω] [Fintype I]
    (part : Ω → V → Finset V) (outcome : Ω → V → I)
    (hsame : ∀ ω v w, part ω v = part ω w →
      outcome ω v = outcome ω w)
    (v w : V) :
    l1Count (empiricalCount (fun ω => outcome ω v))
      (empiricalCount (fun ω => outcome ω w)) ≤
      2 * (Finset.univ.filter fun ω => part ω v ≠ part ω w).card := by
  have h := empirical_l1_le_two_mismatch
    (fun ω => outcome ω v) (fun ω => outcome ω w)
  have hsub : (Finset.univ.filter fun ω => outcome ω v ≠ outcome ω w) ⊆
      (Finset.univ.filter fun ω => part ω v ≠ part ω w) := by
    intro ω hω
    have hd := (Finset.mem_filter.mp hω).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun hp => hd (hsame ω v w hp)⟩
  exact h.trans (Nat.mul_le_mul_left 2 (Finset.card_le_card hsub))

/-- Finite Step 1 law-to-edge-cost bridge. A common private partition
    sample chooses one outcome per part. A common public token permutation
    then separates an edge in at most twice as many weighted realizations
    as the private partition did, after normalizing by the sample counts. -/
theorem weighted_public_disagreement_le_private_separation
    {Ω V I E : Type*}
    [Fintype Ω] [Nonempty Ω] [Fintype I] [DecidableEq I]
    [Fintype E]
    (src dst : E → V) (weight : E → ℕ)
    (part : Ω → V → Finset V) (outcome : Ω → V → I)
    (hsame : ∀ ω v w, part ω v = part ω w →
      outcome ω v = outcome ω w) :
    let M := Fintype.card Ω
    let c : V → I → ℕ := fun v i =>
      empiricalCount (fun ω => outcome ω v) i
    let hc : ∀ v, (tokenSet (M := M) (c v)).Nonempty := by
      intro v
      have hsum : (∑ i, c v i) = M := empiricalCount_total _
      have hbound : ∀ i, c v i ≤ M := by
        intro i
        rw [← hsum]
        exact Finset.single_le_sum (fun j _ => Nat.zero_le (c v j))
          (Finset.mem_univ i)
      have hcard := card_tokenSet (c v) hbound
      exact Finset.card_pos.mp (by rw [hcard, hsum]; exact Fintype.card_pos_iff.mpr inferInstance)
    let out : Equiv.Perm (I × Fin M) → V → I := fun π v =>
      tokenOutput (c v) (hc v) π
    M * (∑ π : Equiv.Perm (I × Fin M), ∑ e : E,
      if out π (src e) ≠ out π (dst e) then weight e else 0) ≤
      2 * Fintype.card (Equiv.Perm (I × Fin M)) *
        (∑ ω : Ω, ∑ e : E,
          if part ω (src e) ≠ part ω (dst e) then weight e else 0) := by
  classical
  dsimp only
  let M := Fintype.card Ω
  let c : V → I → ℕ := fun v i =>
    empiricalCount (fun ω => outcome ω v) i
  have hM : 0 < M := Fintype.card_pos_iff.mpr inferInstance
  have hcM (v : V) : (∑ i, c v i) = M := empiricalCount_total _
  have hc (v : V) : (tokenSet (M := M) (c v)).Nonempty := by
    have hbound : ∀ i, c v i ≤ M := by
      intro i
      rw [← hcM v]
      exact Finset.single_le_sum (fun j _ => Nat.zero_le (c v j))
        (Finset.mem_univ i)
    exact Finset.card_pos.mp (by rw [card_tokenSet (c v) hbound, hcM v]; exact hM)
  let out : Equiv.Perm (I × Fin M) → V → I := fun π v =>
    tokenOutput (c v) (hc v) π
  have hpair (e : E) :
      M * (Finset.univ.filter fun π : Equiv.Perm (I × Fin M) =>
        out π (src e) ≠ out π (dst e)).card ≤
      2 * (Finset.univ.filter fun ω : Ω =>
        part ω (src e) ≠ part ω (dst e)).card *
        Fintype.card (Equiv.Perm (I × Fin M)) := by
    have ht := token_disagreement_le_empirical_l1 M hM
      (c (src e)) (c (dst e)) (hcM (src e)) (hcM (dst e))
    have hp := empirical_part_l1_le_two_separation
      part outcome hsame (src e) (dst e)
    change M * (Finset.univ.filter fun π : Equiv.Perm (I × Fin M) =>
      out π (src e) ≠ out π (dst e)).card ≤
      l1Count (c (src e)) (c (dst e)) *
        Fintype.card (Equiv.Perm (I × Fin M)) at ht
    exact ht.trans (Nat.mul_le_mul_right _ hp)
  rw [Finset.sum_comm]
  conv_rhs =>
    rw [Finset.sum_comm]
  rw [Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro e _
  have hbad : (∑ π : Equiv.Perm (I × Fin M),
      if out π (src e) ≠ out π (dst e) then weight e else 0) =
      (Finset.univ.filter fun π : Equiv.Perm (I × Fin M) =>
        out π (src e) ≠ out π (dst e)).card * weight e := by
    simp [Finset.sum_ite]
  have hsep : (∑ ω : Ω,
      if part ω (src e) ≠ part ω (dst e) then weight e else 0) =
      (Finset.univ.filter fun ω : Ω =>
        part ω (src e) ≠ part ω (dst e)).card * weight e := by
    simp [Finset.sum_ite]
  rw [hbad, hsep]
  nlinarith [Nat.mul_le_mul_right (weight e) (hpair e)]

end ryo.Planar.TargetHistogram
end Unit1
section Unit2
-- ryo.FiniteDependencyVariance
namespace FiniteDependencyVariance

open scoped Classical BigOperators

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {Ω : Type*} [Fintype Ω]

def expect (w : Ω → ℝ) (f : Ω → ℝ) : ℝ :=
  ∑ ω, w ω * f ω

def covariance (w : Ω → ℝ) (X Y : Ω → ℝ) : ℝ :=
  expect w (fun ω => X ω * Y ω) - expect w X * expect w Y

def variance (w : Ω → ℝ) (X : Ω → ℝ) : ℝ :=
  expect w (fun ω => (X ω - expect w X) ^ 2)

private theorem expect_add (w : Ω → ℝ) (f g : Ω → ℝ) :
    expect w (fun ω => f ω + g ω) = expect w f + expect w g := by
  unfold expect
  simp_rw [mul_add]
  exact Finset.sum_add_distrib

private theorem expect_sub (w : Ω → ℝ) (f g : Ω → ℝ) :
    expect w (fun ω => f ω - g ω) = expect w f - expect w g := by
  unfold expect
  simp_rw [mul_sub]
  rw [Finset.sum_sub_distrib]

private theorem expect_const (w : Ω → ℝ) (hw : (∑ ω, w ω) = 1) (c : ℝ) :
    expect w (fun _ => c) = c := by
  unfold expect
  rw [← Finset.sum_mul]
  simp [hw]

private theorem expect_mul_const (w : Ω → ℝ) (f : Ω → ℝ) (c : ℝ) :
    expect w (fun ω => f ω * c) = expect w f * c := by
  unfold expect
  simp_rw [← mul_assoc]
  exact (Finset.sum_mul _ _ _).symm

omit [DecidableEq ι] in
private theorem expect_sum (w : Ω → ℝ) (X : ι → Ω → ℝ) :
    expect w (fun ω => ∑ i, X i ω) = ∑ i, expect w (X i) := by
  unfold expect
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]

omit [DecidableEq ι] in
private theorem expect_square_sum (w : Ω → ℝ) (X : ι → Ω → ℝ) :
    expect w (fun ω => (∑ i, X i ω) ^ 2) =
      ∑ i, ∑ j, expect w (fun ω => X i ω * X j ω) := by
  calc
    expect w (fun ω => (∑ i, X i ω) ^ 2) =
        expect w (fun ω => ∑ i, ∑ j, X i ω * X j ω) := by
          congr 1
          funext ω
          rw [pow_two, Finset.sum_mul_sum]
    _ = ∑ i, expect w (fun ω => ∑ j, X i ω * X j ω) :=
      expect_sum w (fun i ω => ∑ j, X i ω * X j ω)
    _ = ∑ i, ∑ j, expect w (fun ω => X i ω * X j ω) := by
      apply Finset.sum_congr rfl
      intro i _
      exact expect_sum w (fun j ω => X i ω * X j ω)

private theorem variance_eq (w : Ω → ℝ) (hw : (∑ ω, w ω) = 1)
    (f : Ω → ℝ) :
    variance w f = expect w (fun ω => (f ω) ^ 2) - (expect w f) ^ 2 := by
  unfold variance
  have hpoint (ω : Ω) : (f ω - expect w f) ^ 2 =
      f ω ^ 2 - (2 * expect w f) * f ω + (expect w f) ^ 2 := by ring
  simp_rw [hpoint]
  rw [expect_add, expect_sub]
  have hmul : expect w (fun ω => (2 * expect w f) * f ω) =
      (2 * expect w f) * expect w f := by
    simpa only [mul_comm] using expect_mul_const w f (2 * expect w f)
  rw [hmul, expect_const w hw]
  ring

omit [DecidableEq ι] in
/-- Finite variance equals the sum of all ordered covariances. -/
theorem variance_sum_covariance (w : Ω → ℝ)
    (hw : (∑ ω, w ω) = 1) (X : ι → Ω → ℝ) :
    variance w (fun ω => ∑ i, X i ω) =
      ∑ i, ∑ j, covariance w (X i) (X j) := by
  rw [variance_eq w hw, expect_square_sum, expect_sum]
  unfold covariance
  rw [pow_two, Finset.sum_mul_sum]
  simp_rw [← Finset.sum_sub_distrib]

omit [DecidableEq ι] in
/-- At most `B` potentially nonzero covariance terms per row. -/
theorem covariance_array_bound (C : ι → ι → ℝ)
    (N : ι → Finset ι) (B : ℕ)
    (hcard : ∀ i, (N i).card ≤ B)
    (hzero : ∀ i j, j ∉ N i → C i j = 0)
    (hle : ∀ i j, C i j ≤ 1) :
    (∑ i, ∑ j, C i j) ≤ (Fintype.card ι : ℝ) * B := by
  have hrow (i : ι) : (∑ j, C i j) ≤ (B : ℝ) := by
    calc
      (∑ j, C i j) = ∑ j ∈ N i, C i j := by
        symm
        apply Finset.sum_subset (Finset.subset_univ _)
        intro j _ hj
        exact hzero i j hj
      _ ≤ ∑ j ∈ N i, (1 : ℝ) := by
        apply Finset.sum_le_sum
        intro j _
        exact hle i j
      _ = (N i).card := by simp
      _ ≤ B := by exact_mod_cast hcard i
  calc
    (∑ i, ∑ j, C i j) ≤ ∑ _i : ι, (B : ℝ) := by
      apply Finset.sum_le_sum
      intro i _
      exact hrow i
    _ = (Fintype.card ι : ℝ) * B := by simp

private theorem expect_nonneg (w : Ω → ℝ) (hw0 : ∀ ω, 0 ≤ w ω)
    (f : Ω → ℝ) (hf : ∀ ω, 0 ≤ f ω) : 0 ≤ expect w f := by
  unfold expect
  apply Finset.sum_nonneg
  intro ω _
  exact mul_nonneg (hw0 ω) (hf ω)

private theorem expect_le_one (w : Ω → ℝ)
    (hw0 : ∀ ω, 0 ≤ w ω) (hw1 : (∑ ω, w ω) = 1)
    (f : Ω → ℝ) (hf : ∀ ω, f ω ≤ 1) : expect w f ≤ 1 := by
  calc
    expect w f ≤ ∑ ω, w ω * (1 : ℝ) := by
      unfold expect
      apply Finset.sum_le_sum
      intro ω _
      exact mul_le_mul_of_nonneg_left (hf ω) (hw0 ω)
    _ = 1 := by simpa using hw1

private theorem covariance_le_one (w : Ω → ℝ)
    (hw0 : ∀ ω, 0 ≤ w ω) (hw1 : (∑ ω, w ω) = 1)
    (X Y : Ω → ℝ)
    (hX : ∀ ω, 0 ≤ X ω ∧ X ω ≤ 1)
    (hY : ∀ ω, 0 ≤ Y ω ∧ Y ω ≤ 1) :
    covariance w X Y ≤ 1 := by
  have hxy : expect w (fun ω => X ω * Y ω) ≤ 1 := by
    apply expect_le_one w hw0 hw1
    intro ω
    calc
      X ω * Y ω ≤ 1 * Y ω := mul_le_mul_of_nonneg_right (hX ω).2 (hY ω).1
      _ = Y ω := one_mul _
      _ ≤ 1 := (hY ω).2
  have hx : 0 ≤ expect w X := expect_nonneg w hw0 X (fun ω => (hX ω).1)
  have hy : 0 ≤ expect w Y := expect_nonneg w hw0 Y (fun ω => (hY ω).1)
  unfold covariance
  nlinarith [mul_nonneg hx hy]

omit [DecidableEq ι] in
/-- Finite dependency-neighborhood variance bound for `[0,1]` variables. -/
theorem variance_sum_le_card_mul (w : Ω → ℝ)
    (hw0 : ∀ ω, 0 ≤ w ω) (hw1 : (∑ ω, w ω) = 1)
    (X : ι → Ω → ℝ) (hX : ∀ i ω, 0 ≤ X i ω ∧ X i ω ≤ 1)
    (N : ι → Finset ι) (B : ℕ)
    (hcard : ∀ i, (N i).card ≤ B)
    (hind : ∀ i j, j ∉ N i →
      expect w (fun ω => X i ω * X j ω) = expect w (X i) * expect w (X j)) :
    variance w (fun ω => ∑ i, X i ω) ≤ (Fintype.card ι : ℝ) * B := by
  rw [variance_sum_covariance w hw1 X]
  apply covariance_array_bound (fun i j => covariance w (X i) (X j)) N B hcard
  · intro i j hij
    unfold covariance
    rw [hind i j hij]
    ring
  · intro i j
    exact covariance_le_one w hw0 hw1 (X i) (X j) (hX i) (hX j)

end FiniteDependencyVariance
end Unit2
section Unit3
-- ryo.TargetFiniteHistogramVariance
open Finset
open scoped Classical BigOperators
namespace ryo.Planar.TargetHistogram
open FiniteDependencyVariance

/-- Weighted finite Cauchy-Schwarz converts variance to mean absolute
    deviation, with no independence assumptions. -/
theorem expect_abs_centered_le_sqrt_variance
    {Ω : Type*} [Fintype Ω]
    (w : Ω → ℝ) (hw0 : ∀ ω, 0 ≤ w ω)
    (hw1 : (∑ ω, w ω) = 1) (X : Ω → ℝ) :
    FiniteDependencyVariance.expect w (fun ω => |X ω - FiniteDependencyVariance.expect w X|) ≤
      Real.sqrt (variance w X) := by
  let Z : Ω → ℝ := fun ω => X ω - FiniteDependencyVariance.expect w X
  have hv : 0 ≤ variance w X := by
    unfold variance FiniteDependencyVariance.expect
    apply Finset.sum_nonneg
    intro ω _
    exact mul_nonneg (hw0 ω) (sq_nonneg _)
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq
    (s := (Finset.univ : Finset Ω))
    (fun ω => Real.sqrt (w ω))
    (fun ω => Real.sqrt (w ω) * |Z ω|)
  have hleft : (∑ ω, Real.sqrt (w ω) *
      (Real.sqrt (w ω) * |Z ω|)) =
      FiniteDependencyVariance.expect w (fun ω => |Z ω|) := by
    unfold FiniteDependencyVariance.expect
    apply Finset.sum_congr rfl
    intro ω _
    rw [← mul_assoc]
    rw [← pow_two, Real.sq_sqrt (hw0 ω)]
  have hweight : (∑ ω, Real.sqrt (w ω) ^ 2) = 1 := by
    simp_rw [Real.sq_sqrt (hw0 _)]
    exact hw1
  have hright : (∑ ω, (Real.sqrt (w ω) * |Z ω|) ^ 2) =
      variance w X := by
    unfold variance FiniteDependencyVariance.expect
    apply Finset.sum_congr rfl
    intro ω _
    rw [mul_pow, Real.sq_sqrt (hw0 ω), sq_abs]
    rfl
  rw [hleft, hweight, hright, one_mul] at hcs
  have ha : 0 ≤ FiniteDependencyVariance.expect w (fun ω => |X ω - FiniteDependencyVariance.expect w X|) := by
    unfold FiniteDependencyVariance.expect
    apply Finset.sum_nonneg
    intro ω _
    exact mul_nonneg (hw0 ω) (abs_nonneg _)
  have hs := Real.sq_sqrt hv
  nlinarith [Real.sqrt_nonneg (variance w X)]

/-- Step 3's finite bounded-dependency histogram inequality: every type
    has at most `B` covariance partners per vertex, so the expected L1
    fluctuation of all unweighted type counts is at most the number of
    types times `√(number of vertices · B)`. -/
theorem expected_histogram_l1_le
    {V Ω TypeId : Type*}
    [Fintype V] [DecidableEq V] [Fintype Ω] [Fintype TypeId]
    (w : Ω → ℝ) (hw0 : ∀ ω, 0 ≤ w ω)
    (hw1 : (∑ ω, w ω) = 1)
    (X : TypeId → V → Ω → ℝ)
    (hX : ∀ t v ω, 0 ≤ X t v ω ∧ X t v ω ≤ 1)
    (N : V → Finset V) (B : ℕ)
    (hcard : ∀ v, (N v).card ≤ B)
    (hind : ∀ t v v', v' ∉ N v →
      FiniteDependencyVariance.expect w (fun ω => X t v ω * X t v' ω) =
        FiniteDependencyVariance.expect w (X t v) *
          FiniteDependencyVariance.expect w (X t v')) :
    FiniteDependencyVariance.expect w
      (fun ω => ∑ t : TypeId,
        |(∑ v : V, X t v ω) -
          FiniteDependencyVariance.expect w (fun ω' => ∑ v : V, X t v ω')|) ≤
      (Fintype.card TypeId : ℝ) *
        Real.sqrt ((Fintype.card V : ℝ) * B) := by
  let count : TypeId → Ω → ℝ := fun t ω => ∑ v : V, X t v ω
  have hvar (t : TypeId) :
      variance w (count t) ≤ (Fintype.card V : ℝ) * B :=
    variance_sum_le_card_mul w hw0 hw1 (X t) (hX t)
      N B hcard (hind t)
  have htype (t : TypeId) :
      FiniteDependencyVariance.expect w
        (fun ω => |count t ω - FiniteDependencyVariance.expect w (count t)|) ≤
        Real.sqrt ((Fintype.card V : ℝ) * B) :=
    (expect_abs_centered_le_sqrt_variance w hw0 hw1 (count t)).trans
      (Real.sqrt_le_sqrt (hvar t))
  have hswap :
      FiniteDependencyVariance.expect w
        (fun ω => ∑ t : TypeId,
          |count t ω - FiniteDependencyVariance.expect w (count t)|) =
      ∑ t : TypeId, FiniteDependencyVariance.expect w
        (fun ω => |count t ω - FiniteDependencyVariance.expect w (count t)|) := by
    unfold FiniteDependencyVariance.expect
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
  change FiniteDependencyVariance.expect w
      (fun ω => ∑ t : TypeId,
        |count t ω - FiniteDependencyVariance.expect w (count t)|) ≤ _
  rw [hswap]
  calc
    _ ≤ ∑ _t : TypeId, Real.sqrt ((Fintype.card V : ℝ) * B) := by
      apply Finset.sum_le_sum
      intro t _
      exact htype t
    _ = (Fintype.card TypeId : ℝ) *
        Real.sqrt ((Fintype.card V : ℝ) * B) := by simp

end ryo.Planar.TargetHistogram
end Unit3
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
section Unit5
-- ryo.TargetLocalWalk
open SimpleGraph
namespace ryo.Planar.TargetChoice

private theorem walk_map_of_local_edges
    {n r : ℕ} (A B : SimpleGraph (Fin n))
    (σ : Equiv.Perm (Fin n)) (root : Fin n)
    (hstep : ∀ a b,
      ryo.StableTargets.within A r root a →
      A.Adj a b → B.Adj (σ a) (σ b))
    {a b : Fin n} (p : A.Walk a b) (k : ℕ)
    (hprefix : ryo.StableTargets.within A k root a)
    (hbudget : k + p.length ≤ r) :
    ∃ q : B.Walk (σ a) (σ b), q.length = p.length := by
  induction p generalizing k with
  | nil => exact ⟨.nil, rfl⟩
  | @cons a b c hab p ih =>
      have hk : k ≤ r := by simpa using le_trans (Nat.le_add_right k _) hbudget
      have hroot : ryo.StableTargets.within A r root a :=
        ryo.StableTargets.within_mono hprefix hk
      have hnext : ryo.StableTargets.within A (k + 1) root b :=
        ryo.StableTargets.within_add hprefix
          (ryo.StableTargets.within_adj hab)
      have hbudget' : (k + 1) + p.length ≤ r := by
        simpa [SimpleGraph.Walk.length_cons, Nat.add_assoc, Nat.add_comm,
          Nat.add_left_comm] using hbudget
      obtain ⟨q, hq⟩ := ih (k + 1) hnext hbudget'
      exact ⟨.cons (hstep a b hroot hab) q, by simp [hq]⟩

/-- Bounded walks transport when the graphs agree only on edges leaving
    either radius-r ball. No global graph isomorphism is assumed. -/
theorem within_equiv_of_local_edges
    {n r : ℕ} (A B : SimpleGraph (Fin n))
    (σ : Equiv.Perm (Fin n)) (root z : Fin n)
    (hedges : ∀ a b,
      (ryo.StableTargets.within A r root a ∨
       ryo.StableTargets.within B r (σ root) (σ a)) →
      (B.Adj (σ a) (σ b) ↔ A.Adj a b)) :
    ryo.StableTargets.within A r root z ↔
      ryo.StableTargets.within B r (σ root) (σ z) := by
  constructor
  · rintro ⟨p, hp⟩
    have hstep : ∀ a b,
        ryo.StableTargets.within A r root a →
        A.Adj a b → B.Adj (σ a) (σ b) := by
      intro a b ha hab
      exact (hedges a b (Or.inl ha)).2 hab
    let q := walk_map_of_local_edges A B σ root hstep p 0
      (ryo.StableTargets.within_refl A root) (by simpa using hp)
    obtain ⟨q, hq⟩ := q
    exact ⟨q, by rw [hq]; exact hp⟩
  · rintro ⟨p, hp⟩
    have hstep : ∀ a b,
        ryo.StableTargets.within B r (σ root) a →
        B.Adj a b → A.Adj (σ.symm a) (σ.symm b) := by
      intro a b ha hab
      have h := hedges (σ.symm a) (σ.symm b)
        (Or.inr (by simpa using ha))
      exact h.mp (by simpa using hab)
    let q := walk_map_of_local_edges B A σ.symm (σ root) hstep p 0
      (ryo.StableTargets.within_refl B (σ root)) (by simpa using hp)
    obtain ⟨q, hq⟩ := q
    have h : ryo.StableTargets.within A r
        (σ.symm (σ root)) (σ.symm (σ z)) :=
      ⟨q, by rw [hq]; exact hp⟩
    simpa using h

/-- A rooted isomorphism of the induced radius-(r+1) balls preserves all
    radius-r walks. It also supplies the edge premise of
    `within_equiv_of_local_edges` on either radius-r ball. -/
theorem local_edges_of_nearRoot_ball
    {n r : ℕ} (A B : SimpleGraph (Fin n))
    (σ : Equiv.Perm (Fin n)) (root : Fin n)
    (hball : ∀ a,
      ryo.StableTargets.within A (r + 1) root a ↔
      ryo.StableTargets.within B (r + 1) (σ root) (σ a))
    (hadj : ∀ a b,
      ryo.StableTargets.within A (r + 1) root a →
      ryo.StableTargets.within A (r + 1) root b →
      (B.Adj (σ a) (σ b) ↔ A.Adj a b)) :
    (∀ a b,
      (ryo.StableTargets.within A r root a ∨
       ryo.StableTargets.within B r (σ root) (σ a)) →
      (B.Adj (σ a) (σ b) ↔ A.Adj a b)) ∧
    (∀ z, ryo.StableTargets.within A r root z ↔
      ryo.StableTargets.within B r (σ root) (σ z)) := by
  have hforward : ∀ a b,
      ryo.StableTargets.within A r root a →
      A.Adj a b → B.Adj (σ a) (σ b) := by
    intro a b ha hab
    have ha' := ryo.StableTargets.within_mono ha (by omega : r ≤ r + 1)
    have hb' := ryo.StableTargets.within_add ha
      (ryo.StableTargets.within_adj hab)
    exact (hadj a b ha' hb').2 hab
  have hbackward : ∀ a b,
      ryo.StableTargets.within B r (σ root) a →
      B.Adj a b → A.Adj (σ.symm a) (σ.symm b) := by
    intro a b ha hab
    have ha' : ryo.StableTargets.within B (r+1) (σ root) a :=
      ryo.StableTargets.within_mono ha (by omega)
    have hb' : ryo.StableTargets.within B (r+1) (σ root) b :=
      ryo.StableTargets.within_add ha
        (ryo.StableTargets.within_adj hab)
    have haA : ryo.StableTargets.within A (r+1) root (σ.symm a) :=
      (hball (σ.symm a)).2 (by simpa using ha')
    have hbA : ryo.StableTargets.within A (r+1) root (σ.symm b) :=
      (hball (σ.symm b)).2 (by simpa using hb')
    exact (hadj (σ.symm a) (σ.symm b) haA hbA).1 (by simpa using hab)
  have hreach (z : Fin n) :
      ryo.StableTargets.within A r root z ↔
      ryo.StableTargets.within B r (σ root) (σ z) := by
    constructor
    · rintro ⟨p, hp⟩
      obtain ⟨q, hq⟩ := walk_map_of_local_edges A B σ root hforward
        p 0 (ryo.StableTargets.within_refl A root) (by simpa using hp)
      exact ⟨q, by rw [hq]; exact hp⟩
    · rintro ⟨p, hp⟩
      obtain ⟨q, hq⟩ := walk_map_of_local_edges B A σ.symm (σ root)
        hbackward p 0 (ryo.StableTargets.within_refl B (σ root))
        (by simpa using hp)
      have h : ryo.StableTargets.within A r
          (σ.symm (σ root)) (σ.symm (σ z)) :=
        ⟨q, by rw [hq]; exact hp⟩
      simpa using h
  have hedges : ∀ a b,
      (ryo.StableTargets.within A r root a ∨
       ryo.StableTargets.within B r (σ root) (σ a)) →
      (B.Adj (σ a) (σ b) ↔ A.Adj a b) := by
    intro a b hs
    have haA : ryo.StableTargets.within A r root a :=
      hs.elim id (hreach a).2
    have haB : ryo.StableTargets.within B r (σ root) (σ a) :=
      (hreach a).1 haA
    have haAB : ryo.StableTargets.within A (r+1) root a :=
      ryo.StableTargets.within_mono haA (by omega)
    constructor
    · intro hab
      have hbB : ryo.StableTargets.within B (r+1) (σ root) (σ b) :=
        ryo.StableTargets.within_add haB
          (ryo.StableTargets.within_adj hab)
      exact (hadj a b haAB ((hball b).2 hbB)).1 hab
    · intro hab
      have hbA : ryo.StableTargets.within A (r+1) root b :=
        ryo.StableTargets.within_add haA
          (ryo.StableTargets.within_adj hab)
      exact (hadj a b haAB hbA).2 hab
  exact ⟨hedges, fun z => within_equiv_of_local_edges A B σ root z hedges⟩

end ryo.Planar.TargetChoice
end Unit5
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
section Unit7
-- ryo.TargetOfficialLocalWalk
open SimpleGraph
namespace ryo.Planar.TargetChoice

private theorem official_adj_iff {n : ℕ} (g : AtlasA.Graph n)
    (hg : AtlasA.simple g) (u v : Fin n) :
    (ryo.PlaneDrawingBridge.graph g).Adj u v ↔ g u v = true := by
  rw [ryo.PlaneDrawingBridge.graph, SimpleGraph.fromRel_adj]
  constructor
  · rintro ⟨_, h | h⟩
    · exact h
    · simpa [hg.2 u v] using h
  · intro h
    refine ⟨?_, Or.inl h⟩
    intro huv
    subst v
    simp [hg.1 u] at h

private theorem official_list_to_walk {n : ℕ} (g : AtlasA.Graph n)
    (hg : AtlasA.simple g) (s t : Fin n) (vs : List (Fin n))
    (h : AtlasA.walk g s t vs) :
    ∃ p : (ryo.PlaneDrawingBridge.graph g).Walk s t,
      p.length = vs.length := by
  induction vs generalizing s with
  | nil =>
      have hst : s = t := by simpa [AtlasA.walk] using h.1
      subst t
      exact ⟨.nil, rfl⟩
  | cons a rest ih =>
      have hsa : g s a = true := (List.isChain_cons_cons.mp h.2).1
      have htail : AtlasA.walk g a t rest := by
        exact ⟨by simpa only [List.getLast?_cons_cons] using h.1,
          (List.isChain_cons_cons.mp h.2).2⟩
      obtain ⟨p, hp⟩ := ih a htail
      exact ⟨.cons ((official_adj_iff g hg s a).2 hsa) p, by simp [hp]⟩

private theorem simple_walk_to_official {n : ℕ} (g : AtlasA.Graph n)
    (hg : AtlasA.simple g) {s t : Fin n}
    (p : (ryo.PlaneDrawingBridge.graph g).Walk s t) :
    ∃ vs : List (Fin n), AtlasA.walk g s t vs ∧ vs.length = p.length := by
  induction p with
  | nil =>
      exact ⟨[], by simp [AtlasA.walk], rfl⟩
  | @cons s a t h p ih =>
      obtain ⟨vs, hv, hl⟩ := ih
      refine ⟨a :: vs, ?_, by simp [hl]⟩
      constructor
      · simpa only [List.getLast?_cons_cons] using hv.1
      · exact List.isChain_cons_cons.mpr
          ⟨(official_adj_iff g hg s a).1 h, hv.2⟩

theorem official_inBall_iff_simple_within {n : ℕ} (g : AtlasA.Graph n)
    (hg : AtlasA.simple g) (r : ℕ) (s t : Fin n) :
    TCS500.Full.D.inBall g r s t ↔
      ryo.StableTargets.within (ryo.PlaneDrawingBridge.graph g) r s t := by
  constructor
  · rintro ⟨vs, hv, hr⟩
    obtain ⟨p, hp⟩ := official_list_to_walk g hg s t vs hv
    exact ⟨p, hp ▸ hr⟩
  · rintro ⟨p, hp⟩
    obtain ⟨vs, hv, hl⟩ := simple_walk_to_official g hg p
    exact ⟨vs, hv, hl ▸ hp⟩

end ryo.Planar.TargetChoice
end Unit7
section Unit8
-- ryo.TargetMultiplicityCrossing
open Finset
open scoped Classical BigOperators
namespace ryo.Planar.TargetHistogram

/-- At increasing radii, a rooted type can only lose copies. Once its
    multiplicity crosses a threshold, it cannot cross again. -/
theorem threshold_crossing_unique
    (J M : ℕ) (f : ℕ → ℕ)
    (hmono : ∀ a b, a ≤ b → f b ≤ f a)
    {i j : Fin J}
    (hi : M < f i.val ∧ f (i.val + 1) ≤ M)
    (hj : M < f j.val ∧ f (j.val + 1) ≤ M) :
    i = j := by
  apply Fin.ext
  rcases lt_trichotomy i.val j.val with h | h | h
  · have hle : i.val + 1 ≤ j.val := by omega
    have hfj := hmono (i.val + 1) j.val hle
    omega
  · exact h
  · have hle : j.val + 1 ≤ i.val := by omega
    have hfi := hmono (j.val + 1) i.val hle
    omega

theorem card_threshold_crossings_le_one
    (J M : ℕ) (f : ℕ → ℕ)
    (hmono : ∀ a b, a ≤ b → f b ≤ f a) :
    (Finset.univ.filter fun j : Fin J =>
      M < f j.val ∧ f (j.val + 1) ≤ M).card ≤ 1 := by
  apply Finset.card_le_one.mpr
  intro i hi j hj
  exact threshold_crossing_unique J M f hmono
    (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hj).2

/-- For any nonnegative vertex weights, a uniform public radius charges
    all threshold-crossing vertices at most one full mass in total. -/
theorem weighted_threshold_crossing_sum_le
    {V : Type*} [Fintype V]
    (J M : ℕ) (f : V → ℕ → ℕ)
    (hmono : ∀ v a b, a ≤ b → f v b ≤ f v a)
    (c : V → ℝ) (hc : ∀ v, 0 ≤ c v) :
    (∑ j : Fin J, ∑ v : V,
      if M < f v j.val ∧ f v (j.val + 1) ≤ M then c v else 0) ≤
      ∑ v : V, c v := by
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro v _
  have hcard := card_threshold_crossings_le_one J M (f v) (hmono v)
  calc
    (∑ j : Fin J,
      if M < f v j.val ∧ f v (j.val + 1) ≤ M then c v else 0) =
        ((Finset.univ.filter fun j : Fin J =>
          M < f v j.val ∧ f v (j.val + 1) ≤ M).card : ℝ) * c v := by
          rw [Finset.sum_ite]
          simp
    _ ≤ (1 : ℝ) * c v := by
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (hc v)
    _ = c v := one_mul _

end ryo.Planar.TargetHistogram
end Unit8
section Unit9
-- ryo.TargetClassDeviation433
namespace ryo.Planar.TargetHistogram
open scoped Classical
open FiniteDependencyVariance
noncomputable section

variable {Ω I T V : Type*} [Fintype Ω] [Fintype I] [Fintype T] [Fintype V]

def deviation (w : Ω → ℝ) (Y : Ω → I → ℝ) :=
  FiniteDependencyVariance.expect w (fun ω =>
    ∑ i, |Y ω i - FiniteDependencyVariance.expect w (fun η => Y η i)|)

theorem push_deviation (w : Ω → ℝ) (hw : ∀ ω, 0 ≤ w ω)
    (Y : Ω → T → ℝ) (A : T → I → ℝ) (c : ℝ)
    (ha : ∀ t i, 0 ≤ A t i) (hc : ∀ t, (∑ i, A t i) ≤ c) :
    deviation w (fun ω i => ∑ t, Y ω t * A t i) ≤ c * deviation w Y := by
  have mean (i : I) :
      FiniteDependencyVariance.expect w (fun ω => ∑ t, Y ω t * A t i) =
        ∑ t, FiniteDependencyVariance.expect w (fun ω => Y ω t) * A t i := by
    unfold FiniteDependencyVariance.expect
    simp_rw [Finset.mul_sum,Finset.sum_mul,mul_assoc]
    rw [Finset.sum_comm]
  unfold deviation
  unfold FiniteDependencyVariance.expect at *
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro ω _
  rw [mul_left_comm c]
  apply mul_le_mul_of_nonneg_left _ (hw ω)
  simp_rw [mean,← Finset.sum_sub_distrib, ← sub_mul]
  refine (Finset.sum_le_sum (fun i _ => Finset.abs_sum_le_sum_abs _ _)).trans ?_
  rw [Finset.sum_comm,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro t _
  simp_rw [abs_mul,abs_of_nonneg (ha t _)]
  rw [← Finset.mul_sum,mul_comm c]
  exact mul_le_mul_of_nonneg_left (hc t) (abs_nonneg _)

def hit (X : V → Ω → T) (t : T) (v : V) (ω : Ω) : ℝ :=
  if X v ω = t then 1 else 0

theorem class_deviation (w : Ω → ℝ) (hw : ∀ ω, 0 ≤ w ω) (hw1 : ∑ ω, w ω = 1)
    (X : V → Ω → T) (A : T → I → ℝ) (c : ℝ) (hc : 0 ≤ c)
    (ha : ∀ t i, 0 ≤ A t i) (hm : ∀ t, (∑ i, A t i) ≤ c)
    (N : V → Finset V) (B : ℕ) (hb : ∀ v, (N v).card ≤ B)
    (hind : ∀ t v v', v' ∉ N v →
      FiniteDependencyVariance.expect w (fun ω => hit X t v ω * hit X t v' ω) =
        FiniteDependencyVariance.expect w (hit X t v) * FiniteDependencyVariance.expect w (hit X t v')) :
    deviation w (fun ω i => ∑ v, A (X v ω) i) ≤
      c * (Fintype.card T * Real.sqrt (Fintype.card V * (B : ℝ))) := by
  let Y := fun ω t => ∑ v, hit X t v ω
  have eq : (fun ω i => ∑ v, A (X v ω) i) = (fun ω i => ∑ t, Y ω t * A t i) := by
    funext ω i
    simp only [Y,Finset.sum_mul]
    rw [Finset.sum_comm]
    simp [hit]
  rw [eq]
  refine (push_deviation w hw Y A c ha hm).trans (mul_le_mul_of_nonneg_left ?_ hc)
  exact expected_histogram_l1_le w hw hw1 (hit X)
    (by intro t v ω; unfold hit; split <;> simp) N B hb hind

theorem deviation_sum (w : Ω → ℝ) (hw : ∀ ω, 0 ≤ w ω) (Y : T → Ω → I → ℝ) :
    deviation w (fun ω i => ∑ t, Y t ω i) ≤ ∑ t, deviation w (Y t) := by
  have mean (i : I) :
      (∑ ω, w ω * ∑ t, Y t ω i) = ∑ t, ∑ ω, w ω * Y t ω i := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
  unfold deviation FiniteDependencyVariance.expect
  rw [Finset.sum_comm (s := (Finset.univ : Finset T))]
  apply Finset.sum_le_sum
  intro ω _
  rw [← Finset.mul_sum]
  apply mul_le_mul_of_nonneg_left _ (hw ω)
  simp_rw [mean,← Finset.sum_sub_distrib]
  rw [Finset.sum_comm (s := (Finset.univ : Finset T))]
  exact Finset.sum_le_sum fun i _ => Finset.abs_sum_le_sum_abs _ _

theorem deviation_crude (w : Ω → ℝ) (hw : ∀ ω, 0 ≤ w ω) (hw1 : ∑ ω, w ω = 1)
    (Y : Ω → I → ℝ) (c : ℝ) (hy : ∀ ω i, 0 ≤ Y ω i) (hm : ∀ ω, (∑ i, Y ω i) ≤ c) :
    deviation w Y ≤ 2 * c := by
  have h (Z : Ω → ℝ) (a : ℝ) (hz : ∀ ω, Z ω ≤ a) : (∑ ω, w ω * Z ω) ≤ a := by
    calc
      _ ≤ ∑ ω, w ω * a := Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (hz ω) (hw ω)
      _ = a := by rw [← Finset.sum_mul,hw1,one_mul]
  unfold deviation FiniteDependencyVariance.expect
  apply h
  intro ω
  rw [two_mul]
  have hmean : (∑ i, ∑ η, w η * Y η i) ≤ c := by
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum]
    exact h _ _ hm
  refine le_trans ?_ (add_le_add (hm ω) hmean)
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  have hn : 0 ≤ ∑ η, w η * Y η i := Finset.sum_nonneg fun η _ => mul_nonneg (hw η) (hy η i)
  exact (abs_sub _ _).trans_eq (by rw [abs_of_nonneg (hy ω i), abs_of_nonneg hn])

theorem deviation_fixed (w : Ω → ℝ) (hw1 : ∑ ω, w ω = 1) (Y : I → ℝ) :
    deviation w (fun _ => Y) = 0 := by
  simp [deviation,FiniteDependencyVariance.expect,← Finset.sum_mul,hw1]

theorem class_rate {P l B M : ℕ} {ε : ℝ} (he : 0 ≤ ε)
    (ht : (P : ℝ)^2 * B ≤ ε^2 * M) (hl : M ≤ l) :
    (P : ℝ) * Real.sqrt ((l : ℝ) * B) ≤ ε * l := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, Real.sq_sqrt (by positivity),mul_pow]
  have h := ht.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hl) (sq_nonneg ε))
  linarith only [mul_le_mul_of_nonneg_right h (Nat.cast_nonneg (α := ℝ) l)]

/-- A class is fixed or comes from a repeated coarser type. The price of
a small class is charged only when the multiplicity passes the threshold. -/
theorem class_charge (w : Ω → ℝ) (hw : ∀ ω, 0 ≤ w ω) (hw1 : ∑ ω, w ω = 1)
    (X : V → Ω → T) (A : T → I → ℝ) (c : ℝ) (hc : 0 ≤ c)
    (ha : ∀ t i, 0 ≤ A t i) (hm : ∀ t, (∑ i, A t i) ≤ c)
    (N : V → Finset V) (B M : ℕ) (hb : ∀ v, (N v).card ≤ B)
    (hind : ∀ t v v', v' ∉ N v →
      FiniteDependencyVariance.expect w (fun ω => hit X t v ω * hit X t v' ω) =
        FiniteDependencyVariance.expect w (hit X t v) * FiniteDependencyVariance.expect w (hit X t v'))
    (ε : ℝ) (he : 0 ≤ ε) (ht : (Fintype.card T : ℝ)^2 * B ≤ ε^2 * M)
    (f : V → ℕ) (hfix : (∃ Z : I → ℝ, ∀ ω i, (∑ v, A (X v ω) i) = Z i) ∨
      (∀ v, M < f v)) :
    deviation w (fun ω i => ∑ v, A (X v ω) i) ≤
      ∑ v, (ε*c + if M < f v ∧ Fintype.card V ≤ M then 2*c else 0) := by
  rcases hfix with ⟨Z,hZ⟩|hrep
  · have eq : (fun ω i => ∑ v, A (X v ω) i) = fun _ => Z := funext fun ω => funext (hZ ω)
    rw [eq,deviation_fixed w hw1]
    exact Finset.sum_nonneg fun v _ => add_nonneg (mul_nonneg he hc) (by split <;> positivity)
  by_cases h : Fintype.card V ≤ M
  · have hy (ω : Ω) : (∑ i, ∑ v, A (X v ω) i) ≤ (Fintype.card V : ℝ)*c := by
      rw [Finset.sum_comm]
      simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using
        (Finset.sum_le_sum (s := Finset.univ) (fun v _ => hm (X v ω)))
    refine (deviation_crude w hw hw1 _ _ (fun ω i =>
      Finset.sum_nonneg (fun v _ => ha (X v ω) i)) hy).trans ?_
    simp only [hrep,h,and_self,if_true,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) (Fintype.card V)) (mul_nonneg he hc)]
  · refine (class_deviation w hw hw1 X A c hc ha hm N B hb hind).trans ?_
    simp only [h,and_false,if_false,add_zero,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    exact (mul_le_mul_of_nonneg_left (class_rate he ht (le_of_not_ge h)) hc).trans_eq (by ring)

end
end ryo.Planar.TargetHistogram
end Unit9
section Unit10
-- ryo.TargetScaleDeviation433
namespace ryo.Planar.TargetHistogram
open scoped Classical
noncomputable section

variable {Ω I T V C : Type*} [Fintype Ω] [Fintype I] [Fintype T] [Fintype V] [Fintype C]

theorem fiber_sum (g : V → C) (F : V → ℝ) :
    (∑ v, F v) = ∑ a, ∑ v : {v // g v = a}, F v.val := by
  let L := fun z : Σ a, {v // g v = a} => F z.2.val
  exact ((Fintype.sum_equiv (Equiv.sigmaFiberEquiv g) L F (fun _ => rfl)).symm).trans
    (Fintype.sum_sigma L)

theorem grouped_deviation (w : Ω → ℝ) (hw : ∀ ω, 0 ≤ w ω) (hw1 : ∑ ω, w ω = 1)
    (g : V → C) (X : V → Ω → T) (A : C → T → I → ℝ) (c : C → ℝ) (hc : ∀ a, 0 ≤ c a)
    (ha : ∀ a t i, 0 ≤ A a t i) (hm : ∀ a t, (∑ i, A a t i) ≤ c a)
    (N : ∀ a, {v // g v = a} → Finset {v // g v = a}) (B M : ℕ)
    (hb : ∀ a v, (N a v).card ≤ B)
    (hind : ∀ a t v v', v' ∉ N a v →
      FiniteDependencyVariance.expect w (fun ω => hit X t v.val ω * hit X t v'.val ω) =
        FiniteDependencyVariance.expect w (hit X t v.val) * FiniteDependencyVariance.expect w (hit X t v'.val))
    (ε : ℝ) (he : 0 ≤ ε) (ht : (Fintype.card T : ℝ)^2 * B ≤ ε^2 * M)
    (f : V → ℕ) (hfix : ∀ a, (∃ Z : I → ℝ, ∀ ω i, (∑ v : {v // g v = a}, A a (X v.val ω) i) = Z i) ∨
      (∀ v, g v = a → M < f v)) :
    deviation w (fun ω i => ∑ v, A (g v) (X v ω) i) ≤
      ∑ v, (ε*c (g v) + if M < f v ∧ Fintype.card {z // g z = g v} ≤ M then 2*c (g v) else 0) := by
  let Y := fun a ω i => ∑ v : {v // g v = a}, A a (X v.val ω) i
  have eq : (fun ω i => ∑ v, A (g v) (X v ω) i) = fun ω i => ∑ a, Y a ω i := by
    funext ω i
    rw [fiber_sum g]
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro v _
    rw [v.property]
  rw [eq,fiber_sum g]
  apply (deviation_sum w hw Y).trans
  apply Finset.sum_le_sum
  intro a _
  refine (class_charge w hw hw1 (fun v : {v // g v = a} => X v.val)
    (A a) (c a) (hc a) (ha a) (hm a) (N a) B M (hb a) (hind a) ε he ht
    (fun v => f v.val) ((hfix a).imp_right fun hr v => hr _ v.property)).trans_eq ?_
  apply Finset.sum_congr rfl
  intro v _
  simp only [v.property]

theorem scale_deviation (J M : ℕ) (f : V → ℕ → ℕ) (hf : ∀ v a b, a ≤ b → f v b ≤ f v a)
    (c : V → ℝ) (hc : ∀ v, 0 ≤ c v) (ε : ℝ) (D : Fin J → ℝ)
    (hd : ∀ j, D j ≤ ∑ v, (ε*c v + if M < f v j.val ∧ f v (j.val+1) ≤ M then 2*c v else 0)) :
    (∑ j, D j) ≤ (J * ε + 2) * ∑ v, c v := by
  apply (Finset.sum_le_sum (fun j _ => hd j)).trans
  simp_rw [Finset.sum_add_distrib,← Finset.mul_sum]
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,add_mul,mul_assoc]
  rw [mul_left_comm ε]
  apply add_le_add le_rfl
  simpa only [← Finset.mul_sum] using
    weighted_threshold_crossing_sum_le J M f hf (fun v => 2*c v) (fun v => by have := hc v; positivity)

/-- Every member of a winning class is within two inspection neighborhoods
of a copy of the coarse type of any fixed member. -/
theorem winner_bound {U : Type*} (ball : V → Finset V) (β : ℕ)
    (hb : ∀ v, (ball v).card ≤ β) (sym : ∀ v z, z ∈ ball v → v ∈ ball z)
    (coarse : V → C) (fine win : V → U)
    (chosen : ∀ v, ∃ z ∈ ball v, fine z = win v)
    (copy : ∀ x y, fine x = fine y → ∀ v ∈ ball x, ∃ w ∈ ball y, coarse w = coarse v)
    (v : V) :
    (Finset.univ.filter (fun u => win u = win v)).card ≤
      (Finset.univ.filter (fun w => coarse w = coarse v)).card * β * β := by
  let S := Finset.univ.filter (fun w => coarse w = coarse v)
  have expand (A : Finset V) : (A.biUnion ball).card ≤ A.card * β := by
    refine Finset.card_biUnion_le.trans ?_
    simpa using Finset.sum_le_sum (s := A) (fun w _ => hb w)
  have sub : Finset.univ.filter (fun u => win u = win v) ⊆ (S.biUnion ball).biUnion ball := by
    intro u hu
    obtain ⟨x,hx,he⟩ := chosen v
    obtain ⟨y,hy,hy'⟩ := chosen u
    obtain ⟨w,hw,hw'⟩ := copy x y (he.trans ((Finset.mem_filter.mp hu).2.symm.trans hy'.symm))
      v (sym v x hx)
    exact Finset.mem_biUnion.mpr ⟨y,Finset.mem_biUnion.mpr
      ⟨w,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hw'⟩,sym y w hw⟩,sym u y hy⟩
  exact (Finset.card_le_card sub).trans ((expand _).trans (Nat.mul_le_mul_right _ (expand S)))

theorem frequent_of_large {U : Type*} (ball : V → Finset V) (β M : ℕ)
    (hb : ∀ v, (ball v).card ≤ β) (sym : ∀ v z, z ∈ ball v → v ∈ ball z)
    (coarse : V → C) (fine win : V → U)
    (chosen : ∀ v, ∃ z ∈ ball v, fine z = win v)
    (copy : ∀ x y, fine x = fine y → ∀ v ∈ ball x, ∃ w ∈ ball y, coarse w = coarse v)
    (v : V) (S : Finset V) (hs : ∀ u ∈ S, win u = win v) (hlarge : M * β * β < S.card) :
    M < (Finset.univ.filter (fun w => coarse w = coarse v)).card := by
  by_contra! h
  have sub : S ⊆ Finset.univ.filter (fun u => win u = win v) :=
    fun u hu => Finset.mem_filter.mpr ⟨Finset.mem_univ _,hs u hu⟩
  exact hlarge.not_ge ((Finset.card_le_card sub).trans
    ((winner_bound ball β hb sym coarse fine win chosen copy v).trans
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h))))

end
end ryo.Planar.TargetHistogram
end Unit10
section Unit11
-- ryo.TargetPrivateProductIndependence
open scoped Classical BigOperators
namespace ryo.Planar.TargetHistogram

theorem private_two_factor_independence_count
    {A B : Type*} [Fintype A] [Fintype B]
    (f : A → ℝ) (g : B → ℝ) :
    (∑ ω : A × B, f ω.1 * g ω.2) *
        (Fintype.card (A × B) : ℝ) =
      (∑ ω : A × B, f ω.1) *
        (∑ ω : A × B, g ω.2) := by
  simp only [Fintype.sum_prod_type, Fintype.card_prod, Nat.cast_mul,
    Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  ring

/-- Uniform independent vertex labels give exact factorization for two
    observables that read disjoint finite vertex sets. -/
theorem disjoint_private_labels_independence_count
    {V Label : Type*} [Fintype V] [DecidableEq V]
    [Fintype Label] [Inhabited Label]
    (S T : Finset V) (hdis : Disjoint S T)
    (X Y : (V → Label) → ℝ)
    (hX : ∀ ω ω', (∀ v ∈ S, ω v = ω' v) → X ω = X ω')
    (hY : ∀ ω ω', (∀ v ∈ T, ω v = ω' v) → Y ω = Y ω') :
    (∑ ω : V → Label, X ω * Y ω) *
        (Fintype.card (V → Label) : ℝ) =
      (∑ ω : V → Label, X ω) *
        (∑ ω : V → Label, Y ω) := by
  classical
  let A := {v : V // v ∈ S} → Label
  let B := {v : V // v ∉ S} → Label
  let e : (V → Label) ≃ A × B :=
    Equiv.piEquivPiSubtypeProd (fun v => v ∈ S) (fun _ => Label)
  let f : A → ℝ := fun a => X (e.symm (a, fun _ => default))
  let g : B → ℝ := fun b => Y (e.symm (fun _ => default, b))
  have hxf (ω : V → Label) : X ω = f (e ω).1 := by
    apply hX
    intro v hv
    simp [e, Equiv.piEquivPiSubtypeProd, hv]
  have hyf (ω : V → Label) : Y ω = g (e ω).2 := by
    apply hY
    intro v hv
    have hvs : v ∉ S := fun h => (Finset.disjoint_left.mp hdis h) hv
    simp [e, Equiv.piEquivPiSubtypeProd, hvs]
  have hsumXY : (∑ ω : V → Label, X ω * Y ω) =
      ∑ ab : A × B, f ab.1 * g ab.2 := by
    apply Fintype.sum_equiv e
    intro ω
    rw [hxf ω, hyf ω]
  have hsumX : (∑ ω : V → Label, X ω) =
      ∑ ab : A × B, f ab.1 := by
    apply Fintype.sum_equiv e
    intro ω
    exact hxf ω
  have hsumY : (∑ ω : V → Label, Y ω) =
      ∑ ab : A × B, g ab.2 := by
    apply Fintype.sum_equiv e
    intro ω
    exact hyf ω
  have hcard : Fintype.card (V → Label) = Fintype.card (A × B) :=
    Fintype.card_congr e
  rw [hsumXY, hsumX, hsumY, hcard]
  exact private_two_factor_independence_count f g

end ryo.Planar.TargetHistogram
end Unit11
section Unit12
-- ryo.TargetIndependentDeviation433
namespace ryo.Planar.TargetHistogram
open scoped Classical
noncomputable section

variable {V L : Type*} [Fintype V] [Fintype L] [Inhabited L]

def uniform (Ω : Type*) [Fintype Ω] (_ : Ω) : ℝ := 1 / (Fintype.card Ω : ℝ)

theorem uniform_one (Ω : Type*) [Fintype Ω] [Nonempty Ω] :
    (∑ ω, uniform Ω ω) = 1 := by
  have h : (Fintype.card Ω : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp [uniform,h]

theorem disjoint_independent (S T : Finset V) (hs : Disjoint S T) (X Y : (V → L) → ℝ)
    (hx : ∀ ω η, (∀ z ∈ S, ω z = η z) → X ω = X η)
    (hy : ∀ ω η, (∀ z ∈ T, ω z = η z) → Y ω = Y η) :
    FiniteDependencyVariance.expect (uniform _) (fun ω => X ω * Y ω) =
      FiniteDependencyVariance.expect (uniform _) X * FiniteDependencyVariance.expect (uniform _) Y := by
  have he (F : (V → L) → ℝ) :
      FiniteDependencyVariance.expect (uniform _) F = (∑ ω, F ω) / Fintype.card (V → L) := by
    simp only [FiniteDependencyVariance.expect,uniform,div_eq_mul_inv,one_mul,← Finset.mul_sum]
    ring
  rw [he,he,he]
  have hn : (Fintype.card (V → L) : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hh := disjoint_private_labels_independence_count S T hs X Y hx hy
  field_simp
  nlinarith only [hh]

variable {I C T : Type*} [Fintype I] [Fintype C] [Fintype T]

def cluster (g : V → C) (v : V) := Fintype.card {z // g z = g v}

def neighbors (ball : V → Finset V) (v : V) :=
  Finset.univ.filter fun z => ¬Disjoint (ball v) (ball z)

theorem neighbors_bound (ball : V → Finset V) (β : ℕ) (hb : ∀ v, (ball v).card ≤ β)
    (hs : ∀ v z, z ∈ ball v → v ∈ ball z) (v : V) :
    (neighbors ball v).card ≤ β * β := by
  have sub : neighbors ball v ⊆ (ball v).biUnion ball := by
    intro z hz
    obtain ⟨x,hx,hz'⟩ := Finset.not_disjoint_iff.mp (Finset.mem_filter.mp hz).2
    exact Finset.mem_biUnion.mpr ⟨x,hx,hs z x hz'⟩
  refine ((Finset.card_le_card sub).trans Finset.card_biUnion_le).trans ?_
  refine (Finset.sum_le_sum (fun x _ => hb x)).trans ?_
  simpa using Nat.mul_le_mul_right β (hb v)

theorem private_scale (g : V → C) (X : V → (V → L) → T)
    (A : C → T → I → ℝ) (c : C → ℝ) (hc : ∀ a, 0 ≤ c a)
    (ha : ∀ a t i, 0 ≤ A a t i) (hm : ∀ a t, (∑ i, A a t i) ≤ c a)
    (ball : V → Finset V) (β M : ℕ) (hb : ∀ v, (ball v).card ≤ β)
    (hs : ∀ v z, z ∈ ball v → v ∈ ball z)
    (hl : ∀ v ω η, (∀ z ∈ ball v, ω z = η z) → X v ω = X v η)
    (ε : ℝ) (he : 0 ≤ ε) (ht : (Fintype.card T : ℝ)^2 * ↑(β * β) ≤ ε^2 * M)
    (f : V → ℕ) (hfix : ∀ a, (∃ Z : I → ℝ, ∀ ω i, (∑ v : {v // g v = a}, A a (X v.val ω) i) = Z i) ∨
      (∀ v, g v = a → M < f v)) :
    deviation (uniform _) (fun ω i => ∑ v, A (g v) (X v ω) i) ≤
      ∑ v, (ε*c (g v) + if M < f v ∧ cluster g v ≤ M then 2*c (g v) else 0) := by
  let N := fun a (v : {v // g v = a}) =>
    Finset.univ.filter (fun z : {v // g v = a} => ¬Disjoint (ball v.val) (ball z.val))
  have hN (a : C) (v : {v // g v = a}) : (N a v).card ≤ β * β := by
    refine le_trans ?_ (neighbors_bound ball β hb hs v.val)
    apply Finset.card_le_card_of_injOn Subtype.val
    · exact fun z hz => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hz).2⟩
    · exact Subtype.val_injective.injOn
  refine grouped_deviation (uniform _) (fun _ => by unfold uniform; positivity)
    (uniform_one _) g X A c hc ha hm N _ M hN ?_ ε he ht f hfix
  intro a t v z hz
  have hd : Disjoint (ball v.val) (ball z.val) := by simpa [N] using hz
  apply disjoint_independent _ _ hd
  · intro ω η h
    simp only [hit,hl v.val ω η h]
  · intro ω η h
    simp only [hit,hl z.val ω η h]

end
end ryo.Planar.TargetHistogram
end Unit12
section Unit13
-- ryo.TargetOutcomeTable433
namespace ryo.Planar.TargetHistogram
open scoped Classical
noncomputable section

variable {V L I C : Type*} [Fintype V] [Fintype L] [Inhabited L] [Fintype I] [Fintype C]

/-- A local vector-valued output has a common table for equal views. No
bound on the number of different coordinates of the vector is required. -/
theorem outcome_table (g : V → C) (c : C → ℝ) (hc : ∀ a, 0 ≤ c a)
    (Y : V → (V → L) → I → ℝ)
    (hy : ∀ v ω i, 0 ≤ Y v ω i) (hm : ∀ v ω, (∑ i, Y v ω i) ≤ c (g v))
    (ball : V → Finset V) (β : ℕ) (hb : ∀ v, (ball v).card ≤ β)
    (hl : ∀ v ω η, (∀ z ∈ ball v, ω z = η z) → Y v ω = Y v η)
    (ht : ∀ v z, g v = g z → ∀ ω, ∃ η, Y v ω = Y z η) :
    ∃ (A : C → (Fin β → L) → I → ℝ) (X : V → (V → L) → Fin β → L),
      (∀ a t i, 0 ≤ A a t i) ∧ (∀ a t, (∑ i, A a t i) ≤ c a) ∧
      (∀ v ω η, (∀ z ∈ ball v, ω z = η z) → X v ω = X v η) ∧
      ∀ v ω, A (g v) (X v ω) = Y v ω := by
  have one (a : C) : ∃ A : (Fin β → L) → I → ℝ, (∀ t i, 0 ≤ A t i) ∧
      (∀ t, (∑ i, A t i) ≤ c a) ∧ ∀ v, g v = a → ∀ ω, ∃ t, A t = Y v ω := by
    by_cases he : ∃ z, g z = a
    · obtain ⟨z,rfl⟩ := he
      obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
        (show Fintype.card (ball z) ≤ Fintype.card (Fin β) by simpa using hb z)
      let extend := fun (t : Fin β → L) (x : V) => if h : x ∈ ball z then t (e ⟨x,h⟩) else default
      refine ⟨fun t => Y z (extend t),fun _ => hy z _,fun _ => hm z _,?_⟩
      intro v hv ω
      obtain ⟨η,hη⟩ := ht v z hv ω
      let t := Function.extend e (fun x => η x.val) (fun _ => default)
      refine ⟨t, (hl z (extend t) η ?_).trans hη.symm⟩
      intro x hx
      simp [extend,hx,t,e.injective.extend_apply]
    · exact ⟨fun _ _ => 0,fun _ _ => le_rfl,fun _ => by simpa using hc a,
        fun v hv => (he ⟨v,hv⟩).elim⟩
  choose A hA using one
  let pick := fun (a : C) (y : I → ℝ) => if h : ∃ t, A a t = y then h.choose else default
  refine ⟨A,fun v ω => pick (g v) (Y v ω), fun a => (hA a).1,fun a => (hA a).2.1,?_,?_⟩
  · intro v ω η h
    exact congrArg (pick (g v)) (hl v ω η h)
  · intro v ω
    have h := (hA (g v)).2.2 v rfl ω
    dsimp only [pick]
    rw [dif_pos h]
    exact h.choose_spec

theorem local_deviation (g : V → C) (c : C → ℝ) (hc : ∀ a, 0 ≤ c a)
    (Y : V → (V → L) → I → ℝ)
    (hy : ∀ v ω i, 0 ≤ Y v ω i) (hm : ∀ v ω, (∑ i, Y v ω i) ≤ c (g v))
    (ball : V → Finset V) (β : ℕ) (hb : ∀ v, (ball v).card ≤ β)
    (hs : ∀ v z, z ∈ ball v → v ∈ ball z)
    (hl : ∀ v ω η, (∀ z ∈ ball v, ω z = η z) → Y v ω = Y v η)
    (ht : ∀ v z, g v = g z → ∀ ω, ∃ η, Y v ω = Y z η)
    (M : ℕ) (ε : ℝ) (he : 0 ≤ ε)
    (hM : ((Fintype.card L : ℝ)^β)^2 * ↑(β * β) ≤ ε^2 * M)
    (f : V → ℕ) (hfix : ∀ v, f v ≤ M → ∀ ω η, Y v ω = Y v η) :
    deviation (uniform _) (fun ω i => ∑ v, Y v ω i) ≤
      ∑ v, (ε*c (g v) + if M < f v ∧ cluster g v ≤ M then 2*c (g v) else 0) := by
  obtain ⟨A,X,hA,hmA,hX,eq⟩ := outcome_table g c hc Y hy hm ball β hb hl ht
  have hclass (a : C) : (∃ Z : I → ℝ, ∀ ω i,
      (∑ v : {v // g v = a}, A a (X v.val ω) i) = Z i) ∨ (∀ v, g v = a → M < f v) := by
    by_cases h : ∀ v, g v = a → M < f v
    · exact Or.inr h
    push Not at h
    obtain ⟨v,hv,hf⟩ := h
    left
    refine ⟨fun i => ∑ z : {z // g z = a}, Y z.val default i,?_⟩
    intro ω i
    apply Finset.sum_congr rfl
    intro z _
    obtain ⟨η,hη⟩ := ht z.val v (z.property.trans hv.symm) ω
    obtain ⟨ξ,hξ⟩ := ht z.val v (z.property.trans hv.symm) default
    have hz := eq z.val ω
    rw [z.property] at hz
    exact congrFun (hz.trans (hη.trans ((hfix v hf η ξ).trans hξ.symm))) i
  have h := private_scale g X A c hc hA hmA ball β M hb hs hX ε he (by
    simpa only [Fintype.card_fun,Fintype.card_fin,Nat.cast_pow] using hM) f hclass
  simpa only [eq] using h

end
end ryo.Planar.TargetHistogram
end Unit13
section Unit14
-- ryo.TargetMatchFluctuation433
namespace ryo.Planar.TargetHistogram
open scoped Classical
noncomputable section

variable {V L I C U : Type*} [Fintype V] [Fintype L] [Inhabited L] [Fintype I] [Fintype C]

theorem cluster_formula (g : V → C) (v : V) :
    cluster g v = (Finset.univ.filter (fun z => g z = g v)).card := by
  simp [cluster,Fintype.card_subtype]

theorem cluster_mono (g : ℕ → V → C)
    (hr : ∀ a b, a ≤ b → ∀ x y, g b x = g b y → g a x = g a y) (v : V) (a b : ℕ) (h : a ≤ b) :
    cluster (g b) v ≤ cluster (g a) v := by
  rw [cluster_formula,cluster_formula]
  apply Finset.card_le_card
  intro z hz
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hr a b h z v (Finset.mem_filter.mp hz).2⟩

/-- The public winners can differ at every scale. The bound is uniform
over all these choices, so they need not be independent across scales. -/
theorem match_fluctuation (J β M : ℕ) (ε : ℝ) (he : 0 ≤ ε)
    (hM : ((Fintype.card L : ℝ)^β)^2 * ↑(β * β) ≤ ε^2 * M)
    (ball : V → Finset V) (hb : ∀ v, (ball v).card ≤ β)
    (hs : ∀ v z, z ∈ ball v → v ∈ ball z)
    (g : ℕ → V → C) (hr : ∀ a b, a ≤ b → ∀ x y, g b x = g b y → g a x = g a y)
    (c : C → ℝ) (hc : ∀ a, 0 ≤ c a) (hweight : ∀ j v, c (g j v) = c (g 0 v))
    (fine win : Fin J → V → U) (chosen : ∀ j v, ∃ z ∈ ball v, fine j z = win j v)
    (copy : ∀ j x y, fine j x = fine j y → ∀ v ∈ ball x, ∃ w ∈ ball y, g j w = g j v)
    (Y : Fin J → V → (V → L) → I → ℝ)
    (hy : ∀ j v ω i, 0 ≤ Y j v ω i) (hm : ∀ j v ω, (∑ i, Y j v ω i) ≤ c (g 0 v))
    (hl : ∀ j v ω η, (∀ z ∈ ball v, ω z = η z) → Y j v ω = Y j v η)
    (ht : ∀ j : Fin J, ∀ v z, g (j.val+1) v = g (j.val+1) z → ∀ ω, ∃ η, Y j v ω = Y j z η)
    (hbig : ∀ j v ω η, Y j v ω ≠ Y j v η → ∃ S : Finset V,
      (∀ z ∈ S, win j z = win j v) ∧ M * β * β < S.card) :
    (∑ j, deviation (uniform _) (fun ω i => ∑ v, Y j v ω i)) ≤
      (J * ε + 2) * ∑ v, c (g 0 v) := by
  apply scale_deviation J M (fun v j => cluster (g j) v)
    (cluster_mono g hr) (fun v => c (g 0 v)) (fun _ => hc _) ε
  intro j
  have hdet (v : V) (hf : cluster (g j) v ≤ M) (ω η : V → L) : Y j v ω = Y j v η := by
    by_contra h
    obtain ⟨S,hs',hk⟩ := hbig j v ω η h
    rw [cluster_formula] at hf
    exact (frequent_of_large ball β M hb hs (g j) (fine j) (win j) (chosen j) (copy j)
      v S hs' hk).not_ge hf
  have h := local_deviation (g (j.val+1)) c hc (Y j) (hy j)
    (fun v ω => (hm j v ω).trans_eq (hweight _ v).symm) ball β hb hs (hl j) (ht j)
    M ε he hM (cluster (g j)) hdet
  simpa only [hweight (j.val+1)] using h

end
end ryo.Planar.TargetHistogram
end Unit14
section Unit15
-- ryo.TargetPublicWinner433
namespace ryo.Planar.TargetHistogram
open scoped Classical
open ryo.FiniteUniversalCoupling
noncomputable section

variable {Ω V U : Type*} [Fintype Ω] [Nonempty Ω] [Fintype U]

abbrev Ticket (Ω U : Type*) [Fintype Ω] := Equiv.Perm (U × Fin (Fintype.card Ω))

theorem tickets (f : Ω → U) :
    (tokenSet (M := Fintype.card Ω) (empiricalCount f)).Nonempty := by
  let ω := Classical.arbitrary Ω
  have h : 0 < empiricalCount f (f ω) :=
    Finset.card_pos.mpr ⟨ω,Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl⟩⟩
  exact ⟨(f ω,⟨0,Fintype.card_pos⟩),Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩⟩

def draw (f : Ω → U) (π : Ticket Ω U) : U :=
  tokenOutput (empiricalCount f) (tickets f) π

theorem draw_mem (f : Ω → U) (π : Ticket Ω U) : ∃ ω, f ω = draw f π := by
  have h := (Finset.mem_filter.mp (firstToken_wins _ (tickets f) π).1).2
  have hp : 0 < empiricalCount f (draw f π) := Nat.zero_lt_of_lt h
  obtain ⟨ω,hω⟩ := Finset.card_pos.mp hp
  exact ⟨ω,(Finset.mem_filter.mp hω).2⟩

theorem draw_eq (f f' : Ω → U) (e : Equiv.Perm Ω) (he : ∀ ω, f ω = f' (e ω))
    (π : Ticket Ω U) : draw f π = draw f' π := by
  have h : empiricalCount f = empiricalCount f' := by
    funext i
    simp only [empiricalCount,Finset.card_eq_sum_ones,Finset.sum_filter]
    exact Fintype.sum_equiv e _ _ (fun ω => by rw [he ω])
  unfold draw
  exact congrArg (fun c : {c : U → ℕ // (tokenSet (M := Fintype.card Ω) c).Nonempty} =>
    tokenOutput c.val c.property π)
    (Subtype.ext h : (⟨empiricalCount f,tickets f⟩ :
      {c : U → ℕ // (tokenSet (M := Fintype.card Ω) c).Nonempty}) = ⟨empiricalCount f',tickets f'⟩)

/-- A deterministic choice from the set of observed types suffices.
No order on vertices or extra sample of a member is needed. -/
def pickType (A : Finset U) (ha : A.Nonempty) : U := ha.choose

variable (part : Ω → V → Finset V) (hn : ∀ ω v, (part ω v).Nonempty) (fine : V → U)

def observe (ω : Ω) (v : V) := pickType ((part ω v).image fine) ((hn ω v).image fine)

theorem observe_eq {W : Type*} (part' : Ω → W → Finset W) (hn' : ∀ ω v, (part' ω v).Nonempty)
    (fine' : W → U) (ω η : Ω) (v : V) (w : W)
    (h : (part ω v).image fine = (part' η w).image fine') :
    observe part hn fine ω v = observe part' hn' fine' η w := by
  unfold observe
  exact congrArg (fun A : {A : Finset U // A.Nonempty} => pickType A.val A.property)
    (Subtype.ext h : (⟨_,(hn ω v).image fine⟩ : {A : Finset U // A.Nonempty}) =
      ⟨_,(hn' η w).image fine'⟩)

def winner (π : Ticket Ω U) (v : V) := draw (fun ω => observe part hn fine ω v) π

theorem winner_near (ball : V → Finset V) (hball : ∀ ω v, part ω v ⊆ ball v)
    (π : Ticket Ω U) (v : V) : ∃ z ∈ ball v, fine z = winner part hn fine π v := by
  obtain ⟨ω,hω⟩ := draw_mem (fun ω => observe part hn fine ω v) π
  have hm : observe part hn fine ω v ∈ (part ω v).image fine :=
    ((hn ω v).image fine).choose_spec
  obtain ⟨z,hz,he⟩ := Finset.mem_image.mp hm
  exact ⟨z,hball ω v hz,he.trans hω⟩

theorem winner_cost {E : Type*} [Fintype E] (src dst : E → V) (weight : E → ℕ) :
    Fintype.card Ω * (∑ π : Ticket Ω U, ∑ e : E,
      if winner part hn fine π (src e) ≠ winner part hn fine π (dst e) then weight e else 0) ≤
      2 * Fintype.card (Ticket Ω U) * (∑ ω : Ω, ∑ e : E,
        if part ω (src e) ≠ part ω (dst e) then weight e else 0) :=
  weighted_public_disagreement_le_private_separation src dst weight part (observe part hn fine)
    (fun ω v w h => observe_eq part hn fine part hn fine ω ω v w (congrArg (Finset.image fine) h))

end
end ryo.Planar.TargetHistogram
end Unit15
section Unit16
-- ryo.TargetWinnerZone433
namespace ryo.Planar.TargetHistogram
open scoped Classical
open SimpleGraph ryo.StableTargets
noncomputable section

variable {V U : Type*} [Fintype V]

def disk (G : SimpleGraph V) (r : ℕ) (x : V) := Finset.univ.filter fun z => within G r x z

@[simp] theorem region_mem {G : SimpleGraph V} {x z : V} : z ∈ region G x ↔ G.Reachable x z :=
  by simp [region]

@[simp] theorem disk_mem {G : SimpleGraph V} {r : ℕ} {x z : V} : z ∈ disk G r x ↔ within G r x z :=
  by simp [disk]

theorem region_eq {G : SimpleGraph V} {x y : V} (h : G.Reachable x y) :
    region G x = region G y := by
  ext z
  exact region_mem.trans (Iff.trans ⟨fun hx => h.symm.trans hx,fun hy => h.trans hy⟩ region_mem.symm)

theorem disk_sub (G : SimpleGraph V) (r : ℕ) (x : V) : disk G r x ⊆ region G x := by
  intro z hz
  exact region_mem.mpr ⟨(disk_mem.mp hz).choose⟩

theorem close_region (G : SimpleGraph V) (x : V) (A : Finset V) (hx : x ∈ A)
    (hs : ∀ a ∈ A, ∀ b, G.Adj a b → b ∈ A) : region G x ⊆ A := by
  have step {a b} (q : G.Walk a b) : a ∈ A → b ∈ A := by
    induction q with
    | nil => exact id
    | cons h _ ih => exact fun ha => ih (hs _ ha _ h)
  exact fun _ hz => step (region_mem.mp hz).some hx

theorem disk_dichotomy (G : SimpleGraph V) (x : V) (r : ℕ) :
    region G x = disk G r x ∨ r < (disk G r x).card := by
  have hx (i : ℕ) : x ∈ disk G i x := disk_mem.mpr (within_mono (within_refl G x) (Nat.zero_le _))
  induction r with
  | zero => exact Or.inr (Finset.card_pos.mpr ⟨x,hx 0⟩)
  | succ r ih =>
    have hsub : disk G r x ⊆ disk G (r+1) x :=
      fun _ h => disk_mem.mpr (within_mono (disk_mem.mp h) (Nat.le_succ r))
    rcases ih with he|ht
    · exact Or.inl (Finset.Subset.antisymm (he.symm ▸ hsub : region G x ⊆ disk G (r+1) x) (disk_sub _ _ _))
    by_cases h : disk G (r+1) x ⊆ disk G r x
    · left
      apply Finset.Subset.antisymm _ (disk_sub _ _ _)
      refine Finset.Subset.trans (close_region G x _ (hx r) ?_) hsub
      exact fun a ha b hab => h (disk_mem.mpr (within_add (disk_mem.mp ha) (within_adj hab)))
    · exact Or.inr (lt_of_le_of_lt ht (Finset.card_lt_card ⟨hsub,h⟩))

theorem small_region (G : SimpleGraph V) (x : V) (r : ℕ) :
    (region G x).card ≤ r ↔ (disk G r x).card ≤ r := by
  refine ⟨fun h => (Finset.card_le_card (disk_sub G r x)).trans h,fun h => ?_⟩
  rw [(disk_dichotomy G x r).resolve_right (not_lt.mpr h)]
  exact h

def monochrome (G : SimpleGraph V) (w : V → U) : SimpleGraph V where
  Adj x y := G.Adj x y ∧ w x = w y
  symm := ⟨fun _ _ h => ⟨h.1.symm,h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1.ne rfl⟩

theorem region_color (G : SimpleGraph V) (w : V → U) (v : V) :
    ∀ z ∈ region (monochrome G w) v, w z = w v :=
  fun z hz => (Finset.mem_filter.mp (close_region (monochrome G w) v (Finset.univ.filter fun a => w a = w v)
    (by simp) (fun a ha b h => Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      h.2.symm.trans (Finset.mem_filter.mp ha).2⟩) hz)).2

def refined {T : Type*} (G : SimpleGraph V) (w : V → U) (K : ℕ) (p : V → T) :=
  monochrome (monochrome G w)
    (fun x => if (disk (monochrome G w) K x).card ≤ K then none else some (p x))

theorem refined_adj {T : Type*} (G : SimpleGraph V) (w : V → U) (K : ℕ) (p : V → T) (x y : V) :
    (refined G w K p).Adj x y ↔ G.Adj x y ∧ w x = w y ∧
      ((region (monochrome G w) x).card ≤ K ∨ p x = p y) := by
  let H := monochrome G w
  change H.Adj x y ∧ ((if (disk H K x).card ≤ K then none else some (p x)) =
    (if (disk H K y).card ≤ K then none else some (p y))) ↔ _
  simp only [← small_region]
  by_cases h : H.Adj x y
  · rw [← region_eq h.reachable]
    change _ ↔ G.Adj x y ∧ w x = w y ∧ ((region H x).card ≤ K ∨ p x = p y)
    by_cases hs : (region H x).card ≤ K <;> simp [h,h.1,h.2,hs]
  · exact iff_of_false (fun a => h a.1) (fun a => h ⟨a.1,a.2.1⟩)

theorem refined_small {T : Type*} (G : SimpleGraph V) (w : V → U) (K : ℕ) (p : V → T) (x : V)
    (hx : (region (monochrome G w) x).card ≤ K) :
    region (refined G w K p) x = region (monochrome G w) x := by
  let H := monochrome G w
  let F := refined G w K p
  apply Finset.Subset.antisymm
  · exact fun z hz => region_mem.mpr (Reachable.mono' (show F ≤ H from fun _ _ h => h.1)
      x z (region_mem.mp hz))
  · refine close_region H x _ (region_mem.mpr Reachable.rfl) ?_
    intro a ha b hab
    have hr : F.Reachable x a := region_mem.mp ha
    have he := region_eq (Reachable.mono' (show F ≤ H from fun _ _ h => h.1) x a hr)
    have hs : (region H a).card ≤ K := he ▸ hx
    exact region_mem.mpr (hr.trans ((refined_adj G w K p a b).mpr
      ⟨hab.1,hab.2,Or.inl hs⟩).reachable)

theorem refined_large {T : Type*} (G : SimpleGraph V) (w : V → U) (K : ℕ) (p : V → T) (x : V)
    (hx : K < (region (monochrome G w) x).card) :
    ∀ z ∈ region (refined G w K p) x, p z = p x := by
  intro z hz
  have e := region_color (monochrome G w)
    (fun a => if (disk (monochrome G w) K a).card ≤ K then none else some (p a)) x z hz
  simp only [← small_region,if_neg (not_le.mpr hx)] at e
  split at e
  · contradiction
  · exact Option.some.inj e

theorem refined_sub (G : SimpleGraph V) (w : V → U) (K : ℕ) (p : V → Finset V)
    (hp : ∀ z, z ∈ p z) (x : V) (hx : K < (region (monochrome G w) x).card) :
    region (refined G w K p) x ⊆ p x := by
  intro z hz
  rw [← refined_large G w K p x hx z hz]
  exact hp z

theorem refined_agree (G : SimpleGraph V) (w : V → U) (K : ℕ) (p q : V → Finset V)
    (hp : ∀ z, z ∈ p z) (hq : ∀ z, z ∈ q z)
    (x : V) (h : ∀ z ∈ p x, p z = q z) :
    region (refined G w K p) x = region (refined G w K q) x := by
  by_cases hx : (region (monochrome G w) x).card ≤ K
  · rw [refined_small G w K p x hx,refined_small G w K q x hx]
  have he := h x (hp x)
  have step (a b : V → Finset V) (ha : ∀ z, z ∈ a z) (hax : a x = p x)
      (hab : ∀ z ∈ p x, a z = b z) :
      region (refined G w K a) x ⊆ region (refined G w K b) x := by
    let F := refined G w K a
    let H := refined G w K b
    let A := region F x ∩ region H x
    have sub : region F x ⊆ p x :=
      (refined_sub G w K a ha x (not_le.mp hx)).trans (Finset.subset_of_eq hax)
    have hclose : region F x ⊆ A := by
      refine close_region F x _ (Finset.mem_inter.mpr
        ⟨region_mem.mpr Reachable.rfl,region_mem.mpr Reachable.rfl⟩) ?_
      intro v hv z hvz
      obtain ⟨hv₁,hv₂⟩ := Finset.mem_inter.mp hv
      have hz : z ∈ region F x := region_mem.mpr ((region_mem.mp hv₁).trans hvz.reachable)
      refine Finset.mem_inter.mpr ⟨hz,region_mem.mpr ((region_mem.mp hv₂).trans ?_)⟩
      apply Adj.reachable
      apply (refined_adj G w K b v z).mpr
      rw [← hab v (sub hv₁),← hab z (sub hz)]
      exact (refined_adj G w K a v z).mp hvz
    exact hclose.trans Finset.inter_subset_right
  exact Finset.Subset.antisymm (step p q hp rfl h) (step q p hq he.symm (fun z hz => (h z hz).symm))

end
end ryo.Planar.TargetHistogram
end Unit16
section Unit17
-- ryo.TargetMatchedDistribution433
namespace ryo.Planar.TargetHistogram
open scoped Classical
open SimpleGraph
noncomputable section

variable {V L I C U : Type*} [Fintype V] [Fintype L] [Inhabited L]
  [Fintype I] [Fintype C] [Fintype U]

def actualWin (p : (V → L) → V → Finset V) (hp : ∀ ω x, x ∈ p ω x)
    (fine : V → U) (π : Ticket (V → L) U) :=
  winner p (fun ω v => ⟨v,hp ω v⟩) fine π

def outcome (G : SimpleGraph V) (p : (V → L) → V → Finset V)
    (w : V → U) (K : ℕ) (read : V → Finset V → I → ℝ) (x : V) (ω : V → L) :=
  read x (region (refined G w K (p ω)) x)

/-- Read any vector-valued statistic of the final induced part. The
private neighborhood budget does not depend on the public cutoff. -/
theorem matched_deviation (G : SimpleGraph V) (p : (V → L) → V → Finset V)
    (hp : ∀ ω x, x ∈ p ω x) (J β M : ℕ) (ε : ℝ) (he : 0 ≤ ε)
    (hM : ((Fintype.card L : ℝ)^β)^2 * ↑(β * β) ≤ ε^2 * M)
    (ball : V → Finset V) (hb : ∀ v, (ball v).card ≤ β)
    (hs : ∀ v z, z ∈ ball v → v ∈ ball z)
    (hpart : ∀ ω v, p ω v ⊆ ball v)
    (hl : ∀ v ω η, (∀ z ∈ ball v, ω z = η z) → ∀ z ∈ p ω v, p ω z = p η z)
    (g : ℕ → V → C) (hr : ∀ a b, a ≤ b → ∀ x y, g b x = g b y → g a x = g a y)
    (c : C → ℝ) (hc : ∀ a, 0 ≤ c a) (hweight : ∀ j v, c (g j v) = c (g 0 v))
    (fine : Fin J → V → U) (π : Fin J → Ticket (V → L) U)
    (copy : ∀ j x y, fine j x = fine j y → ∀ v ∈ ball x, ∃ w ∈ ball y, g j w = g j v)
    (read : V → Finset V → I → ℝ) (hy : ∀ v S i, 0 ≤ read v S i)
    (hm : ∀ v S, (∑ i, read v S i) ≤ c (g 0 v)) :
    let w := fun j => actualWin p hp (fine j) (π j)
    let Y := fun j => outcome G p (w j) (M*β*β) read
    (∀ j : Fin J, ∀ v z, g (j.val+1) v = g (j.val+1) z → ∀ ω, ∃ η, Y j v ω = Y j z η) →
    (∑ j, deviation (uniform _) (fun ω i => ∑ v, Y j v ω i)) ≤
      (J * ε + 2) * ∑ v, c (g 0 v) := by
  intro w Y ht
  refine match_fluctuation J β M ε he hM ball hb hs g hr c hc hweight fine w
    (fun j => winner_near p (fun ω v => ⟨v,hp ω v⟩) (fine j) ball hpart (π j)) copy Y
    (fun _ v _ => hy v _) (fun _ v _ => hm v _) ?_ ht ?_
  · intro j v ω η h
    exact congrArg (read v) (refined_agree G (w j) _ (p ω) (p η) (hp ω) (hp η) v (hl v ω η h))
  · intro j v ω η hd
    refine ⟨_,region_color G (w j) v,?_⟩
    by_contra! h
    exact hd (congrArg (read v) ((refined_small G (w j) _ (p ω) v h).trans
      (refined_small G (w j) _ (p η) v h).symm))

end
end ryo.Planar.TargetHistogram
end Unit17
section Unit18
-- ryo.TargetCommonClass433
namespace ryo.Planar.TargetCommonClass433
open scoped Classical
open SimpleGraph TargetHistogram
noncomputable section

variable {A V L I : Type*} [Fintype A] [Fintype V] [Fintype L] [Inhabited L]

/-- One finite family of inputs. Private labels have the same alphabet
on every input. The readout is a vector indexed by component types. -/
structure Family (A V L I : Type*) where
  graph : A → SimpleGraph V
  ball : A → V → Finset V
  part : A → (V → L) → V → Finset V
  self : ∀ a ω x, x ∈ part a ω x
  mass : A → V → ℝ
  read : A → V → Finset V → I → ℝ
  K : ℕ

abbrev Class (A V : Type*) := Finset (A × V)
abbrev Palette (A V : Type*) := Finset (Class A V)
abbrev Seed (A V L : Type*) [Fintype V] [Fintype L] := Ticket (V → L) (Palette A V)

variable (D : Family A V L I)

def classify {Z : Type*} (f : A → V → Z) (a : A) (x : V) : Class A V :=
  Finset.univ.filter fun p => f p.1 p.2 = f a x

theorem classify_eq {Z : Type*} (f : A → V → Z) (a b : A) (x y : V) :
    classify f a x = classify f b y ↔ f a x = f b y := by
  constructor
  · intro h
    have hmem : (a,x) ∈ classify f a x := by simp [classify]
    rw [h] at hmem
    exact (Finset.mem_filter.mp hmem).2
  · intro h
    ext z
    simp only [classify,Finset.mem_filter,h]

def palette (g : A → V → Class A V) (a : A) (x : V) : Palette A V :=
  (D.ball a x).image (g a)

def color (g : A → V → Class A V) (a : A) (π : Seed A V L) :=
  actualWin (D.part a) (D.self a) (palette D g a) π

def observeAt (g : A → V → Class A V) (a : A) (π : Seed A V L) :=
  outcome (D.graph a) (D.part a) (color D g a π) D.K (D.read a)

def record (g : A → V → Class A V) (a : A) (x : V) :=
  (g a x, fun π : Seed A V L => Set.range (observeAt D g a π x))

def level : ℕ → A → V → Class A V
  | 0 => classify D.mass
  | j+1 => classify (record D (level j))

theorem initial (a b : A) (x y : V) :
    level D 0 a x = level D 0 b y ↔ D.mass a x = D.mass b y :=
  classify_eq _ _ _ _ _

theorem next_level (j : ℕ) (a b : A) (x y : V) :
    level D (j+1) a x = level D (j+1) b y ↔
      level D j a x = level D j b y ∧
      ∀ π, Set.range (observeAt D (level D j) a π x) =
        Set.range (observeAt D (level D j) b π y) := by
  rw [level, classify_eq]
  simp only [record,Prod.mk.injEq,funext_iff]

theorem refines (a b : A) (x y : V) {i j : ℕ} (h : i ≤ j)
    (he : level D j a x = level D j b y) : level D i a x = level D i b y := by
  induction j, h using Nat.le_induction with
  | base => exact he
  | succ j _ ih => exact ih ((next_level D j a b x y).mp he).1

theorem copy (j : ℕ) (a : A) (x y : V)
    (h : palette D (level D j) a x = palette D (level D j) a y)
    (v : V) (hv : v ∈ D.ball a x) : ∃ w ∈ D.ball a y, level D j a w = level D j a v := by
  have hm : level D j a v ∈ palette D (level D j) a x := Finset.mem_image_of_mem _ hv
  rw [h] at hm
  exact Finset.mem_image.mp hm

def value (s : Class A V) : ℝ :=
  if h : s.Nonempty then D.mass h.choose.1 h.choose.2 else 0

theorem value_level (j : ℕ) (a : A) (x : V) : value D (level D j a x) = D.mass a x := by
  have hh (z : A × V) : z ∈ level D j a x ↔ level D j z.1 z.2 = level D j a x := by
    cases j <;> rw [level,classify_eq] <;> simp [classify]
  have h : (level D j a x).Nonempty := ⟨(a,x),(hh _).mpr rfl⟩
  unfold value
  rw [dif_pos h]
  exact (initial D _ _ _ _).mp (refines D _ _ _ _ (Nat.zero_le j) ((hh _).mp h.choose_spec))

theorem family_deviation [Fintype I] (a : A) (J β M : ℕ) (ε : ℝ) (he : 0 ≤ ε)
    (hM : ((Fintype.card L : ℝ)^β)^2 * ↑(β * β) ≤ ε^2 * M)
    (hK : D.K = M*β*β)
    (hb : ∀ v, (D.ball a v).card ≤ β)
    (hs : ∀ v z, z ∈ D.ball a v → v ∈ D.ball a z)
    (hpart : ∀ ω v, D.part a ω v ⊆ D.ball a v)
    (hl : ∀ v ω η, (∀ z ∈ D.ball a v, ω z = η z) →
      ∀ z ∈ D.part a ω v, D.part a ω z = D.part a η z)
    (hn : ∀ b v, 0 ≤ D.mass b v)
    (hy : ∀ v S i, 0 ≤ D.read a v S i)
    (hm : ∀ v S, (∑ i, D.read a v S i) ≤ D.mass a v)
    (π : Fin J → Seed A V L) :
    (∑ j : Fin J, deviation (uniform _) (fun ω i =>
      ∑ v, observeAt D (level D j.val) a (π j) v ω i)) ≤
      (J * ε + 2) * ∑ v, D.mass a v := by
  have hv (s : Class A V) : 0 ≤ value D s := by
    unfold value
    split
    · exact hn _ _
    · exact le_rfl
  have H := matched_deviation (D.graph a) (D.part a) (D.self a) J β M ε he hM
    (D.ball a) hb hs hpart hl (fun j => level D j a)
    (fun _ _ h x y => refines D a a x y h) (value D) hv
    (by intros; simp only [value_level]) (fun j => palette D (level D j.val) a) π
    (fun j => copy D j.val a) (D.read a) hy (by simpa only [value_level] using hm)
  have ht (j : Fin J) (v z : V) (h : level D (j.val+1) a v = level D (j.val+1) a z)
      (ω : V → L) : ∃ η, observeAt D (level D j.val) a (π j) v ω =
        observeAt D (level D j.val) a (π j) z η := by
    have hr := ((next_level D j.val a a v z).mp h).2 (π j)
    have hmem : observeAt D (level D j.val) a (π j) v ω ∈
        Set.range (observeAt D (level D j.val) a (π j) z) := by
      rw [← hr]
      exact ⟨ω,rfl⟩
    obtain ⟨η,hη⟩ := hmem
    exact ⟨η,hη.symm⟩
  simp only [observeAt,color,hK] at ht ⊢
  simpa only [value_level] using H ht

end
end ryo.Planar.TargetCommonClass433
end Unit18
section Unit19
-- ryo.BagState
open SimpleGraph
open scoped Classical BigOperators
namespace ryo.Planar.BagState

noncomputable def initial {n : ℕ} (G : SimpleGraph (Fin n)) : State G where
  active := Finset.univ
  bag := fun x => {x}
  support := fun x => {x}
  H := G
  marked := ⊥
  surviving := le_refl G
  edge_covered := by
    intro u v huv
    constructor
    · exact Finset.mem_biUnion.mpr ⟨u, Finset.mem_univ _, by simp⟩
    · exact Finset.mem_biUnion.mpr ⟨v, Finset.mem_univ _, by simp⟩
  nonempty := by intro x hx; simp
  disjoint := by
    intro x hx y hy hxy
    simp
    exact hxy
  contained := by intro x hx; rfl
  connected := by
    intro x hx
    apply (SimpleGraph.connected_iff_exists_forall_reachable _).2
    refine ⟨⟨x, by simp⟩, ?_⟩
    intro w
    have heq : (⟨x, by simp⟩ : ↑((↑({x} : Finset (Fin n))) : Set (Fin n))) = w := by
      apply Subtype.ext
      have hw : w.1 = x := by simpa using w.2
      exact hw.symm
    rw [heq]

  marks := bot_le

end ryo.Planar.BagState
end Unit19
section Unit20
-- ryo.StateConflict
open SimpleGraph
namespace ryo.Planar.BagState

/-- Initial singleton supports have no conflicts. -/
theorem initial_supportConflict_eq_bot {n : ℕ}
    (G : SimpleGraph (Fin n)) : (initial G).supportConflict = ⊥ := by
  ext x y
  simp [State.supportConflict, initial]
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

end ryo.TargetCapacity

namespace ryo.Planar.BagState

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

end ryo.Planar.BagState
end Unit68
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

theorem State.cutGap_mass (S : State G) (k B : ℕ) (x : Fin n) :
    (S.cutGap k B).mass x = S.mass x := rfl

end ryo.Planar.BagState
end Unit74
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
 
theorem State.preRound_support (S : State G)
    (τ : ℝ) (k B T : ℕ) (s : Fin T) (x : Fin n) :
    (S.preRound τ k B T s).support x = S.support x := rfl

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

/-- The dyadic interval containing a positive bag mass has its logarithmic
index, so the finite union is an intrinsic per-bag predicate. -/
theorem center_layer_eq_log2 {n : ℕ} {G : SimpleGraph (Fin n)}
    (S : State G) (r A B j : ℕ) {x : Fin n}
    (hx : x ∈ centers S r A B j) :
    j = Nat.log2 (S.mass x) := by
  have ha : x ∈ S.active := (Finset.mem_filter.mp hx).1
  have hlo : 2 ^ j ≤ S.mass x := (Finset.mem_filter.mp hx).2.1
  have hhi : S.mass x < 2 * 2 ^ j := (Finset.mem_filter.mp hx).2.2.1
  have hm : S.mass x ≠ 0 := (active_mass_pos S ha).ne'
  have hfirst : j ≤ Nat.log2 (S.mass x) := (Nat.le_log2 hm).2 hlo
  have hsecond : ¬j + 1 ≤ Nat.log2 (S.mass x) := by
    intro h
    have hp := (Nat.le_log2 hm).1 h
    rw [pow_succ] at hp
    omega
  omega

/-- The globally bounded finite union is exactly the local heavy-witness
test at each active bag's own mass scale. -/
theorem centers_union_eq_local_test {n : ℕ} {G : SimpleGraph (Fin n)}
    (S : State G) (r A B : ℕ) :
    (Finset.range (scaleCount S)).biUnion (centers S r A B) =
      S.active.filter (fun x => HasFourTargets S r A B
        (Nat.log2 (S.mass x)) x) := by
  classical
  ext x
  constructor
  · intro hx
    obtain ⟨j, hj, hxj⟩ := Finset.mem_biUnion.mp hx
    have ha := (Finset.mem_filter.mp hxj).1
    have hw := (Finset.mem_filter.mp hxj).2.2.2
    have heq := center_layer_eq_log2 S r A B j hxj
    exact Finset.mem_filter.mpr ⟨ha, by simpa only [heq] using hw⟩
  · intro hx
    exact eligible_center_is_discarded S r A B
      (Finset.mem_filter.mp hx).1 (Finset.mem_filter.mp hx).2

end ryo.Planar.ExceptionalActualCenters
end Unit91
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

end ryo.CorridorDiameter

namespace ryo.Planar.BagState

end ryo.Planar.BagState
end Unit127
section Unit128
-- ryo.TargetChoiceLocalFiber
open Finset SimpleGraph
open scoped Classical
namespace ryo.Planar.TargetChoice

open ryo.Planar.BagState
open ryo.Planar.ChoiceFamily
open ryo.StableTargets

private theorem within_of_graph_le {V : Type*}
    {A B : SimpleGraph V} {r : ℕ} {x y : V}
    (hAB : A ≤ B) (hxy : within A r x y) : within B r x y := by
  obtain ⟨p, hp⟩ := hxy
  exact ⟨p.mapLe hAB, by simpa only [SimpleGraph.Walk.length_mapLe] using hp⟩

/-- A selected target is reached in at most `r` auxiliary steps followed by
one surviving quotient link. The radius is independent of graph order. -/
theorem highestTarget_within_augmented {n : ℕ}
    {G : SimpleGraph (Fin n)} (S : State G) (r : ℕ)
    (bin : Fin n → ℕ) (bit : ℕ → Bool) (x y : Fin n)
    (hy : y ∈ highestTargets S r bin bit x) :
    within (S.auxiliary ⊔ quotient S.H S.active S.bag) (r + 1) x y := by
  obtain ⟨z, hxz, hzy⟩ := (highestTargets_reachable S r bin bit x y hy).1
  have hxz' : within (S.auxiliary ⊔ quotient S.H S.active S.bag) r x z :=
    within_of_graph_le le_sup_left hxz
  have hzy' : within (S.auxiliary ⊔ quotient S.H S.active S.bag) 1 z y :=
    within_adj (show (S.auxiliary ⊔ quotient S.H S.active S.bag).Adj z y from
      Or.inr hzy)
  exact within_add hxz' hzy'

/-- Every two sources sharing one selected target lie in one bounded
augmented-quotient neighborhood, regardless of how the fiber is labelled. -/
theorem common_highest_target_within {n : ℕ}
    {G : SimpleGraph (Fin n)} (S : State G) (r : ℕ)
    (bin : Fin n → ℕ) (bit : ℕ → Bool) (x x' y : Fin n)
    (hy : y ∈ highestTargets S r bin bit x)
    (hy' : y ∈ highestTargets S r bin bit x') :
    within (S.auxiliary ⊔ quotient S.H S.active S.bag)
      (2 * r + 2) x x' := by
  exact within_mono
    (within_add (highestTarget_within_augmented S r bin bit x y hy)
      (within_symm (highestTarget_within_augmented S r bin bit x' y hy')))
    (by omega)

/-- Equality of nonempty selected target sets confines an entire choice
fiber to diameter `2r+2` in the augmented quotient graph. -/
theorem equal_highest_targets_within {n : ℕ}
    {G : SimpleGraph (Fin n)} (S : State G) (r : ℕ)
    (bin : Fin n → ℕ) (bit : ℕ → Bool) (x x' : Fin n)
    (heq : highestTargets S r bin bit x = highestTargets S r bin bit x')
    (hne : (highestTargets S r bin bit x).Nonempty) :
    within (S.auxiliary ⊔ quotient S.H S.active S.bag)
      (2 * r + 2) x x' := by
  obtain ⟨y, hy⟩ := hne
  exact common_highest_target_within S r bin bit x x' y hy (heq ▸ hy)

/-- Auxiliary conflicts and marked links, as well as every surviving quotient
link, have a connector inside the two original support sets. -/
theorem augmented_edge_realized {n : ℕ}
    {G : SimpleGraph (Fin n)} (S : State G) :
    ryo.CorridorConnected.EdgeRealized
      (S.auxiliary ⊔ quotient S.H S.active S.bag) G
      (fun x => (S.support x : Set (Fin n))) := by
  intro x y hxy
  change S.auxiliary.Adj x y ∨
    (quotient S.H S.active S.bag).Adj x y at hxy
  rcases hxy with haux | hq
  · exact S.auxiliary_edge_realized x y haux
  · right
    obtain ⟨_, hx, hy, u, hu, v, hv, huv⟩ := hq
    exact ⟨u, S.contained x hx hu, v, S.contained y hy hv,
      S.surviving huv⟩

/-- Every bounded augmented-quotient walk lifts to a bounded original walk
when active supports have intrinsic diameter at most `L`. -/
theorem augmented_within_support_walk {n : ℕ}
    {G : SimpleGraph (Fin n)} (S : State G) (L R : ℕ)
    (hdiam : ∀ z ∈ S.active,
      ∀ u v : (S.support z : Set (Fin n)),
        ∃ p : (G.induce (S.support z : Set (Fin n))).Walk u v,
          p.length ≤ L)
    (x y : Fin n)
    (hxy : within (S.auxiliary ⊔ quotient S.H S.active S.bag) R x y)
    (hx : x ∈ S.active)
    (u v : Fin n) (hu : u ∈ S.support x) (hv : v ∈ S.support y) :
    ∃ p : G.Walk u v, p.length ≤ (R + 1) * (L + 1) := by
  let A := S.auxiliary ⊔ quotient S.H S.active S.bag
  have hclosed : ∀ z z', A.Adj z z' → z' ∈ S.active := by
    intro z z' h
    rcases (show S.auxiliary.Adj z z' ∨
      (quotient S.H S.active S.bag).Adj z z' from h) with ha | hq
    · exact (S.auxiliary_adj_active ha).2
    · exact hq.2.2.1
  obtain ⟨p, hp⟩ := hxy
  obtain ⟨q, hq⟩ := ryo.CorridorDiameter.walkPatch_route A G
    (fun z => (S.support z : Set (Fin n)))
    (fun z => z ∈ S.active) L (fun z hz => hdiam z hz)
    hclosed (augmented_edge_realized S) p hx u v hu hv
  let q' : G.Walk u v := q.map (SimpleGraph.Embedding.induce _).toHom
  refine ⟨q', ?_⟩
  calc
    q'.length = q.length := SimpleGraph.Walk.length_map _ q
    _ ≤ (p.length + 1) * (L + 1) := hq
    _ ≤ (R + 1) * (L + 1) := Nat.mul_le_mul_right _ (by omega)

end ryo.Planar.TargetChoice
end Unit128
section Unit129
-- ryo.TargetLocalCandidateScope
open Finset SimpleGraph
open scoped Classical
namespace ryo.Planar.TargetChoice
open ryo.Planar.BagState

/-- Geometric scope of all possible candidates, before looking up the public bit. -/
noncomputable def candidateScope {n : ℕ} {G : SimpleGraph (Fin n)}
    (S : State G) (r : ℕ) (x : Fin n) : Finset (Fin n) :=
  Finset.univ.filter fun t =>
    t ∈ ryo.StableTargets.targets S.auxiliary
      (ryo.Planar.ExceptionalActualCenters.upward S) r x

/-- Local reachability and upward-link correspondence suffice to identify
    the pre-bit candidate scope at one root. -/
theorem candidateScope_local_of_reach_upward
    {n : ℕ} {G G' : SimpleGraph (Fin n)}
    (S : State G) (S' : State G') (r : ℕ)
    (σ : Equiv.Perm (Fin n)) (x : Fin n)
    (hreach : ∀ z,
      ryo.StableTargets.within S.auxiliary r x z ↔
      ryo.StableTargets.within S'.auxiliary r (σ x) (σ z))
    (hup : ∀ z t,
      ryo.StableTargets.within S.auxiliary r x z →
      (ryo.Planar.ExceptionalActualCenters.upward S' (σ z) (σ t) ↔
       ryo.Planar.ExceptionalActualCenters.upward S z t)) :
    ∀ t, t ∈ candidateScope S r x ↔
      σ t ∈ candidateScope S' r (σ x) := by
  intro t
  simp only [candidateScope, Finset.mem_filter, Finset.mem_univ, true_and,
    ryo.StableTargets.targets, Set.mem_setOf_eq]
  constructor
  · rintro ⟨z, hz, hzt⟩
    exact ⟨σ z, (hreach z).1 hz, (hup z t hz).2 hzt⟩
  · rintro ⟨z', hz', hzt'⟩
    let z := σ.symm z'
    have heq : z' = σ z := by simp [z]
    rw [heq] at hz' hzt'
    have hz := (hreach z).2 hz'
    exact ⟨z, hz, (hup z t hz).1 hzt'⟩

/-- To transport upward links from a reachable bag, only its incident
quotient edges, marks and endpoint masses need to agree. No global state
equivariance is assumed. -/
theorem upward_local_of_state_data
    {n : ℕ} {G G' : SimpleGraph (Fin n)}
    (S : State G) (S' : State G') (r : ℕ)
    (σ : Equiv.Perm (Fin n)) (x : Fin n)
    (hquotient : ∀ z t,
      ryo.StableTargets.within S.auxiliary r x z →
      ((quotient S'.H S'.active S'.bag).Adj (σ z) (σ t) ↔
        (quotient S.H S.active S.bag).Adj z t))
    (hmarked : ∀ z t,
      ryo.StableTargets.within S.auxiliary r x z →
      (quotient S.H S.active S.bag).Adj z t →
      (S'.marked.Adj (σ z) (σ t) ↔ S.marked.Adj z t))
    (hmass : ∀ z t,
      ryo.StableTargets.within S.auxiliary r x z →
      (quotient S.H S.active S.bag).Adj z t →
      S'.mass (σ z) = S.mass z ∧ S'.mass (σ t) = S.mass t) :
    ∀ z t,
      ryo.StableTargets.within S.auxiliary r x z →
      (ryo.Planar.ExceptionalActualCenters.upward S' (σ z) (σ t) ↔
        ryo.Planar.ExceptionalActualCenters.upward S z t) := by
  intro z t hz
  by_cases hq : (quotient S.H S.active S.bag).Adj z t
  · obtain ⟨hmz, hmt⟩ := hmass z t hz hq
    simp only [ryo.Planar.ExceptionalActualCenters.upward]
    rw [hquotient z t hz, hmarked z t hz hq, hmz, hmt]
  · have hq' : ¬ (quotient S'.H S'.active S'.bag).Adj (σ z) (σ t) :=
      fun h => hq ((hquotient z t hz).1 h)
    simp [ryo.Planar.ExceptionalActualCenters.upward, hq, hq']

/-- Candidate selection only needs geometry and bins on the bounded scope. -/
theorem candidates_local_scope {n : ℕ} {G G' : SimpleGraph (Fin n)}
    (S : State G) (S' : State G') (r : ℕ)
    (bin bin' : Fin n → ℕ) (bit : ℕ → Bool)
    (σ : Equiv.Perm (Fin n)) (x : Fin n)
    (hscope : ∀ t, t ∈ candidateScope S r x ↔
      σ t ∈ candidateScope S' r (σ x))
    (hbin : ∀ t ∈ candidateScope S r x, bin' (σ t) = bin t) :
    candidates S' r bin' bit (σ x) =
      (candidates S r bin bit x).image σ := by
  classical
  ext t
  let y := σ.symm t
  have ht : t = σ y := by simp [y]
  rw [ht]
  simp only [candidates, Finset.mem_filter,
    Finset.mem_univ, true_and, Finset.mem_image]
  constructor
  · rintro ⟨hgeo, hbit⟩
    have hy : y ∈ candidateScope S r x :=
      (hscope y).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgeo⟩)
    exact ⟨y, ⟨(Finset.mem_filter.mp hy).2,
      by simpa [hbin y hy] using hbit⟩, rfl⟩
  · rintro ⟨z, ⟨hgeo, hbit⟩, heq⟩
    have hzy : z = y := σ.injective heq
    subst z
    have hy : y ∈ candidateScope S r x :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgeo⟩
    exact ⟨(Finset.mem_filter.mp ((hscope y).1 hy)).2,
      by simpa [hbin y hy] using hbit⟩

/-- The highest-bin rule uses bin values only on the candidate scope. -/
theorem highestTargets_local_scope {n : ℕ} {G G' : SimpleGraph (Fin n)}
    (S : State G) (S' : State G') (r : ℕ)
    (bin bin' : Fin n → ℕ) (bit : ℕ → Bool)
    (σ : Equiv.Perm (Fin n)) (x : Fin n)
    (hscope : ∀ t, t ∈ candidateScope S r x ↔
      σ t ∈ candidateScope S' r (σ x))
    (hbin : ∀ t ∈ candidateScope S r x, bin' (σ t) = bin t) :
    highestTargets S' r bin' bit (σ x) =
      (highestTargets S r bin bit x).image σ := by
  classical
  let A := candidates S r bin bit x
  let A' := candidates S' r bin' bit (σ x)
  have hAA : A' = A.image σ := candidates_local_scope S S' r bin bin' bit σ x hscope hbin
  have hb : ∀ t ∈ A, bin' (σ t) = bin t := by
    intro t ht
    exact hbin t (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (Finset.mem_filter.mp ht).2.1⟩)
  by_cases hA : A.Nonempty
  · have hA' : A'.Nonempty := by rw [hAA]; exact hA.image σ
    have himage : A'.image bin' = A.image bin := by
      rw [hAA, Finset.image_image]
      apply Finset.image_congr
      intro t ht
      exact hb t ht
    change (if h : A'.Nonempty then
      A'.filter (fun t => bin' t = (A'.image bin').max' (h.image bin')) else ∅) =
      (if h : A.Nonempty then
      A.filter (fun t => bin t = (A.image bin).max' (h.image bin)) else ∅).image σ
    rw [dif_pos hA', dif_pos hA]
    simp only [hAA, Finset.filter_image]
    have himage' : (A.image σ).image bin' = A.image bin := by
      simpa only [hAA] using himage
    congr 1
    apply Finset.filter_congr
    intro t ht
    simp only [hb t ht, himage']
  · have hA' : ¬ A'.Nonempty := by rw [hAA]; simpa using hA
    simp [highestTargets, A, A', hA, hA']

/-- A one-root selection statement in terms of the actual state data read
inside the bounded auxiliary neighborhood. The hypotheses are local in that
neighborhood, but obtaining them from an original rooted graph ball remains
the separate state-readability step. -/
theorem highestTargets_local_of_state_data
    {n : ℕ} {G G' : SimpleGraph (Fin n)}
    (S : State G) (S' : State G') (r : ℕ)
    (bin bin' : Fin n → ℕ) (bit : ℕ → Bool)
    (σ : Equiv.Perm (Fin n)) (x : Fin n)
    (hreach : ∀ z,
      ryo.StableTargets.within S.auxiliary r x z ↔
      ryo.StableTargets.within S'.auxiliary r (σ x) (σ z))
    (hquotient : ∀ z t,
      ryo.StableTargets.within S.auxiliary r x z →
      ((quotient S'.H S'.active S'.bag).Adj (σ z) (σ t) ↔
        (quotient S.H S.active S.bag).Adj z t))
    (hmarked : ∀ z t,
      ryo.StableTargets.within S.auxiliary r x z →
      (quotient S.H S.active S.bag).Adj z t →
      (S'.marked.Adj (σ z) (σ t) ↔ S.marked.Adj z t))
    (hmass : ∀ z t,
      ryo.StableTargets.within S.auxiliary r x z →
      (quotient S.H S.active S.bag).Adj z t →
      S'.mass (σ z) = S.mass z ∧ S'.mass (σ t) = S.mass t)
    (hbin : ∀ t ∈ candidateScope S r x, bin' (σ t) = bin t) :
    highestTargets S' r bin' bit (σ x) =
      (highestTargets S r bin bit x).image σ := by
  have hup := upward_local_of_state_data S S' r σ x
    hquotient hmarked hmass
  have hscope := candidateScope_local_of_reach_upward S S' r σ x
    hreach hup
  exact highestTargets_local_scope S S' r bin bin' bit σ x hscope hbin

/-- The auxiliary reachability hypothesis above follows from edge agreement
only at sources in either bounded auxiliary ball. -/
theorem highestTargets_local_of_local_edges
    {n : ℕ} {G G' : SimpleGraph (Fin n)}
    (S : State G) (S' : State G') (r : ℕ)
    (bin bin' : Fin n → ℕ) (bit : ℕ → Bool)
    (σ : Equiv.Perm (Fin n)) (x : Fin n)
    (haux : ∀ a b,
      (ryo.StableTargets.within S.auxiliary r x a ∨
       ryo.StableTargets.within S'.auxiliary r (σ x) (σ a)) →
      (S'.auxiliary.Adj (σ a) (σ b) ↔ S.auxiliary.Adj a b))
    (hquotient : ∀ z t,
      ryo.StableTargets.within S.auxiliary r x z →
      ((quotient S'.H S'.active S'.bag).Adj (σ z) (σ t) ↔
        (quotient S.H S.active S.bag).Adj z t))
    (hmarked : ∀ z t,
      ryo.StableTargets.within S.auxiliary r x z →
      (quotient S.H S.active S.bag).Adj z t →
      (S'.marked.Adj (σ z) (σ t) ↔ S.marked.Adj z t))
    (hmass : ∀ z t,
      ryo.StableTargets.within S.auxiliary r x z →
      (quotient S.H S.active S.bag).Adj z t →
      S'.mass (σ z) = S.mass z ∧ S'.mass (σ t) = S.mass t)
    (hbin : ∀ t ∈ candidateScope S r x, bin' (σ t) = bin t) :
    highestTargets S' r bin' bit (σ x) =
      (highestTargets S r bin bit x).image σ := by
  have hreach : ∀ z,
      ryo.StableTargets.within S.auxiliary r x z ↔
      ryo.StableTargets.within S'.auxiliary r (σ x) (σ z) := by
    intro z
    exact within_equiv_of_local_edges S.auxiliary S'.auxiliary σ x z haux
  exact highestTargets_local_of_state_data S S' r bin bin' bit σ x
    hreach hquotient hmarked hmass hbin

/-- Eligibility is local once the pre-discard candidate scope and the
    post-discard active status of the source are known. -/
theorem eligibleZeroSources_local_at {n : ℕ} {G G' : SimpleGraph (Fin n)}
    (Q : State G) (Q' : State G') (Z : State G) (Z' : State G')
    (r : ℕ) (bin bin' : Fin n → ℕ) (bit : ℕ → Bool)
    (σ : Equiv.Perm (Fin n)) (x : Fin n)
    (hscope : ∀ t, t ∈ candidateScope Q r x ↔
      σ t ∈ candidateScope Q' r (σ x))
    (hbin : ∀ t ∈ candidateScope Q r x, bin' (σ t) = bin t)
    (hrootbin : bin' (σ x) = bin x)
    (hactive : σ x ∈ Z'.active ↔ x ∈ Z.active) :
    σ x ∈ eligibleZeroSources Q' Z' r bin' bit ↔
      x ∈ eligibleZeroSources Q Z r bin bit := by
  have hc := candidates_local_scope Q Q' r bin bin' bit σ x hscope hbin
  simp only [eligibleZeroSources, Finset.mem_filter, hc, hactive, hrootbin]
  simp

end ryo.Planar.TargetChoice
end Unit129
section Unit130
-- ryo.TargetLocalPhysicalView
open Finset SimpleGraph
open scoped Classical
namespace ryo.Planar.TargetChoice
open ryo.Planar.BagState

/-- Finite physical state data on a set of bag labels. The two permutations
    act separately on original vertices and active bag labels. -/
structure PhysicalViewOn {n : ℕ} {G G' : SimpleGraph (Fin n)}
    (S : State G) (S' : State G')
    (σ τ : Equiv.Perm (Fin n)) (W : Finset (Fin n)) : Prop where
  active : ∀ a ∈ W, (τ a ∈ S'.active ↔ a ∈ S.active)
  bag : ∀ a ∈ W, S'.bag (τ a) = (S.bag a).image σ
  support : ∀ a ∈ W, S'.support (τ a) = (S.support a).image σ
  marked : ∀ a ∈ W, ∀ b ∈ W,
    (S'.marked.Adj (τ a) (τ b) ↔ S.marked.Adj a b)
  surviving : ∀ a ∈ W, ∀ b ∈ W,
    ∀ u ∈ S.bag a, ∀ v ∈ S.bag b,
      (S'.H.Adj (σ u) (σ v) ↔ S.H.Adj u v)
  mass : ∀ a ∈ W, S'.mass (τ a) = S.mass a

/-- Auxiliary adjacency is determined by the finite physical view at its
    two bag labels; no state data outside W are required. -/
theorem PhysicalViewOn.auxiliary_adj
    {n : ℕ} {G G' : SimpleGraph (Fin n)}
    {S : State G} {S' : State G'}
    {σ τ : Equiv.Perm (Fin n)} {W : Finset (Fin n)}
    (V : PhysicalViewOn S S' σ τ W)
    {a b : Fin n} (ha : a ∈ W) (hb : b ∈ W) :
    (S'.auxiliary.Adj (τ a) (τ b) ↔ S.auxiliary.Adj a b) := by
  have hs : Disjoint (S'.support (τ a)) (S'.support (τ b)) ↔
      Disjoint (S.support a) (S.support b) := by
    rw [V.support a ha, V.support b hb]
    exact Finset.disjoint_image σ.injective
  change ((τ a ≠ τ b ∧ τ a ∈ S'.active ∧ τ b ∈ S'.active ∧
      ¬ Disjoint (S'.support (τ a)) (S'.support (τ b))) ∨
      S'.marked.Adj (τ a) (τ b)) ↔
    ((a ≠ b ∧ a ∈ S.active ∧ b ∈ S.active ∧
      ¬ Disjoint (S.support a) (S.support b)) ∨
      S.marked.Adj a b)
  simp only [τ.injective.ne_iff, V.active a ha, V.active b hb,
    hs, V.marked a ha b hb]

/-- Quotient adjacency needs original H adjacency only between vertices
    in the two inspected bags. -/
theorem PhysicalViewOn.quotient_adj
    {n : ℕ} {G G' : SimpleGraph (Fin n)}
    {S : State G} {S' : State G'}
    {σ τ : Equiv.Perm (Fin n)} {W : Finset (Fin n)}
    (V : PhysicalViewOn S S' σ τ W)
    {a b : Fin n} (ha : a ∈ W) (hb : b ∈ W) :
    (quotient S'.H S'.active S'.bag).Adj (τ a) (τ b) ↔
      (quotient S.H S.active S.bag).Adj a b := by
  change (τ a ≠ τ b ∧ τ a ∈ S'.active ∧ τ b ∈ S'.active ∧
    ∃ u ∈ S'.bag (τ a), ∃ v ∈ S'.bag (τ b), S'.H.Adj u v) ↔
    (a ≠ b ∧ a ∈ S.active ∧ b ∈ S.active ∧
    ∃ u ∈ S.bag a, ∃ v ∈ S.bag b, S.H.Adj u v)
  rw [V.bag a ha, V.bag b hb]
  simp only [τ.injective.ne_iff, V.active a ha, V.active b hb]
  constructor
  · rintro ⟨hne, hxa, hxb, u, hu, v, hv, huv⟩
    obtain ⟨u₀, hu₀, rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨v₀, hv₀, rfl⟩ := Finset.mem_image.mp hv
    exact ⟨hne, hxa, hxb, u₀, hu₀, v₀, hv₀,
      (V.surviving a ha b hb u₀ hu₀ v₀ hv₀).1 huv⟩
  · rintro ⟨hne, hxa, hxb, u, hu, v, hv, huv⟩
    exact ⟨hne, hxa, hxb, σ u,
      Finset.mem_image.mpr ⟨u, hu, rfl⟩, σ v,
      Finset.mem_image.mpr ⟨v, hv, rfl⟩,
      (V.surviving a ha b hb u hu v hv).2 huv⟩

private theorem transport_walk_from_view
    {n r : ℕ} (A B : SimpleGraph (Fin n))
    (τ : Equiv.Perm (Fin n)) (root : Fin n)
    (hstep : ∀ a b,
      ryo.StableTargets.within A r root a →
      A.Adj a b → B.Adj (τ a) (τ b))
    {a b : Fin n} (p : A.Walk a b) (k : ℕ)
    (hprefix : ryo.StableTargets.within A k root a)
    (hbudget : k + p.length ≤ r) :
    ∃ q : B.Walk (τ a) (τ b), q.length = p.length := by
  induction p generalizing k with
  | nil => exact ⟨.nil, rfl⟩
  | @cons a b c hab p ih =>
      have hk : k ≤ r := by simpa using le_trans (Nat.le_add_right k _) hbudget
      have hroot : ryo.StableTargets.within A r root a :=
        ryo.StableTargets.within_mono hprefix hk
      have hnext : ryo.StableTargets.within A (k + 1) root b :=
        ryo.StableTargets.within_add hprefix
          (ryo.StableTargets.within_adj hab)
      have hbudget' : (k + 1) + p.length ≤ r := by
        simpa [SimpleGraph.Walk.length_cons, Nat.add_assoc, Nat.add_comm,
          Nat.add_left_comm] using hbudget
      obtain ⟨q, hq⟩ := ih (k + 1) hnext hbudget'
      exact ⟨.cons (hstep a b hroot hab) q, by simp [hq]⟩

/-- A finite view over both radius-(r+1) auxiliary balls supplies exactly
    the local auxiliary-edge premise used by the candidate decoder. -/
theorem PhysicalViewOn.local_auxiliary_edges
    {n r : ℕ} {G G' : SimpleGraph (Fin n)}
    {S : State G} {S' : State G'}
    {σ τ : Equiv.Perm (Fin n)} {W : Finset (Fin n)}
    (V : PhysicalViewOn S S' σ τ W) (x : Fin n)
    (hcover : ∀ a,
      (ryo.StableTargets.within S.auxiliary (r+1) x a ∨
       ryo.StableTargets.within S'.auxiliary (r+1) (τ x) (τ a)) →
      a ∈ W) :
    ∀ a b,
      (ryo.StableTargets.within S.auxiliary r x a ∨
       ryo.StableTargets.within S'.auxiliary r (τ x) (τ a)) →
      (S'.auxiliary.Adj (τ a) (τ b) ↔ S.auxiliary.Adj a b) := by
  intro a b hsrc
  have ha : a ∈ W := hcover a (hsrc.elim
    (fun h => Or.inl (ryo.StableTargets.within_mono h (by omega)))
    (fun h => Or.inr (ryo.StableTargets.within_mono h (by omega))))
  have hforward : ∀ c d,
      ryo.StableTargets.within S.auxiliary r x c →
      S.auxiliary.Adj c d → S'.auxiliary.Adj (τ c) (τ d) := by
    intro c d hc hcd
    have hcW : c ∈ W := hcover c (Or.inl
      (ryo.StableTargets.within_mono hc (by omega)))
    have hdW : d ∈ W := hcover d (Or.inl
      (ryo.StableTargets.within_add hc
        (ryo.StableTargets.within_adj hcd)))
    exact (V.auxiliary_adj hcW hdW).2 hcd
  have hbackward : ∀ c d,
      ryo.StableTargets.within S'.auxiliary r (τ x) c →
      S'.auxiliary.Adj c d → S.auxiliary.Adj (τ.symm c) (τ.symm d) := by
    intro c d hc hcd
    have hcW : τ.symm c ∈ W := hcover (τ.symm c) (Or.inr
      (by simpa using (ryo.StableTargets.within_mono hc (by omega))))
    have hdB : ryo.StableTargets.within S'.auxiliary (r+1) (τ x) d :=
      ryo.StableTargets.within_add hc
        (ryo.StableTargets.within_adj hcd)
    have hdW : τ.symm d ∈ W := hcover (τ.symm d) (Or.inr
      (by simpa using hdB))
    simpa using (V.auxiliary_adj hcW hdW).1 (by simpa using hcd)
  have hreach (c : Fin n) :
      ryo.StableTargets.within S.auxiliary r x c ↔
      ryo.StableTargets.within S'.auxiliary r (τ x) (τ c) := by
    constructor
    · rintro ⟨p, hp⟩
      obtain ⟨q, hq⟩ := transport_walk_from_view S.auxiliary S'.auxiliary τ x
        hforward p 0 (ryo.StableTargets.within_refl S.auxiliary x)
        (by simpa using hp)
      exact ⟨q, by rw [hq]; exact hp⟩
    · rintro ⟨p, hp⟩
      obtain ⟨q, hq⟩ := transport_walk_from_view S'.auxiliary S.auxiliary τ.symm
        (τ x) hbackward p 0
        (ryo.StableTargets.within_refl S'.auxiliary (τ x))
        (by simpa using hp)
      have h : ryo.StableTargets.within S.auxiliary r
          (τ.symm (τ x)) (τ.symm (τ c)) :=
        ⟨q, by rw [hq]; exact hp⟩
      simpa using h
  have haA : ryo.StableTargets.within S.auxiliary r x a :=
    hsrc.elim id (hreach a).2
  have haB : ryo.StableTargets.within S'.auxiliary r (τ x) (τ a) :=
    (hreach a).1 haA
  constructor
  · intro hab
    have hb : b ∈ W := hcover b (Or.inr
      (ryo.StableTargets.within_add haB
        (ryo.StableTargets.within_adj hab)))
    exact (V.auxiliary_adj ha hb).1 hab
  · intro hab
    have hb : b ∈ W := hcover b (Or.inl
      (ryo.StableTargets.within_add haA
        (ryo.StableTargets.within_adj hab)))
    exact (V.auxiliary_adj ha hb).2 hab

end ryo.Planar.TargetChoice
end Unit130
section Unit131
-- ryo.TargetLocalSmallSources
open Finset SimpleGraph
open scoped Classical BigOperators
namespace ryo.Planar.TargetChoice
open ryo.Planar.BagState

/-- The actual small-group decision is local once both complete equal-choice
    fibers and every selected target lie in the physical view. -/
theorem PhysicalViewOn.smallSources_local_at
    {n : ℕ} {G G' : SimpleGraph (Fin n)}
    {Q : State G} {Q' : State G'}
    {σ τ : Equiv.Perm (Fin n)} {W Wdec : Finset (Fin n)}
    (V : PhysicalViewOn Q Q' σ τ W)
    (hsub : Wdec ⊆ W)
    (R R' : Finset (Fin n))
    (choice choice' : Fin n → Finset (Fin n))
    (ρ : ℝ) (F : ℕ)
    (hR : ∀ z ∈ Wdec, τ z ∈ R' ↔ z ∈ R)
    (hchoice : ∀ z ∈ Wdec, choice' (τ z) = (choice z).image τ)
    (x : Fin n) (hxW : x ∈ Wdec)
    (hleft : ∀ z ∈ R, choice z = choice x → z ∈ Wdec)
    (hright : ∀ z' ∈ R', choice' z' = choice' (τ x) → τ.symm z' ∈ Wdec)
    (htargets : ∀ t ∈ choice x, t ∈ W) :
    τ x ∈ smallSources Q' R' choice' ρ F ↔
      x ∈ smallSources Q R choice ρ F := by
  have hfib : R'.filter (fun z' => choice' z' = choice' (τ x)) =
      (R.filter (fun z => choice z = choice x)).image τ := by
    ext y
    let z := τ.symm y
    have hy : y = τ z := by simp [z]
    rw [hy]
    simp only [Finset.mem_filter, Finset.mem_image]
    constructor
    · rintro ⟨hyR, hyChoice⟩
      have hzW : z ∈ Wdec := hright (τ z) hyR hyChoice |> (by simpa using ·)
      have hzR : z ∈ R := (hR z hzW).1 hyR
      have hzChoice : choice z = choice x := by
        rw [hchoice z hzW, hchoice x hxW] at hyChoice
        exact Finset.image_inj τ.injective |>.mp hyChoice
      exact ⟨z, ⟨hzR, hzChoice⟩, rfl⟩
    · rintro ⟨v, ⟨hvR, hvChoice⟩, heq⟩
      have hvz : v = z := τ.injective heq
      subst v
      have hzW : z ∈ Wdec := hleft z hvR hvChoice
      exact ⟨(hR z hzW).2 hvR, by
        rw [hchoice z hzW, hchoice x hxW, hvChoice]⟩
  have hsum : (∑ y ∈ R'.filter (fun z => choice' z = choice' (τ x)), Q'.mass y) =
      ∑ z ∈ R.filter (fun z => choice z = choice x), Q.mass z := by
    rw [hfib, Finset.sum_image]
    · apply Finset.sum_congr rfl
      intro z hz
      exact V.mass z (hsub (hleft z (Finset.mem_filter.mp hz).1
        (Finset.mem_filter.mp hz).2))
    · exact fun _ _ _ _ h => τ.injective h
  have hmin : minTargetMass Q' (choice' (τ x)) =
      minTargetMass Q (choice x) := by
    rw [hchoice x hxW]
    by_cases hne : (choice x).Nonempty
    · have hne' : ((choice x).image τ).Nonempty := hne.image τ
      simp only [minTargetMass, dif_pos hne, dif_pos hne']
      congr 1
      ext m
      simp only [Finset.mem_image]
      constructor
      · rintro ⟨y, ⟨z, hz, rfl⟩, rfl⟩
        exact ⟨z, hz, (V.mass z (htargets z hz)).symm⟩
      · rintro ⟨z, hz, rfl⟩
        exact ⟨τ z, ⟨z, hz, rfl⟩, V.mass z (htargets z hz)⟩
    · have hne' : ¬ ((choice x).image τ).Nonempty := by simpa using hne
      simp [minTargetMass, hne, hne']
  simp only [smallSources, Finset.mem_filter]
  rw [hR x hxW, hsum, hmin]

end ryo.Planar.TargetChoice
end Unit131
section Unit132
-- ryo.TargetLocalPhysicalCandidateBridge
open Finset SimpleGraph
open scoped Classical
namespace ryo.Planar.TargetChoice
open ryo.Planar.BagState

/-- The finite physical view covers both auxiliary balls and their incident
    quotient neighbors. This is enough for the highest-target rule at one root. -/
theorem PhysicalViewOn.highestTargets_local
    {n r : ℕ} {G G' : SimpleGraph (Fin n)}
    {S : State G} {S' : State G'}
    {σ τ : Equiv.Perm (Fin n)} {W : Finset (Fin n)}
    (V : PhysicalViewOn S S' σ τ W) (x : Fin n)
    (hcoverAux : ∀ a,
      (ryo.StableTargets.within S.auxiliary (r+1) x a ∨
       ryo.StableTargets.within S'.auxiliary (r+1) (τ x) (τ a)) →
      a ∈ W)
    (hcoverQuot : ∀ z t,
      (ryo.StableTargets.within S.auxiliary r x z ∨
       ryo.StableTargets.within S'.auxiliary r (τ x) (τ z)) →
      ((quotient S.H S.active S.bag).Adj z t ∨
       (quotient S'.H S'.active S'.bag).Adj (τ z) (τ t)) →
      t ∈ W)
    (bin bin' : Fin n → ℕ) (bit : ℕ → Bool)
    (hbin : ∀ t ∈ candidateScope S r x, bin' (τ t) = bin t) :
    highestTargets S' r bin' bit (τ x) =
      (highestTargets S r bin bit x).image τ := by
  have haux := V.local_auxiliary_edges x hcoverAux
  have hsource (z : Fin n)
      (hz : ryo.StableTargets.within S.auxiliary r x z) : z ∈ W :=
    hcoverAux z (Or.inl (ryo.StableTargets.within_mono hz (by omega)))
  have hquotient : ∀ z t,
      ryo.StableTargets.within S.auxiliary r x z →
      ((quotient S'.H S'.active S'.bag).Adj (τ z) (τ t) ↔
        (quotient S.H S.active S.bag).Adj z t) := by
    intro z t hz
    by_cases h : (quotient S.H S.active S.bag).Adj z t ∨
        (quotient S'.H S'.active S'.bag).Adj (τ z) (τ t)
    · exact V.quotient_adj (hsource z hz)
        (hcoverQuot z t (Or.inl hz) h)
    · obtain ⟨hleft, hright⟩ := not_or.mp h
      exact iff_of_false hright hleft
  have hmarked : ∀ z t,
      ryo.StableTargets.within S.auxiliary r x z →
      (quotient S.H S.active S.bag).Adj z t →
      (S'.marked.Adj (τ z) (τ t) ↔ S.marked.Adj z t) := by
    intro z t hz hqt
    exact V.marked z (hsource z hz) t
      (hcoverQuot z t (Or.inl hz) (Or.inl hqt))
  have hmass : ∀ z t,
      ryo.StableTargets.within S.auxiliary r x z →
      (quotient S.H S.active S.bag).Adj z t →
      S'.mass (τ z) = S.mass z ∧ S'.mass (τ t) = S.mass t := by
    intro z t hz hqt
    exact ⟨V.mass z (hsource z hz),
      V.mass t (hcoverQuot z t (Or.inl hz) (Or.inl hqt))⟩
  exact highestTargets_local_of_local_edges S S' r bin bin' bit τ x
    haux hquotient hmarked hmass hbin

end ryo.Planar.TargetChoice
end Unit132
section Unit134
-- ryo.TargetInitialPhysicalView
open Finset SimpleGraph
open scoped Classical
namespace ryo.Planar.TargetChoice
open ryo.Planar.BagState

private theorem official_adj_iff_local {n : ℕ} (g : AtlasA.Graph n)
    (hg : AtlasA.simple g) (u v : Fin n) :
    (ryo.PlaneDrawingBridge.graph g).Adj u v ↔ g u v = true := by
  rw [ryo.PlaneDrawingBridge.graph, SimpleGraph.fromRel_adj]
  constructor
  · rintro ⟨_, h | h⟩
    · exact h
    · simpa [hg.2 u v] using h
  · intro h
    refine ⟨?_, Or.inl h⟩
    intro huv
    subst v
    simp [hg.1 u] at h

/-- An official rooted-ball witness gives a finite physical view of the
    initial singleton-bag states, including their original degree masses. -/
theorem initial_physical_view_of_nearRoot_witness
    {n r : ℕ} (g h : AtlasA.Graph n)
    (hg : AtlasA.simple g) (hh : AtlasA.simple h)
    (u v : Fin n) (σ : Equiv.Perm (Fin n))
    (hroot : σ u = v)
    (hball : ∀ x, TCS500.Full.D.inBall g (r+1) u x ↔
      TCS500.Full.D.inBall h (r+1) v (σ x))
    (hadj : ∀ x y, TCS500.Full.D.inBall g (r+1) u x →
      TCS500.Full.D.inBall g (r+1) u y → g x y = h (σ x) (σ y)) :
    PhysicalViewOn (initial (ryo.PlaneDrawingBridge.graph g))
      (initial (ryo.PlaneDrawingBridge.graph h)) σ σ
      (Finset.univ.filter fun a => TCS500.Full.D.inBall g r u a) := by
  classical
  let A := ryo.PlaneDrawingBridge.graph g
  let B := ryo.PlaneDrawingBridge.graph h
  let W : Finset (Fin n) := Finset.univ.filter fun a => TCS500.Full.D.inBall g r u a
  have hball' (a : Fin n) :
      ryo.StableTargets.within A (r+1) u a ↔
      ryo.StableTargets.within B (r+1) (σ u) (σ a) := by
    rw [hroot]
    exact (official_inBall_iff_simple_within g hg (r+1) u a).symm.trans
      ((hball a).trans (official_inBall_iff_simple_within h hh (r+1) v (σ a)))
  have hadj' (a b : Fin n)
      (ha : ryo.StableTargets.within A (r+1) u a)
      (hb : ryo.StableTargets.within A (r+1) u b) :
      B.Adj (σ a) (σ b) ↔ A.Adj a b := by
    have ha' := (official_inBall_iff_simple_within g hg (r+1) u a).2 ha
    have hb' := (official_inBall_iff_simple_within g hg (r+1) u b).2 hb
    rw [official_adj_iff_local h hh (σ a) (σ b),
      official_adj_iff_local g hg a b]
    simpa only [hadj a b ha' hb']
  have hwalk := (local_edges_of_nearRoot_ball A B σ u hball' hadj').2
  have hinc (a : Fin n) (ha : a ∈ W) (b : Fin n) :
      B.Adj (σ a) (σ b) ↔ A.Adj a b := by
    have haR : ryo.StableTargets.within A r u a :=
      (official_inBall_iff_simple_within g hg r u a).1
        (Finset.mem_filter.mp ha).2
    have haB : ryo.StableTargets.within B r (σ u) (σ a) := (hwalk a).1 haR
    have haPlus := ryo.StableTargets.within_mono haR (by omega : r ≤ r+1)
    constructor
    · intro hab
      have hbB : ryo.StableTargets.within B (r+1) (σ u) (σ b) :=
        ryo.StableTargets.within_add haB
          (ryo.StableTargets.within_adj hab)
      exact (hadj' a b haPlus ((hball' b).2 hbB)).1 hab
    · intro hab
      have hbA : ryo.StableTargets.within A (r+1) u b :=
        ryo.StableTargets.within_add haR
          (ryo.StableTargets.within_adj hab)
      exact (hadj' a b haPlus hbA).2 hab
  have hdegree (a : Fin n) (ha : a ∈ W) : B.degree (σ a) = A.degree a := by
    have hnbr : B.neighborFinset (σ a) = (A.neighborFinset a).image σ := by
      ext b
      let c := σ.symm b
      have hb : b = σ c := by simp [c]
      rw [hb]
      simp only [SimpleGraph.mem_neighborFinset, Finset.mem_image]
      constructor
      · intro h
        exact ⟨c, (hinc a ha c).1 h, rfl⟩
      · rintro ⟨d, hd, hdc⟩
        have heq : d = c := σ.injective hdc
        subst d
        exact (hinc a ha c).2 hd
    rw [← B.card_neighborFinset_eq_degree, ← A.card_neighborFinset_eq_degree,
      hnbr, Finset.card_image_of_injective _ σ.injective]
  constructor
  · intro a ha; simp [initial]
  · intro a ha; simp [initial]
  · intro a ha; simp [initial]
  · intro a ha b hb; simp [initial]
  · intro a ha b hb p hp q hq
    have hpa : p = a := by simpa [initial] using hp
    have hqb : q = b := by simpa [initial] using hq
    subst p; subst q
    exact hinc a ha b
  · intro a ha
    simp only [State.mass, initial, Finset.sum_singleton]
    rw [hdegree a ha]

end ryo.Planar.TargetChoice
end Unit134
section Unit135
-- ryo.TargetLocalCutLinksView
open Finset SimpleGraph
open scoped Classical
namespace ryo.Planar.TargetChoice
open ryo.Planar.BagState

/-- Cutting links preserves a finite physical view if the cut decisions agree
    on inspected bag pairs. Inspected labels are active, as is automatic for
    vertices in an auxiliary ball around an active root. -/
theorem PhysicalViewOn.cutLinks
    {n : ℕ} {G G' : SimpleGraph (Fin n)}
    {S : State G} {S' : State G'}
    {σ τ : Equiv.Perm (Fin n)} {W : Finset (Fin n)}
    (V : PhysicalViewOn S S' σ τ W)
    (hactive : ∀ a ∈ W, a ∈ S.active)
    (K K' : Set (Sym2 (Fin n)))
    (hcut : ∀ a ∈ W, ∀ b ∈ W,
      s(τ a, τ b) ∈ K' ↔ s(a,b) ∈ K) :
    PhysicalViewOn (S.cutLinks K) (S'.cutLinks K') σ τ W := by
  constructor
  · intro a ha
    exact V.active a ha
  · intro a ha
    exact V.bag a ha
  · intro a ha
    exact V.support a ha
  · intro a ha b hb
    change (S'.marked.deleteEdges K').Adj (τ a) (τ b) ↔
      (S.marked.deleteEdges K).Adj a b
    simp only [SimpleGraph.deleteEdges_adj, V.marked a ha b hb, hcut a ha b hb]
  · intro a ha b hb u hu v hv
    change (S'.H.deleteEdges (cutLinksEdges S' K')).Adj (σ u) (σ v) ↔
      (S.H.deleteEdges (cutLinksEdges S K)).Adj u v
    have ha' : τ a ∈ S'.active := (V.active a ha).2 (hactive a ha)
    have hb' : τ b ∈ S'.active := (V.active b hb).2 (hactive b hb)
    have hu' : σ u ∈ S'.bag (τ a) := by
      rw [V.bag a ha]
      exact Finset.mem_image.mpr ⟨u, hu, rfl⟩
    have hv' : σ v ∈ S'.bag (τ b) := by
      rw [V.bag b hb]
      exact Finset.mem_image.mpr ⟨v, hv, rfl⟩
    rw [SimpleGraph.deleteEdges_adj, SimpleGraph.deleteEdges_adj,
      V.surviving a ha b hb u hu v hv,
      S.cutLinksEdges_iff K (hactive a ha) (hactive b hb) hu hv,
      S'.cutLinksEdges_iff K' ha' hb' hu' hv', hcut a ha b hb]
  · intro a ha
    exact V.mass a ha

end ryo.Planar.TargetChoice
end Unit135
section Unit136
-- ryo.TargetLocalDiscardView
open Finset SimpleGraph
open scoped Classical
namespace ryo.Planar.TargetChoice
open ryo.Planar.BagState

private theorem discard_covered_iff {n : ℕ} {G : SimpleGraph (Fin n)}
    (S : State G) (R : Finset (Fin n))
    (a : Fin n) (ha : a ∈ S.active) (u : Fin n) (hu : u ∈ S.bag a) :
    u ∈ (S.active \ R).biUnion S.bag ↔ a ∉ R := by
  constructor
  · intro hc
    obtain ⟨b, hb, hub⟩ := Finset.mem_biUnion.mp hc
    have hab := S.bag_unique ha (Finset.mem_sdiff.mp hb).1 hu hub
    subst b
    exact (Finset.mem_sdiff.mp hb).2
  · intro hR
    exact Finset.mem_biUnion.mpr
      ⟨a, Finset.mem_sdiff.mpr ⟨ha, hR⟩, hu⟩

/-- Discard preserves a finite physical view when the inspected bags are
    active and the two discard sets agree there. No membership information
    about discarded bags outside the view is needed. -/
theorem PhysicalViewOn.discard
    {n : ℕ} {G G' : SimpleGraph (Fin n)}
    {S : State G} {S' : State G'}
    {σ τ : Equiv.Perm (Fin n)} {W : Finset (Fin n)}
    (V : PhysicalViewOn S S' σ τ W)
    (hactive : ∀ a ∈ W, a ∈ S.active)
    (R R' : Finset (Fin n))
    (hdiscard : ∀ a ∈ W, τ a ∈ R' ↔ a ∈ R) :
    PhysicalViewOn (S.discard R) (S'.discard R') σ τ W := by
  constructor
  · intro a ha
    simp only [State.discard_active, Finset.mem_sdiff]
    exact and_congr (V.active a ha) (not_congr (hdiscard a ha))
  · intro a ha
    exact V.bag a ha
  · intro a ha
    exact V.support a ha
  · intro a ha b hb
    change (S'.marked.Adj (τ a) (τ b) ∧
      τ a ∈ S'.active \ R' ∧ τ b ∈ S'.active \ R') ↔
      (S.marked.Adj a b ∧ a ∈ S.active \ R ∧ b ∈ S.active \ R)
    simp only [Finset.mem_sdiff, V.marked a ha b hb,
      V.active a ha, V.active b hb, hdiscard a ha, hdiscard b hb]
  · intro a ha b hb u hu v hv
    change (S'.H.Adj (σ u) (σ v) ∧
      σ u ∈ (S'.active \ R').biUnion S'.bag ∧
      σ v ∈ (S'.active \ R').biUnion S'.bag) ↔
      (S.H.Adj u v ∧
      u ∈ (S.active \ R).biUnion S.bag ∧
      v ∈ (S.active \ R).biUnion S.bag)
    have ha' : τ a ∈ S'.active := (V.active a ha).2 (hactive a ha)
    have hb' : τ b ∈ S'.active := (V.active b hb).2 (hactive b hb)
    have hu' : σ u ∈ S'.bag (τ a) := by
      rw [V.bag a ha]
      exact Finset.mem_image.mpr ⟨u, hu, rfl⟩
    have hv' : σ v ∈ S'.bag (τ b) := by
      rw [V.bag b hb]
      exact Finset.mem_image.mpr ⟨v, hv, rfl⟩
    rw [discard_covered_iff S' R' (τ a) ha' (σ u) hu',
      discard_covered_iff S' R' (τ b) hb' (σ v) hv',
      discard_covered_iff S R a (hactive a ha) u hu,
      discard_covered_iff S R b (hactive b hb) v hv,
      V.surviving a ha b hb u hu v hv,
      hdiscard a ha, hdiscard b hb]
  · intro a ha
    exact V.mass a ha

/-- Comparable marking uses only inspected quotient edges and endpoint
    masses, so it requires no closure or global marking hypothesis. -/
theorem PhysicalViewOn.markComparable
    {n : ℕ} {G G' : SimpleGraph (Fin n)}
    {S : State G} {S' : State G'}
    {σ τ : Equiv.Perm (Fin n)} {W : Finset (Fin n)}
    (V : PhysicalViewOn S S' σ τ W) (k : ℕ) :
    PhysicalViewOn (S.markComparable k) (S'.markComparable k) σ τ W := by
  constructor
  · intro a ha
    exact V.active a ha
  · intro a ha
    exact V.bag a ha
  · intro a ha
    exact V.support a ha
  · intro a ha b hb
    change ((quotient S'.H S'.active S'.bag).Adj (τ a) (τ b) ∧
      S'.mass (τ a) ≤ S'.mass (τ b) * 2 ^ k ∧
      S'.mass (τ b) ≤ S'.mass (τ a) * 2 ^ k) ↔
      ((quotient S.H S.active S.bag).Adj a b ∧
      S.mass a ≤ S.mass b * 2 ^ k ∧
      S.mass b ≤ S.mass a * 2 ^ k)
    rw [V.quotient_adj ha hb, V.mass a ha, V.mass b hb]
  · intro a ha b hb u hu v hv
    exact V.surviving a ha b hb u hu v hv
  · intro a ha
    exact V.mass a ha

end ryo.Planar.TargetChoice
end Unit136
section Unit137
-- ryo.TargetLocalLightView
open Finset SimpleGraph
open scoped Classical BigOperators
namespace ryo.Planar.TargetChoice
open ryo.Planar.BagState

private theorem local_activeBag_image
    {n : ℕ} {G G' : SimpleGraph (Fin n)}
    {S : State G} {S' : State G'}
    {σ τ : Equiv.Perm (Fin n)} {W : Finset (Fin n)}
    (V : PhysicalViewOn S S' σ τ W) (a : Fin n) (ha : a ∈ W) :
    S'.activeBag (τ a) = (S.activeBag a).image σ := by
  by_cases hactive : a ∈ S.active
  · have hactive' := (V.active a ha).2 hactive
    simp [State.activeBag, hactive, hactive', V.bag a ha]
  · have hactive' : τ a ∉ S'.active :=
      fun h => hactive ((V.active a ha).1 h)
    simp [State.activeBag, hactive, hactive']

/-- The oriented light-link weight is determined by the inspected bags and
    their surviving edges, without global relabeling of the state. -/
private theorem local_linkWeight
    {n : ℕ} {G G' : SimpleGraph (Fin n)}
    {S : State G} {S' : State G'}
    {σ τ : Equiv.Perm (Fin n)} {W : Finset (Fin n)}
    (V : PhysicalViewOn S S' σ τ W)
    (a b : Fin n) (ha : a ∈ W) (hb : b ∈ W) :
    ryo.BagMass.linkWeight S'.H S'.activeBag (τ a) (τ b) =
      ryo.BagMass.linkWeight S.H S.activeBag a b := by
  classical
  unfold ryo.BagMass.linkWeight
  rw [local_activeBag_image V a ha, Finset.sum_image]
  · apply Finset.sum_congr rfl
    intro u hu
    have huBag : u ∈ S.bag a := by
      by_cases hactive : a ∈ S.active
      · simpa [State.activeBag, hactive] using hu
      · simp [State.activeBag, hactive] at hu
    have hf : (S'.activeBag (τ b)).filter (S'.H.Adj (σ u)) =
        ((S.activeBag b).filter (S.H.Adj u)).image σ := by
      ext w
      let v := σ.symm w
      have hw : w = σ v := by simp [v]
      rw [hw, local_activeBag_image V b hb]
      simp only [Finset.mem_filter, Finset.mem_image]
      constructor
      · rintro ⟨hmem, hadj⟩
        obtain ⟨v₀, hv₀, hvEq⟩ := hmem
        have hvv : v₀ = v := σ.injective hvEq
        subst v₀
        have hvBag : v ∈ S.bag b := by
          by_cases hactive : b ∈ S.active
          · simpa [State.activeBag, hactive] using hv₀
          · simp [State.activeBag, hactive] at hv₀
        exact ⟨v, ⟨hv₀, (V.surviving a ha b hb u huBag v hvBag).1 hadj⟩, rfl⟩
      · rintro ⟨v₀, ⟨hv₀, hadj⟩, hvEq⟩
        have hvv : v₀ = v := σ.injective hvEq
        subst v₀
        have hvBag : v ∈ S.bag b := by
          by_cases hactive : b ∈ S.active
          · simpa [State.activeBag, hactive] using hv₀
          · simp [State.activeBag, hactive] at hv₀
        exact ⟨⟨v, hv₀, rfl⟩,
          (V.surviving a ha b hb u huBag v hvBag).2 hadj⟩
    rw [hf, Finset.card_image_of_injective _ σ.injective]
  · exact fun _ _ _ _ heq => σ.injective heq

/-- The first actual preRound decision, whether an inspected quotient edge
    is light, is fixed by a finite physical view of its endpoint bags. -/
theorem PhysicalViewOn.lightPairs_local
    {n : ℕ} {G G' : SimpleGraph (Fin n)}
    {S : State G} {S' : State G'}
    {σ τ : Equiv.Perm (Fin n)} {W : Finset (Fin n)}
    (V : PhysicalViewOn S S' σ τ W)
    (threshold : ℝ) (a b : Fin n) (ha : a ∈ W) (hb : b ∈ W) :
    s(τ a, τ b) ∈ S'.lightPairs threshold ↔
      s(a,b) ∈ S.lightPairs threshold := by
  rw [State.lightPairs_iff, State.lightPairs_iff]
  rw [V.quotient_adj ha hb, local_linkWeight V a b ha hb,
    V.mass a ha, V.mass b hb]

/-- The actual first light-link cut preserves a finite physical view when
    the inspected bag labels are active. The cut decisions are supplied by
    the view itself. -/
theorem PhysicalViewOn.cutLightLinks
    {n : ℕ} {G G' : SimpleGraph (Fin n)}
    {S : State G} {S' : State G'}
    {σ τ : Equiv.Perm (Fin n)} {W : Finset (Fin n)}
    (V : PhysicalViewOn S S' σ τ W)
    (hactive : ∀ a ∈ W, a ∈ S.active) (threshold : ℝ) :
    PhysicalViewOn (S.cutLinks (S.lightPairs threshold))
      (S'.cutLinks (S'.lightPairs threshold)) σ τ W := by
  exact V.cutLinks hactive (S.lightPairs threshold)
    (S'.lightPairs threshold)
    (fun a ha b hb => V.lightPairs_local threshold a b ha hb)

end ryo.Planar.TargetChoice
end Unit137
section Unit138
-- ryo.TargetLocalPreRoundView
open Finset SimpleGraph
open scoped Classical
namespace ryo.Planar.TargetChoice
open ryo.Planar.BagState

/-- The actual mass-ratio gap decision is local to the two inspected bags. -/
theorem PhysicalViewOn.gapPairs_local
    {n : ℕ} {G G' : SimpleGraph (Fin n)}
    {S : State G} {S' : State G'}
    {σ τ : Equiv.Perm (Fin n)} {W : Finset (Fin n)}
    (V : PhysicalViewOn S S' σ τ W)
    (A B : ℕ) (a b : Fin n) (ha : a ∈ W) (hb : b ∈ W) :
    s(τ a, τ b) ∈ gapPairs S' A B ↔
      s(a,b) ∈ gapPairs S A B := by
  rw [gapPairs_iff, gapPairs_iff, V.quotient_adj ha hb]
  simp only [gapRatio, V.mass a ha, V.mass b hb]

/-- The logarithmic boundary decision is local to the inspected label. -/
theorem PhysicalViewOn.logBoundaryBags_local
    {n : ℕ} {G G' : SimpleGraph (Fin n)}
    {S : State G} {S' : State G'}
    {σ τ : Equiv.Perm (Fin n)} {W : Finset (Fin n)}
    (V : PhysicalViewOn S S' σ τ W)
    (T k : ℕ) (shift : Fin T) (a : Fin n) (ha : a ∈ W) :
    τ a ∈ ryo.Planar.BinBoundary.logBoundaryBags S' T k shift ↔
      a ∈ ryo.Planar.BinBoundary.logBoundaryBags S T k shift := by
  simp only [ryo.Planar.BinBoundary.logBoundaryBags,
    ryo.Planar.BinBoundary.boundaryBags, Finset.mem_filter,
    V.active a ha, V.mass a ha]

/-- The actual deterministic pre-round preserves the finite physical view
    on active inspected labels for common parameters. -/
theorem PhysicalViewOn.preRound
    {n : ℕ} {G G' : SimpleGraph (Fin n)}
    {S : State G} {S' : State G'}
    {σ τ : Equiv.Perm (Fin n)} {W : Finset (Fin n)}
    (V : PhysicalViewOn S S' σ τ W)
    (hactive : ∀ a ∈ W, a ∈ S.active)
    (threshold : ℝ) (k B T : ℕ) (shift : Fin T) :
    PhysicalViewOn (S.preRound threshold k B T shift)
      (S'.preRound threshold k B T shift) σ τ W := by
  let X := S.cutLinks (S.lightPairs threshold)
  let X' := S'.cutLinks (S'.lightPairs threshold)
  have VX : PhysicalViewOn X X' σ τ W :=
    V.cutLinks hactive (S.lightPairs threshold) (S'.lightPairs threshold)
      (fun a ha b hb => V.lightPairs_local threshold a b ha hb)
  let Y := X.cutGap k B
  let Y' := X'.cutGap k B
  have VY : PhysicalViewOn Y Y' σ τ W := by
    change PhysicalViewOn (X.cutLinks (gapPairs X (2^k) B))
      (X'.cutLinks (gapPairs X' (2^k) B)) σ τ W
    exact VX.cutLinks hactive (gapPairs X (2^k) B) (gapPairs X' (2^k) B)
      (fun a ha b hb => VX.gapPairs_local (2^k) B a b ha hb)
  let Z := Y.markComparable k
  let Z' := Y'.markComparable k
  have VZ : PhysicalViewOn Z Z' σ τ W := VY.markComparable k
  change PhysicalViewOn
    (Z.discard (ryo.Planar.BinBoundary.logBoundaryBags Z T k shift))
    (Z'.discard (ryo.Planar.BinBoundary.logBoundaryBags Z' T k shift))
    σ τ W
  exact VZ.discard hactive
    (ryo.Planar.BinBoundary.logBoundaryBags Z T k shift)
    (ryo.Planar.BinBoundary.logBoundaryBags Z' T k shift)
    (fun a ha => VZ.logBoundaryBags_local T k shift a ha)

end ryo.Planar.TargetChoice
end Unit138
section Unit140
-- ryo.TargetSupportRootDomain
open Finset SimpleGraph
open scoped Classical
namespace ryo.Planar.TargetChoice
open ryo.Planar.BagState

/-- Active bag labels whose historical support meets the original rooted
    q-ball. This domain follows physical supports rather than label distance. -/
noncomputable def supportRootDomain
    {n : ℕ} {G : SimpleGraph (Fin n)}
    (S : State G) (q : ℕ) (root : Fin n) : Finset (Fin n) :=
  Finset.univ.filter fun x => x ∈ S.active ∧
    ∃ w ∈ S.support x, ryo.StableTargets.within G q root w

theorem mem_supportRootDomain_iff
    {n : ℕ} {G : SimpleGraph (Fin n)}
    (S : State G) (q : ℕ) (root x : Fin n) :
    x ∈ supportRootDomain S q root ↔
      x ∈ S.active ∧ ∃ w ∈ S.support x,
        ryo.StableTargets.within G q root w := by
  simp [supportRootDomain]

/-- A two-sided physical view transports the support-root domain exactly
    when it covers every label in either domain. This coverage is explicit;
    it cannot be inferred from a one-sided view alone. In particular, an
    actual sixth merge may bring a representative into the domain through
    a newly absorbed source corridor or target support, so pre-merge domain
    coverage does not by itself cover the post-merge domain. -/
theorem PhysicalViewOn.supportRootDomain_transport
    {n q : ℕ} {G G' : SimpleGraph (Fin n)}
    {S : State G} {S' : State G'}
    {σ τ : Equiv.Perm (Fin n)} {W : Finset (Fin n)}
    (V : PhysicalViewOn S S' σ τ W)
    (u : Fin n)
    (hwalk : ∀ w,
      ryo.StableTargets.within G q u w ↔
      ryo.StableTargets.within G' q (σ u) (σ w))
    (hcover : ∀ x,
      x ∈ supportRootDomain S q u ∨
      τ x ∈ supportRootDomain S' q (σ u) → x ∈ W) :
    ∀ x, τ x ∈ supportRootDomain S' q (σ u) ↔
      x ∈ supportRootDomain S q u := by
  intro x
  by_cases h : x ∈ supportRootDomain S q u ∨
      τ x ∈ supportRootDomain S' q (σ u)
  · have hxW := hcover x h
    rw [mem_supportRootDomain_iff, mem_supportRootDomain_iff]
    rw [V.active x hxW, V.support x hxW]
    constructor
    · rintro ⟨hx, w', hw', hnear'⟩
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hw'
      exact ⟨hx, w, hw, (hwalk w).2 hnear'⟩
    · rintro ⟨hx, w, hw, hnear⟩
      exact ⟨hx, σ w, Finset.mem_image.mpr ⟨w, hw, rfl⟩,
        (hwalk w).1 hnear⟩
  · have hl : x ∉ supportRootDomain S q u := (not_or.mp h).1
    have hr : τ x ∉ supportRootDomain S' q (σ u) := (not_or.mp h).2
    exact iff_of_false hr hl

/-- Singleton supports make the two-sided domain automatic from a view on
    the original q-ball and bounded-walk transport at radius q. This applies
    to the initial state and its full deterministic pre-round. -/
theorem PhysicalViewOn.singleton_supportRootDomain_transport
    {n q : ℕ} {G G' : SimpleGraph (Fin n)}
    {S : State G} {S' : State G'}
    {σ : Equiv.Perm (Fin n)} {W : Finset (Fin n)}
    (V : PhysicalViewOn S S' σ σ W)
    (hsupp : ∀ x, S.support x = {x})
    (hsupp' : ∀ x, S'.support x = {x})
    (u : Fin n)
    (hW : ∀ x, x ∈ W ↔ ryo.StableTargets.within G q u x)
    (hwalk : ∀ x,
      ryo.StableTargets.within G q u x ↔
      ryo.StableTargets.within G' q (σ u) (σ x)) :
    ∀ x, σ x ∈ supportRootDomain S' q (σ u) ↔
      x ∈ supportRootDomain S q u := by
  intro x
  have hd : x ∈ supportRootDomain S q u ↔
      x ∈ S.active ∧ ryo.StableTargets.within G q u x := by
    rw [mem_supportRootDomain_iff, hsupp x]
    simp
  have hd' : σ x ∈ supportRootDomain S' q (σ u) ↔
      σ x ∈ S'.active ∧ ryo.StableTargets.within G' q (σ u) (σ x) := by
    rw [mem_supportRootDomain_iff, hsupp' (σ x)]
    simp
  rw [hd, hd']
  by_cases hx : ryo.StableTargets.within G q u x
  · have hxW : x ∈ W := (hW x).2 hx
    rw [V.active x hxW, ← hwalk x]
  · have hx' : ¬ ryo.StableTargets.within G' q (σ u) (σ x) :=
      fun h => hx ((hwalk x).2 h)
    simp [hx, hx']

theorem supportRootDomain_preRound_subset
    {n q : ℕ} {G : SimpleGraph (Fin n)}
    (S : State G) (u : Fin n)
    (threshold : ℝ) (k B T : ℕ) (shift : Fin T) (x : Fin n)
    (hx : x ∈ supportRootDomain
      (S.preRound threshold k B T shift) q u) :
    x ∈ supportRootDomain S q u := by
  rw [mem_supportRootDomain_iff] at hx ⊢
  refine ⟨?_, ?_⟩
  · have hactive := hx.1
    change x ∈ S.active \ ryo.Planar.BinBoundary.logBoundaryBags
      ((S.cutLinks (S.lightPairs threshold)).cutGap k B |>.markComparable k)
      T k shift at hactive
    exact (Finset.mem_sdiff.mp hactive).1
  · simpa only [State.preRound_support] using hx.2

/-- The actual deterministic pre-round preserves the support-root domain
    when the source view covers its original domain. The old domain equality
    supplies the reverse-side coverage; no global state equality is used. -/
theorem PhysicalViewOn.preRound_supportRootDomain_transport
    {n q : ℕ} {G G' : SimpleGraph (Fin n)}
    {S : State G} {S' : State G'}
    {σ τ : Equiv.Perm (Fin n)}
    (u : Fin n)
    (V : PhysicalViewOn S S' σ τ (supportRootDomain S q u))
    (hwalk : ∀ w,
      ryo.StableTargets.within G q u w ↔
      ryo.StableTargets.within G' q (σ u) (σ w))
    (hdom : ∀ x, τ x ∈ supportRootDomain S' q (σ u) ↔
      x ∈ supportRootDomain S q u)
    (threshold : ℝ) (k B T : ℕ) (shift : Fin T) :
    ∀ x, τ x ∈ supportRootDomain
        (S'.preRound threshold k B T shift) q (σ u) ↔
      x ∈ supportRootDomain (S.preRound threshold k B T shift) q u := by
  have hactive : ∀ x ∈ supportRootDomain S q u, x ∈ S.active := by
    intro x hx
    exact (mem_supportRootDomain_iff S q u x).1 hx |>.1
  have VP := V.preRound hactive threshold k B T shift
  apply VP.supportRootDomain_transport u hwalk
  intro x hx
  rcases hx with hl | hr
  · exact supportRootDomain_preRound_subset S u threshold k B T shift x hl
  · exact (hdom x).1
      (supportRootDomain_preRound_subset S' (σ u) threshold k B T shift (τ x) hr)

end ryo.Planar.TargetChoice
end Unit140
section Unit159
-- ryo.TargetSelfSupport
open Finset SimpleGraph
open scoped Classical
namespace ryo.Planar.BagState

theorem SelfSupported.initial {n : ℕ} (G : SimpleGraph (Fin n)) :
    SelfSupported (initial G) := by
  intro z hz
  change z ∈ ({z} : Finset (Fin n))
  simp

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

end ryo.Planar.TargetChoice
end Unit159
section Unit160
-- ryo.TargetSixthOutputDomain
open Finset SimpleGraph
open scoped Classical
namespace ryo.Planar.TargetChoice
open ryo.Planar.BagState
open ryo.Planar.ChoiceFamily
open ryo.TargetOverlapCount

/-- Every source support in a complete choice fiber is contained in the
    actual representative's output support. -/
theorem sixthPhysicalOutput_fiber_support_subset
    {n r : ℕ} {G : SimpleGraph (Fin n)}
    (old live M : State G) (R : Finset (Fin n))
    (choice : Fin n → Finset (Fin n))
    (hphysical : SixthPhysicalOutput live M R choice
      (fun x => (insert x (others R choice x)).biUnion
        (ryo.StableCorridors.corridor old.auxiliary old.support r)))
    (j p : Fin n) (hj : j ∈ indices R choice)
    (hp : p ∈ fiber R choice j) :
    old.support p ⊆ M.support j := by
  intro w hw
  rw [(hphysical.2.1 j hj).1, groupSupport]
  apply Finset.mem_union_left
  apply Finset.mem_biUnion.mpr
  have hpCarrier : p ∈ insert j (others R choice j) := by
    rw [carrier_eq_fiber R choice j hj]
    exact hp
  refine ⟨p, hpCarrier, ?_⟩
  apply (ryo.StableCorridors.mem_corridor_iff _ _ _ _ _).2
  exact ⟨p, ryo.StableTargets.within_mono
    (ryo.StableTargets.within_refl _ p) (Nat.zero_le _), hw⟩

/-- Output support inclusion and an induced-support path turn every old
    active label whose support is absorbed into a q-near output support into
    an old support-root-domain member at q+Lnew. To use this across two
    inputs, the inductive two-sided old-domain correspondence must therefore
    hold at q+Lnew, not merely at q. -/
theorem old_domain_of_output_support_subset
    {n q Lnew : ℕ} {G : SimpleGraph (Fin n)}
    (old M : State G) (hself : SelfSupported old)
    (hdiam : ∀ j ∈ M.active,
      ∀ a b : (M.support j : Set (Fin n)),
      ∃ path : (G.induce (M.support j : Set (Fin n))).Walk a b,
        path.length ≤ Lnew)
    (u j p : Fin n)
    (hjDomain : j ∈ supportRootDomain M q u)
    (hpActive : p ∈ old.active)
    (hsub : old.support p ⊆ M.support j) :
    p ∈ supportRootDomain old (q + Lnew) u := by
  obtain ⟨hjActive, w, hwSupport, hwNear⟩ :=
    (mem_supportRootDomain_iff M q u j).1 hjDomain
  have hv : p ∈ old.support p := hself p hpActive
  have hvOutput : p ∈ M.support j := hsub hv
  obtain ⟨path, hlen⟩ := hdiam j hjActive
    ⟨w, hwSupport⟩ ⟨p, hvOutput⟩
  let route : G.Walk w p :=
    path.map (SimpleGraph.Embedding.induce _).toHom
  have hroute : ryo.StableTargets.within G Lnew w p := by
    refine ⟨route, ?_⟩
    have hl : route.length = path.length :=
      SimpleGraph.Walk.length_map _ path
    simpa only [hl] using hlen
  exact (mem_supportRootDomain_iff old (q + Lnew) u p).2
    ⟨hpActive, p, hv, ryo.StableTargets.within_add hwNear hroute⟩

/-- A source in the complete fiber of an output representative whose support
    meets the q-ball belongs to the old support-root domain at q+Lnew. -/
theorem sixthPhysicalOutput_output_domain_fiber_old_domain
    {n r q Lnew : ℕ} {G : SimpleGraph (Fin n)}
    (old live M : State G) (R : Finset (Fin n))
    (choice : Fin n → Finset (Fin n))
    (hphysical : SixthPhysicalOutput live M R choice
      (fun x => (insert x (others R choice x)).biUnion
        (ryo.StableCorridors.corridor old.auxiliary old.support r)))
    (hR : R ⊆ old.active)
    (hself : SelfSupported old)
    (hdiam : ∀ j ∈ M.active,
      ∀ a b : (M.support j : Set (Fin n)),
      ∃ path : (G.induce (M.support j : Set (Fin n))).Walk a b,
        path.length ≤ Lnew)
    (u j p : Fin n) (hj : j ∈ indices R choice)
    (hjDomain : j ∈ supportRootDomain M q u)
    (hp : p ∈ fiber R choice j) :
    p ∈ supportRootDomain old (q + Lnew) u := by
  have hpR : p ∈ R := (Finset.mem_filter.mp hp).1
  have hpActive : p ∈ old.active := hR hpR
  have hpSupport : old.support p ⊆ M.support j :=
    sixthPhysicalOutput_fiber_support_subset old live M R choice
      hphysical j p hj hp
  exact old_domain_of_output_support_subset old M hself hdiam
    u j p hjDomain hpActive hpSupport

/-- Every active output label whose new support meets the q-ball was already
    in the old support-root domain with one output-diameter buffer. For a
    representative this uses its complete fiber; for an unchanged label it
    uses literal support equality. -/
theorem sixthPhysicalOutput_output_domain_subset_old_domain
    {n r q Lnew : ℕ} {G : SimpleGraph (Fin n)}
    (old live M : State G) (R : Finset (Fin n))
    (choice : Fin n → Finset (Fin n))
    (hphysical : SixthPhysicalOutput live M R choice
      (fun x => (insert x (others R choice x)).biUnion
        (ryo.StableCorridors.corridor old.auxiliary old.support r)))
    (hsupport : live.support = old.support)
    (hLive : live.active ⊆ old.active)
    (hR : R ⊆ old.active) (hself : SelfSupported old)
    (hdiam : ∀ j ∈ M.active,
      ∀ a b : (M.support j : Set (Fin n)),
      ∃ path : (G.induce (M.support j : Set (Fin n))).Walk a b,
        path.length ≤ Lnew)
    (u x : Fin n)
    (hx : x ∈ supportRootDomain M q u) :
    x ∈ supportRootDomain old (q + Lnew) u := by
  have hxActive : x ∈ M.active := (mem_supportRootDomain_iff M q u x).1 hx |>.1
  have hxSplit : x ∈ indices R choice ∨ x ∈ live.active \ R := by
    rw [hphysical.1] at hxActive
    exact Finset.mem_union.mp hxActive
  rcases hxSplit with hxI | hxStable
  · have hxR : x ∈ R := ((indexed_fibers R choice).1 x hxI).1
    have hxFiber : x ∈ fiber R choice x := by
      exact Finset.mem_filter.mpr ⟨hxR, rfl⟩
    exact sixthPhysicalOutput_output_domain_fiber_old_domain
      old live M R choice hphysical hR hself hdiam u x x hxI hx hxFiber
  · obtain ⟨_, w, hw, hnear⟩ :=
      (mem_supportRootDomain_iff M q u x).1 hx
    have hxOld : x ∈ old.active := hLive (Finset.mem_sdiff.mp hxStable).1
    have hwOld : w ∈ old.support x := by
      rw [(hphysical.2.2.1 x hxStable).1, hsupport] at hw
      exact hw
    exact (mem_supportRootDomain_iff old (q + Lnew) u x).2
      ⟨hxOld, w, hwOld, ryo.StableTargets.within_mono hnear (by omega)⟩

/-- The right output's complete fiber has left preimages inside the old
    inspected domain, using the inductive two-sided correspondence at the
    larger radius. This is the coverage needed for the inverse fiber. -/
theorem right_output_fiber_preimage_in_old_domain
    {n r q Lnew : ℕ} {G G' : SimpleGraph (Fin n)}
    (old : State G) (old' live' M' : State G')
    (σ τ : Equiv.Perm (Fin n)) (u : Fin n)
    (R' : Finset (Fin n)) (choice' : Fin n → Finset (Fin n))
    (hphysical' : SixthPhysicalOutput live' M' R' choice'
      (fun x => (insert x (others R' choice' x)).biUnion
        (ryo.StableCorridors.corridor old'.auxiliary old'.support r)))
    (hR' : R' ⊆ old'.active) (hself' : SelfSupported old')
    (hdiam' : ∀ j ∈ M'.active,
      ∀ a b : (M'.support j : Set (Fin n)),
      ∃ path : (G'.induce (M'.support j : Set (Fin n))).Walk a b,
        path.length ≤ Lnew)
    (hdom : ∀ x, τ x ∈ supportRootDomain old' (q + Lnew) (σ u) ↔
      x ∈ supportRootDomain old (q + Lnew) u)
    (j' : Fin n) (hj' : j' ∈ indices R' choice')
    (hj'Domain : j' ∈ supportRootDomain M' q (σ u)) :
    ∀ p' ∈ fiber R' choice' j',
      τ.symm p' ∈ supportRootDomain old (q + Lnew) u := by
  intro p' hp'
  have hpOld' := sixthPhysicalOutput_output_domain_fiber_old_domain
    old' live' M' R' choice' hphysical' hR' hself' hdiam'
    (σ u) j' p' hj' hj'Domain hp'
  exact (hdom (τ.symm p')).1 (by simpa using hpOld')

end ryo.Planar.TargetChoice
end Unit160
section Unit161
-- ryo.TargetLocalSupportRadius
open Finset SimpleGraph
open scoped Classical
namespace ryo.Planar.TargetChoice
open ryo.Planar.BagState

/-- If one vertex of the source support lies in the original q-ball, then
    every vertex of a support reached by an augmented R-walk lies in a
    graph-independent original ball of radius q+(R+1)(L+1). -/
theorem augmented_support_within_original_ball
    {n : ℕ} {G : SimpleGraph (Fin n)} (S : State G)
    (L q R : ℕ)
    (hdiam : ∀ z ∈ S.active,
      ∀ a b : (S.support z : Set (Fin n)),
        ∃ p : (G.induce (S.support z : Set (Fin n))).Walk a b,
          p.length ≤ L)
    (root x y : Fin n) (hx : x ∈ S.active)
    (hxy : ryo.StableTargets.within
      (S.auxiliary ⊔ quotient S.H S.active S.bag) R x y)
    (hw : ∃ w ∈ S.support x,
      ryo.StableTargets.within G q root w)
    (v : Fin n) (hv : v ∈ S.support y) :
    ryo.StableTargets.within G (q + (R+1)*(L+1)) root v := by
  obtain ⟨w, hw, hrootw⟩ := hw
  obtain ⟨p, hp⟩ := augmented_within_support_walk S L R hdiam
    x y hxy hx w v hw hv
  exact ryo.StableTargets.within_add hrootw ⟨p, hp⟩

end ryo.Planar.TargetChoice
end Unit161
section Unit162
-- ryo.TargetSixthOuterDomainClosure
open Finset SimpleGraph
open scoped Classical
namespace ryo.Planar.TargetChoice
open ryo.Planar.BagState
open ryo.Planar.ChoiceFamily

theorem supportRootDomain_mono
    {n q₁ q₂ : ℕ} {G : SimpleGraph (Fin n)}
    (S : State G) (u x : Fin n) (hle : q₁ ≤ q₂)
    (hx : x ∈ supportRootDomain S q₁ u) :
    x ∈ supportRootDomain S q₂ u := by
  obtain ⟨ha, w, hw, hnear⟩ :=
    (mem_supportRootDomain_iff S q₁ u x).1 hx
  exact (mem_supportRootDomain_iff S q₂ u x).2
    ⟨ha, w, hw, ryo.StableTargets.within_mono hnear hle⟩

/-- An outer-domain view and outer-domain equality imply inner-domain
    equality, provided bounded original walks correspond at the inner radius.
    This avoids requiring a separate inductive invariant at every radius. -/
theorem PhysicalViewOn.inner_domain_transport_of_outer
    {n q₁ q₂ : ℕ} {G G' : SimpleGraph (Fin n)}
    {S : State G} {S' : State G'}
    {σ τ : Equiv.Perm (Fin n)} (u : Fin n)
    (V : PhysicalViewOn S S' σ τ (supportRootDomain S q₂ u))
    (hle : q₁ ≤ q₂)
    (houter : ∀ x, τ x ∈ supportRootDomain S' q₂ (σ u) ↔
      x ∈ supportRootDomain S q₂ u)
    (hwalk : ∀ w, ryo.StableTargets.within G q₁ u w ↔
      ryo.StableTargets.within G' q₁ (σ u) (σ w)) :
    ∀ x, τ x ∈ supportRootDomain S' q₁ (σ u) ↔
      x ∈ supportRootDomain S q₁ u := by
  apply V.supportRootDomain_transport u hwalk
  intro x hx
  rcases hx with hl | hr
  · exact supportRootDomain_mono S u x hle hl
  · exact (houter x).1 (supportRootDomain_mono S' (σ u) (τ x) hle hr)

/-- An auxiliary ball around a source in the support-root domain remains
    inside a larger support-root domain. The radius depends on the old
    support diameter and auxiliary radius, never on graph order. -/
theorem aux_ball_in_supportRootDomain_buffer
    {n q₀ r L : ℕ} {G : SimpleGraph (Fin n)}
    (S : State G) (hself : SelfSupported S)
    (hdiam : ∀ z ∈ S.active,
      ∀ a b : (S.support z : Set (Fin n)),
      ∃ path : (G.induce (S.support z : Set (Fin n))).Walk a b,
        path.length ≤ L)
    (u p z : Fin n)
    (hp : p ∈ supportRootDomain S q₀ u)
    (hpz : ryo.StableTargets.within S.auxiliary r p z) :
    z ∈ supportRootDomain S (q₀ + (r + 1) * (L + 1)) u := by
  obtain ⟨hpActive, w, hwSupport, hwNear⟩ :=
    (mem_supportRootDomain_iff S q₀ u p).1 hp
  have hzActive : z ∈ S.active :=
    S.active_of_auxiliary_within r hpActive hpz
  have hpzAug : ryo.StableTargets.within
      (S.auxiliary ⊔ quotient S.H S.active S.bag) r p z := by
    obtain ⟨walk, hlen⟩ := hpz
    exact ⟨walk.mapLe le_sup_left,
      by simpa only [SimpleGraph.Walk.length_mapLe] using hlen⟩
  have hzSupport : z ∈ S.support z := hself z hzActive
  have hzNear := augmented_support_within_original_ball S L q₀ r
    hdiam u p z hpActive hpzAug ⟨w, hwSupport, hwNear⟩ z hzSupport
  exact (mem_supportRootDomain_iff S _ u z).2
    ⟨hzActive, z, hzSupport, hzNear⟩

end ryo.Planar.TargetChoice
end Unit162
section Unit163
-- ryo.TargetDecisionRimDomain
open Finset SimpleGraph
open scoped Classical
namespace ryo.Planar.TargetChoice
open ryo.Planar.BagState

/-- The quotient rim of an auxiliary radius-r decision lies in the
    support-root domain with radius (r+2)(L+1) beyond the source. -/
theorem quotient_rim_in_supportRootDomain_buffer
    {n q r L : ℕ} {G : SimpleGraph (Fin n)}
    (S : State G) (hself : SelfSupported S)
    (hdiam : ∀ z ∈ S.active,
      ∀ a b : (S.support z : Set (Fin n)),
      ∃ path : (G.induce (S.support z : Set (Fin n))).Walk a b,
        path.length ≤ L)
    (u x z t : Fin n) (hx : x ∈ supportRootDomain S q u)
    (hz : ryo.StableTargets.within S.auxiliary r x z)
    (hzt : (quotient S.H S.active S.bag).Adj z t) :
    t ∈ supportRootDomain S (q + (r+2)*(L+1)) u := by
  have hxActive := (mem_supportRootDomain_iff S q u x).1 hx |>.1
  have hxNear := (mem_supportRootDomain_iff S q u x).1 hx |>.2
  have hzAug : ryo.StableTargets.within
      (S.auxiliary ⊔ quotient S.H S.active S.bag) r x z := by
    obtain ⟨p, hp⟩ := hz
    exact ⟨p.mapLe le_sup_left, by simpa using hp⟩
  have hztAug : ryo.StableTargets.within
      (S.auxiliary ⊔ quotient S.H S.active S.bag) 1 z t :=
    ryo.StableTargets.within_adj (Or.inr hzt)
  have hxt := ryo.StableTargets.within_add hzAug hztAug
  have htActive : t ∈ S.active := hzt.2.2.1
  have htSupport := hself t htActive
  have htNear := augmented_support_within_original_ball S L q (r+1)
    hdiam u x t hxActive hxt hxNear t htSupport
  exact (mem_supportRootDomain_iff S _ u t).2
    ⟨htActive, t, htSupport, by simpa only [show (r+1)+1 = r+2 by omega] using htNear⟩

/-- The two-sided auxiliary ball and incident quotient rim required by
    candidate and exceptional decisions fit in one outer support domain. -/
theorem two_sided_decision_rim_in_outer_domain
    {n q r L D : ℕ} {G G' : SimpleGraph (Fin n)}
    (S : State G) (S' : State G')
    (σ τ : Equiv.Perm (Fin n)) (u x : Fin n)
    (V : PhysicalViewOn S S' σ τ (supportRootDomain S D u))
    (hself : SelfSupported S) (hself' : SelfSupported S')
    (hdiam : ∀ z ∈ S.active,
      ∀ a b : (S.support z : Set (Fin n)),
      ∃ path : (G.induce (S.support z : Set (Fin n))).Walk a b,
        path.length ≤ L)
    (hdiam' : ∀ z ∈ S'.active,
      ∀ a b : (S'.support z : Set (Fin n)),
      ∃ path : (G'.induce (S'.support z : Set (Fin n))).Walk a b,
        path.length ≤ L)
    (hx : x ∈ supportRootDomain S q u)
    (hx' : τ x ∈ supportRootDomain S' q (σ u))
    (hD : q + (r+2)*(L+1) ≤ D)
    (houter : ∀ a, τ a ∈ supportRootDomain S' D (σ u) ↔
      a ∈ supportRootDomain S D u) :
    (∀ a,
      (ryo.StableTargets.within S.auxiliary (r+1) x a ∨
       ryo.StableTargets.within S'.auxiliary (r+1) (τ x) (τ a)) →
      a ∈ supportRootDomain S D u) ∧
    (∀ z t,
      (ryo.StableTargets.within S.auxiliary r x z ∨
       ryo.StableTargets.within S'.auxiliary r (τ x) (τ z)) →
      ((quotient S.H S.active S.bag).Adj z t ∨
       (quotient S'.H S'.active S'.bag).Adj (τ z) (τ t)) →
      t ∈ supportRootDomain S D u) := by
  have hcoverAux : ∀ a,
      (ryo.StableTargets.within S.auxiliary (r+1) x a ∨
       ryo.StableTargets.within S'.auxiliary (r+1) (τ x) (τ a)) →
      a ∈ supportRootDomain S D u := by
    intro a ha
    rcases ha with hl | hr
    · exact supportRootDomain_mono S u a hD
        (by simpa only [show (r+1)+1 = r+2 by omega] using
          aux_ball_in_supportRootDomain_buffer S hself hdiam u x a hx hl)
    · exact (houter a).1 (supportRootDomain_mono S' (σ u) (τ a) hD
        (by
          have h' := aux_ball_in_supportRootDomain_buffer S' hself' hdiam'
            (σ u) (τ x) (τ a) hx' hr
          simpa only [show (r+1)+1 = r+2 by omega] using h'))
  have hreach (z : Fin n) :
      ryo.StableTargets.within S.auxiliary r x z ↔
      ryo.StableTargets.within S'.auxiliary r (τ x) (τ z) :=
    within_equiv_of_local_edges S.auxiliary S'.auxiliary τ x z
      (V.local_auxiliary_edges x hcoverAux)
  refine ⟨hcoverAux, ?_⟩
  intro z t hz hzt
  rcases hz with hl | hr
  · rcases hzt with hqt | hqt'
    · exact supportRootDomain_mono S u t hD
          (quotient_rim_in_supportRootDomain_buffer S hself hdiam
            u x z t hx hl hqt)
    · have hz' : ryo.StableTargets.within S'.auxiliary r
            (τ x) (τ z) := (hreach z).1 hl
      exact (houter t).1 (supportRootDomain_mono S' (σ u) (τ t) hD
          (quotient_rim_in_supportRootDomain_buffer S' hself' hdiam'
            (σ u) (τ x) (τ z) (τ t) hx' hz' hqt'))
  · rcases hzt with hqt | hqt'
    · have hz0 : ryo.StableTargets.within S.auxiliary r x z :=
          (hreach z).2 hr
      exact supportRootDomain_mono S u t hD
          (quotient_rim_in_supportRootDomain_buffer S hself hdiam
            u x z t hx hz0 hqt)
    · exact (houter t).1 (supportRootDomain_mono S' (σ u) (τ t) hD
          (quotient_rim_in_supportRootDomain_buffer S' hself' hdiam'
            (σ u) (τ x) (τ z) (τ t) hx' hr hqt'))

end ryo.Planar.TargetChoice
end Unit163
section Unit164
-- ryo.TargetLocalExceptionalView
open Finset SimpleGraph
open scoped Classical
namespace ryo.Planar.TargetChoice
open ryo.Planar.BagState

private theorem highestTargets_const_eq_candidateScope
    {n r : ℕ} {G : SimpleGraph (Fin n)}
    (S : State G) (x : Fin n) :
    highestTargets S r (fun _ => 0) (fun _ => true) x =
      candidateScope S r x := by
  classical
  have hc : candidates S r (fun _ => 0) (fun _ => true) x =
      candidateScope S r x := by
    ext t
    simp [candidates, candidateScope]
  unfold highestTargets
  simp only [hc]
  by_cases h : (candidateScope S r x).Nonempty
  · have himage : (candidateScope S r x).image (fun _ => 0) = {0} := by
      have hex : ∃ y, y ∈ candidateScope S r x := h
      ext y
      simpa [Finset.mem_image, hex] using (eq_comm (a := 0) (b := y))
    simp [h, himage]
  · simp [Finset.not_nonempty_iff_eq_empty.mp h]

private theorem candidateScope_image_of_view
    {n r : ℕ} {G G' : SimpleGraph (Fin n)}
    {S : State G} {S' : State G'}
    {σ τ : Equiv.Perm (Fin n)} {W : Finset (Fin n)}
    (V : PhysicalViewOn S S' σ τ W) (x : Fin n)
    (hcoverAux : ∀ a,
      (ryo.StableTargets.within S.auxiliary (r+1) x a ∨
       ryo.StableTargets.within S'.auxiliary (r+1) (τ x) (τ a)) → a ∈ W)
    (hcoverQuot : ∀ z t,
      (ryo.StableTargets.within S.auxiliary r x z ∨
       ryo.StableTargets.within S'.auxiliary r (τ x) (τ z)) →
      ((quotient S.H S.active S.bag).Adj z t ∨
       (quotient S'.H S'.active S'.bag).Adj (τ z) (τ t)) → t ∈ W) :
    candidateScope S' r (τ x) = (candidateScope S r x).image τ := by
  rw [← highestTargets_const_eq_candidateScope S' (τ x),
    ← highestTargets_const_eq_candidateScope S x]
  exact V.highestTargets_local x hcoverAux hcoverQuot
    (fun _ => 0) (fun _ => 0) (fun _ => true) (by simp)

private theorem candidateScope_eq_targetsAt
    {n r : ℕ} {G : SimpleGraph (Fin n)} (S : State G) (x : Fin n) :
    candidateScope S r x =
      ryo.StableScaleCount.targetsAt S.auxiliary
        (ryo.Planar.ExceptionalActualCenters.upward S) r x := rfl

/-- The plain geometric target predicate used by `HasFourTargets` is local
    to the auxiliary ball and its incident quotient rim. -/
private theorem plainTargets_local
    {n r : ℕ} {G G' : SimpleGraph (Fin n)}
    {S : State G} {S' : State G'}
    {σ τ : Equiv.Perm (Fin n)} {W : Finset (Fin n)}
    (V : PhysicalViewOn S S' σ τ W) (x : Fin n)
    (hcoverAux : ∀ a,
      (ryo.StableTargets.within S.auxiliary (r+1) x a ∨
       ryo.StableTargets.within S'.auxiliary (r+1) (τ x) (τ a)) → a ∈ W)
    (hcoverQuot : ∀ z t,
      (ryo.StableTargets.within S.auxiliary r x z ∨
       ryo.StableTargets.within S'.auxiliary r (τ x) (τ z)) →
      ((quotient S.H S.active S.bag).Adj z t ∨
       (quotient S'.H S'.active S'.bag).Adj (τ z) (τ t)) → t ∈ W)
    (t : Fin n) :
    t ∈ ryo.StableTargets.targets S.auxiliary
      (fun z y => (quotient S.H S.active S.bag).Adj z y) r x ↔
    τ t ∈ ryo.StableTargets.targets S'.auxiliary
      (fun z y => (quotient S'.H S'.active S'.bag).Adj z y) r (τ x) := by
  have haux := V.local_auxiliary_edges x hcoverAux
  have hreach (z : Fin n) :
      ryo.StableTargets.within S.auxiliary r x z ↔
      ryo.StableTargets.within S'.auxiliary r (τ x) (τ z) :=
    within_equiv_of_local_edges S.auxiliary S'.auxiliary τ x z haux
  have hquot (z t : Fin n)
      (hz : ryo.StableTargets.within S.auxiliary r x z) :
      (quotient S'.H S'.active S'.bag).Adj (τ z) (τ t) ↔
        (quotient S.H S.active S.bag).Adj z t := by
    have hzW : z ∈ W := hcoverAux z (Or.inl
      (ryo.StableTargets.within_mono hz (by omega)))
    by_cases h : (quotient S.H S.active S.bag).Adj z t ∨
        (quotient S'.H S'.active S'.bag).Adj (τ z) (τ t)
    · exact V.quotient_adj hzW (hcoverQuot z t (Or.inl hz) h)
    · obtain ⟨hl, hr⟩ := not_or.mp h
      exact iff_of_false hr hl
  simp only [ryo.StableTargets.targets, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨z, hz, hzt⟩
    exact ⟨τ z, (hreach z).1 hz, (hquot z t hz).2 hzt⟩
  · rintro ⟨z', hz', hzt'⟩
    let z := τ.symm z'
    have heq : z' = τ z := by simp [z]
    rw [heq] at hz' hzt'
    have hz := (hreach z).2 hz'
    exact ⟨z, hz, (hquot z t hz).1 hzt'⟩

private theorem local_conflict_adj
    {n : ℕ} {G G' : SimpleGraph (Fin n)}
    {S : State G} {S' : State G'}
    {σ τ : Equiv.Perm (Fin n)} {W : Finset (Fin n)}
    (V : PhysicalViewOn S S' σ τ W)
    (a b : Fin n) (ha : a ∈ W) (hb : b ∈ W) :
    S'.supportConflict.Adj (τ a) (τ b) ↔
      S.supportConflict.Adj a b := by
  change (τ a ≠ τ b ∧ τ a ∈ S'.active ∧ τ b ∈ S'.active ∧
    ¬ Disjoint (S'.support (τ a)) (S'.support (τ b))) ↔
    (a ≠ b ∧ a ∈ S.active ∧ b ∈ S.active ∧
    ¬ Disjoint (S.support a) (S.support b))
  simp only [τ.injective.ne_iff, V.active a ha, V.active b hb,
    V.support a ha, V.support b hb, Finset.disjoint_image σ.injective]

/-- The actual four-heavy-target center test depends on finite local
    physical data when W contains all target endpoints and auxiliary rims. -/
theorem PhysicalViewOn.HasFourTargets_local
    {n r A B j : ℕ} {G G' : SimpleGraph (Fin n)}
    {S : State G} {S' : State G'}
    {σ τ : Equiv.Perm (Fin n)} {W : Finset (Fin n)}
    (V : PhysicalViewOn S S' σ τ W) (x : Fin n)
    (hcoverAux : ∀ a,
      (ryo.StableTargets.within S.auxiliary (r+1) x a ∨
       ryo.StableTargets.within S'.auxiliary (r+1) (τ x) (τ a)) → a ∈ W)
    (hcoverQuot : ∀ z t,
      (ryo.StableTargets.within S.auxiliary r x z ∨
       ryo.StableTargets.within S'.auxiliary r (τ x) (τ z)) →
      ((quotient S.H S.active S.bag).Adj z t ∨
       (quotient S'.H S'.active S'.bag).Adj (τ z) (τ t)) → t ∈ W) :
    ryo.Planar.ExceptionalActualCenters.HasFourTargets S' r A B j (τ x) ↔
      ryo.Planar.ExceptionalActualCenters.HasFourTargets S r A B j x := by
  have htarget (t : Fin n) := plainTargets_local V x hcoverAux hcoverQuot t
  have htargetW (t : Fin n)
      (ht : t ∈ ryo.StableTargets.targets S.auxiliary
        (fun z y => (quotient S.H S.active S.bag).Adj z y) r x) : t ∈ W := by
    obtain ⟨z, hz, hzt⟩ := ht
    exact hcoverQuot z t (Or.inl hz) (Or.inl hzt)
  have htargetW' (t : Fin n)
      (ht : τ t ∈ ryo.StableTargets.targets S'.auxiliary
        (fun z y => (quotient S'.H S'.active S'.bag).Adj z y) r (τ x)) : t ∈ W :=
    htargetW t ((htarget t).2 ht)
  unfold ryo.Planar.ExceptionalActualCenters.HasFourTargets
  constructor
  · rintro ⟨I', hIind, hIcard, hI⟩
    let I := I'.image τ.symm
    have hI_mem (t : Fin n) (ht : t ∈ I) : τ t ∈ I' := by
      obtain ⟨y, hy, hyt⟩ := Finset.mem_image.mp ht
      have heq : y = τ t := by simpa [I] using congrArg τ hyt
      exact heq ▸ hy
    have hIW (t : Fin n) (ht : t ∈ I) : t ∈ W :=
      htargetW' t ((hI (τ t) (hI_mem t ht)).2.2)
    refine ⟨I, ?_, ?_, ?_⟩
    · intro a ha b hb hab hconf
      have haI : a ∈ I := ha
      have hbI : b ∈ I := hb
      have hconf' := (local_conflict_adj V a b (hIW a haI) (hIW b hbI)).2 hconf
      have hab' : τ a ≠ τ b := τ.injective.ne hab
      exact hIind (hI_mem a haI) (hI_mem b hbI) hab' hconf'
    · simpa [I, Finset.card_image_of_injective _ τ.symm.injective] using hIcard
    · intro t ht
      have hinfo := hI (τ t) (hI_mem t ht)
      exact ⟨(V.active t (hIW t ht)).1 hinfo.1,
        by simpa [V.mass t (hIW t ht)] using hinfo.2.1,
        (htarget t).2 hinfo.2.2⟩
  · rintro ⟨I, hIind, hIcard, hI⟩
    let I' := I.image τ
    have hI_mem (t : Fin n) (ht : t ∈ I') : τ.symm t ∈ I := by
      obtain ⟨y, hy, hyt⟩ := Finset.mem_image.mp ht
      have heq : y = τ.symm t := by simpa [I'] using congrArg τ.symm hyt
      exact heq ▸ hy
    have hIW (t : Fin n) (ht : t ∈ I) : t ∈ W :=
      htargetW t ((hI t ht).2.2)
    refine ⟨I', ?_, ?_, ?_⟩
    · intro a ha b hb hab hconf
      have haI := hI_mem a ha
      have hbI := hI_mem b hb
      have hconf' := (local_conflict_adj V (τ.symm a) (τ.symm b)
        (hIW _ haI) (hIW _ hbI)).1 (by simpa using hconf)
      have hab' : τ.symm a ≠ τ.symm b := τ.symm.injective.ne hab
      exact hIind haI hbI hab' hconf'
    · simpa [I', Finset.card_image_of_injective _ τ.injective] using hIcard
    · intro t ht
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp ht
      have hyW := hIW y hy
      have hinfo := hI y hy
      exact ⟨(V.active y hyW).2 hinfo.1,
        by simpa [V.mass y hyW] using hinfo.2.1,
        (htarget y).1 hinfo.2.2⟩

/-- The global-looking union over dyadic layers has a local membership test
    at the root's own mass layer. -/
theorem PhysicalViewOn.exceptionalDiscard_local
    {n r A B : ℕ} {G G' : SimpleGraph (Fin n)}
    {S : State G} {S' : State G'}
    {σ τ : Equiv.Perm (Fin n)} {W : Finset (Fin n)}
    (V : PhysicalViewOn S S' σ τ W) (x : Fin n) (hx : x ∈ W)
    (hcoverAux : ∀ a,
      (ryo.StableTargets.within S.auxiliary (r+1) x a ∨
       ryo.StableTargets.within S'.auxiliary (r+1) (τ x) (τ a)) → a ∈ W)
    (hcoverQuot : ∀ z t,
      (ryo.StableTargets.within S.auxiliary r x z ∨
       ryo.StableTargets.within S'.auxiliary r (τ x) (τ z)) →
      ((quotient S.H S.active S.bag).Adj z t ∨
       (quotient S'.H S'.active S'.bag).Adj (τ z) (τ t)) → t ∈ W) :
    τ x ∈ (Finset.range (ryo.Planar.ExceptionalActualCenters.scaleCount S')).biUnion
      (ryo.Planar.ExceptionalActualCenters.centers S' r A B) ↔
    x ∈ (Finset.range (ryo.Planar.ExceptionalActualCenters.scaleCount S)).biUnion
      (ryo.Planar.ExceptionalActualCenters.centers S r A B) := by
  rw [ryo.Planar.ExceptionalActualCenters.centers_union_eq_local_test,
    ryo.Planar.ExceptionalActualCenters.centers_union_eq_local_test]
  simp only [Finset.mem_filter, V.active x hx, V.mass x hx]
  exact and_congr_right fun _ => V.HasFourTargets_local x hcoverAux hcoverQuot

/-- The unstable-center decision needs only the P-active bit at the root;
    all geometric scopes are read in the frozen Q state. -/
theorem PhysicalViewOn.unstableCenters_local_of_active
    {n i : ℕ} {G G' : SimpleGraph (Fin n)}
    {Q : State G} {Q' : State G'} {P : State G} {P' : State G'}
    {σ τ : Equiv.Perm (Fin n)} {W : Finset (Fin n)}
    (VQ : PhysicalViewOn Q Q' σ τ W)
    (x : Fin n) (hactiveP : τ x ∈ P'.active ↔ x ∈ P.active)
    (hcoverAux0 : ∀ a,
      (ryo.StableTargets.within Q.auxiliary (5^i+1) x a ∨
       ryo.StableTargets.within Q'.auxiliary (5^i+1) (τ x) (τ a)) → a ∈ W)
    (hcoverQuot0 : ∀ z t,
      (ryo.StableTargets.within Q.auxiliary (5^i) x z ∨
       ryo.StableTargets.within Q'.auxiliary (5^i) (τ x) (τ z)) →
      ((quotient Q.H Q.active Q.bag).Adj z t ∨
       (quotient Q'.H Q'.active Q'.bag).Adj (τ z) (τ t)) → t ∈ W)
    (hcoverAux1 : ∀ a,
      (ryo.StableTargets.within Q.auxiliary (5^(i+1)+1) x a ∨
       ryo.StableTargets.within Q'.auxiliary (5^(i+1)+1) (τ x) (τ a)) → a ∈ W)
    (hcoverQuot1 : ∀ z t,
      (ryo.StableTargets.within Q.auxiliary (5^(i+1)) x z ∨
       ryo.StableTargets.within Q'.auxiliary (5^(i+1)) (τ x) (τ z)) →
      ((quotient Q.H Q.active Q.bag).Adj z t ∨
       (quotient Q'.H Q'.active Q'.bag).Adj (τ z) (τ t)) → t ∈ W) :
    τ x ∈ ryo.Planar.ExceptionalActualCenters.unstableCenters Q' P' i ↔
      x ∈ ryo.Planar.ExceptionalActualCenters.unstableCenters Q P i := by
  have h0 := candidateScope_image_of_view VQ x hcoverAux0 hcoverQuot0
  have h1 := candidateScope_image_of_view VQ x hcoverAux1 hcoverQuot1
  simp only [ryo.Planar.ExceptionalActualCenters.unstableCenters,
    Finset.mem_filter, hactiveP]
  rw [← candidateScope_eq_targetsAt Q x,
    ← candidateScope_eq_targetsAt Q' (τ x)]
  rw [h0]
  rw [← candidateScope_eq_targetsAt (r := 5^(i+1)) Q x,
    ← candidateScope_eq_targetsAt (r := 5^(i+1)) Q' (τ x)]
  rw [h1]
  simp only [ne_eq, Finset.image_inj τ.injective]

/-- Public scope transport interface for the actual eligible-zero-source
    decision; it reads all possible candidates, including those rejected by
    the bit or highest-bin rule. -/
theorem PhysicalViewOn.candidateScope_local
    {n r : ℕ} {G G' : SimpleGraph (Fin n)}
    {S : State G} {S' : State G'}
    {σ τ : Equiv.Perm (Fin n)} {W : Finset (Fin n)}
    (V : PhysicalViewOn S S' σ τ W) (x : Fin n)
    (hcoverAux : ∀ a,
      (ryo.StableTargets.within S.auxiliary (r+1) x a ∨
       ryo.StableTargets.within S'.auxiliary (r+1) (τ x) (τ a)) → a ∈ W)
    (hcoverQuot : ∀ z t,
      (ryo.StableTargets.within S.auxiliary r x z ∨
       ryo.StableTargets.within S'.auxiliary r (τ x) (τ z)) →
      ((quotient S.H S.active S.bag).Adj z t ∨
       (quotient S'.H S'.active S'.bag).Adj (τ z) (τ t)) → t ∈ W) :
    candidateScope S' r (τ x) = (candidateScope S r x).image τ :=
  candidateScope_image_of_view V x hcoverAux hcoverQuot

end ryo.Planar.TargetChoice
end Unit164
section Unit165
-- ryo.TargetLocalPZActive
open Finset SimpleGraph
open scoped Classical
namespace ryo.Planar.TargetChoice
open ryo.Planar.BagState
open ryo.Planar.ExceptionalActualCenters

/-- The two actual exceptional discards require only Q's physical view and
    one P-active bit at the inspected source, not a P-view on the outer ball. -/
theorem PhysicalViewOn.actual_P_Z_active_local
    {n i J k B : ℕ} {G G' : SimpleGraph (Fin n)}
    {Q : State G} {Q' : State G'}
    {σ τ : Equiv.Perm (Fin n)} {W : Finset (Fin n)}
    (VQ : PhysicalViewOn Q Q' σ τ W)
    (x : Fin n) (hx : x ∈ W)
    (hcoverAuxJ : ∀ a,
      (ryo.StableTargets.within Q.auxiliary (5^J+1) x a ∨
       ryo.StableTargets.within Q'.auxiliary (5^J+1) (τ x) (τ a)) → a ∈ W)
    (hcoverQuotJ : ∀ z t,
      (ryo.StableTargets.within Q.auxiliary (5^J) x z ∨
       ryo.StableTargets.within Q'.auxiliary (5^J) (τ x) (τ z)) →
      ((quotient Q.H Q.active Q.bag).Adj z t ∨
       (quotient Q'.H Q'.active Q'.bag).Adj (τ z) (τ t)) → t ∈ W)
    (hcoverAux0 : ∀ a,
      (ryo.StableTargets.within Q.auxiliary (5^i+1) x a ∨
       ryo.StableTargets.within Q'.auxiliary (5^i+1) (τ x) (τ a)) → a ∈ W)
    (hcoverQuot0 : ∀ z t,
      (ryo.StableTargets.within Q.auxiliary (5^i) x z ∨
       ryo.StableTargets.within Q'.auxiliary (5^i) (τ x) (τ z)) →
      ((quotient Q.H Q.active Q.bag).Adj z t ∨
       (quotient Q'.H Q'.active Q'.bag).Adj (τ z) (τ t)) → t ∈ W)
    (hcoverAux1 : ∀ a,
      (ryo.StableTargets.within Q.auxiliary (5^(i+1)+1) x a ∨
       ryo.StableTargets.within Q'.auxiliary (5^(i+1)+1) (τ x) (τ a)) → a ∈ W)
    (hcoverQuot1 : ∀ z t,
      (ryo.StableTargets.within Q.auxiliary (5^(i+1)) x z ∨
       ryo.StableTargets.within Q'.auxiliary (5^(i+1)) (τ x) (τ z)) →
      ((quotient Q.H Q.active Q.bag).Adj z t ∨
       (quotient Q'.H Q'.active Q'.bag).Adj (τ z) (τ t)) → t ∈ W) :
    let P := Q.discard ((Finset.range (scaleCount Q)).biUnion
      (centers Q (5^J) (2^k) B))
    let P' := Q'.discard ((Finset.range (scaleCount Q')).biUnion
      (centers Q' (5^J) (2^k) B))
    let Z := P.discard (unstableCenters Q P i)
    let Z' := P'.discard (unstableCenters Q' P' i)
    (τ x ∈ P'.active ↔ x ∈ P.active) ∧
      (τ x ∈ Z'.active ↔ x ∈ Z.active) := by
  dsimp only
  have hE := VQ.exceptionalDiscard_local (r := 5^J)
    (A := 2^k) (B := B) x hx hcoverAuxJ hcoverQuotJ
  have hP : τ x ∈
      (Q'.discard ((Finset.range (scaleCount Q')).biUnion
        (centers Q' (5^J) (2^k) B))).active ↔
      x ∈ (Q.discard ((Finset.range (scaleCount Q)).biUnion
        (centers Q (5^J) (2^k) B))).active := by
    simp only [State.discard_active, Finset.mem_sdiff]
    exact and_congr (VQ.active x hx) (not_congr hE)
  have hU := VQ.unstableCenters_local_of_active x hP
    hcoverAux0 hcoverQuot0 hcoverAux1 hcoverQuot1
  refine ⟨hP, ?_⟩
  simp only [State.discard_active, Finset.mem_sdiff]
  exact and_congr (by simpa only [State.discard_active, Finset.mem_sdiff] using hP)
    (not_congr hU)

end ryo.Planar.TargetChoice
end Unit165
section Unit166
-- ryo.TargetLocalEligibleChoice
open Finset SimpleGraph
open scoped Classical
namespace ryo.Planar.TargetChoice
open ryo.Planar.BagState

/-- A single source's actual eligible-zero and highest-target decisions from
    one physical view on the auxiliary ball and quotient rim. -/
theorem PhysicalViewOn.eligible_choice_local_at
    {n r : ℕ} {G G' : SimpleGraph (Fin n)}
    {Q : State G} {Q' : State G'} {Z : State G} {Z' : State G'}
    {σ τ : Equiv.Perm (Fin n)} {W : Finset (Fin n)}
    (VQ : PhysicalViewOn Q Q' σ τ W)
    (bin bin' : Fin n → ℕ) (bit : ℕ → Bool)
    (hbin : ∀ t ∈ W, bin' (τ t) = bin t)
    (x : Fin n) (hx : x ∈ W)
    (hactiveZ : τ x ∈ Z'.active ↔ x ∈ Z.active)
    (hcoverAux : ∀ a,
      (ryo.StableTargets.within Q.auxiliary (r+1) x a ∨
       ryo.StableTargets.within Q'.auxiliary (r+1) (τ x) (τ a)) → a ∈ W)
    (hcoverQuot : ∀ z t,
      (ryo.StableTargets.within Q.auxiliary r x z ∨
       ryo.StableTargets.within Q'.auxiliary r (τ x) (τ z)) →
      ((quotient Q.H Q.active Q.bag).Adj z t ∨
       (quotient Q'.H Q'.active Q'.bag).Adj (τ z) (τ t)) → t ∈ W) :
    (τ x ∈ eligibleZeroSources Q' Z' r bin' bit ↔
      x ∈ eligibleZeroSources Q Z r bin bit) ∧
    highestTargets Q' r bin' bit (τ x) =
      (highestTargets Q r bin bit x).image τ := by
  have hscopeEq := VQ.candidateScope_local x hcoverAux hcoverQuot
  have hscope : ∀ t, t ∈ candidateScope Q r x ↔
      τ t ∈ candidateScope Q' r (τ x) := by
    intro t
    rw [hscopeEq]
    simp
  have htargetW : ∀ t ∈ candidateScope Q r x, t ∈ W := by
    intro t ht
    obtain ⟨z, hz, hzt⟩ := (Finset.mem_filter.mp ht).2
    exact hcoverQuot z t (Or.inl hz) (Or.inl hzt.1)
  exact ⟨eligibleZeroSources_local_at Q Q' Z Z' r bin bin' bit τ x
      hscope (fun t ht => hbin t (htargetW t ht))
      (hbin x hx) hactiveZ,
    VQ.highestTargets_local x hcoverAux hcoverQuot bin bin' bit
      (fun t ht => hbin t (htargetW t ht))⟩

end ryo.Planar.TargetChoice
end Unit166
section Unit167
-- ryo.TargetActualLocalR0Choice
open Finset SimpleGraph
open scoped Classical
namespace ryo.Planar.TargetChoice
open ryo.Planar.BagState
open ryo.Planar.ExceptionalActualCenters

/-- One buffered Q-view determines the actual P/Z active decisions,
    eligible-zero sources, and highest-target choice at one rooted source. -/
theorem PhysicalViewOn.actual_R0_choice_local_at
    {n i J k B q L D : ℕ} {G G' : SimpleGraph (Fin n)}
    {Q : State G} {Q' : State G'}
    {σ τ : Equiv.Perm (Fin n)} (u x : Fin n)
    (VQ : PhysicalViewOn Q Q' σ τ (supportRootDomain Q D u))
    (houter : ∀ a, τ a ∈ supportRootDomain Q' D (σ u) ↔
      a ∈ supportRootDomain Q D u)
    (hself : SelfSupported Q) (hself' : SelfSupported Q')
    (hdiam : ∀ z ∈ Q.active,
      ∀ a b : (Q.support z : Set (Fin n)),
      ∃ path : (G.induce (Q.support z : Set (Fin n))).Walk a b,
        path.length ≤ L)
    (hdiam' : ∀ z ∈ Q'.active,
      ∀ a b : (Q'.support z : Set (Fin n)),
      ∃ path : (G'.induce (Q'.support z : Set (Fin n))).Walk a b,
        path.length ≤ L)
    (hx : x ∈ supportRootDomain Q q u)
    (hx' : τ x ∈ supportRootDomain Q' q (σ u))
    (hDJ : q + (5^J+2)*(L+1) ≤ D)
    (hD0 : q + (5^i+2)*(L+1) ≤ D)
    (hD1 : q + (5^(i+1)+2)*(L+1) ≤ D)
    (bin bin' : Fin n → ℕ) (bit : ℕ → Bool)
    (hbin : ∀ t ∈ supportRootDomain Q D u, bin' (τ t) = bin t) :
    let P := Q.discard ((Finset.range (scaleCount Q)).biUnion
      (centers Q (5^J) (2^k) B))
    let P' := Q'.discard ((Finset.range (scaleCount Q')).biUnion
      (centers Q' (5^J) (2^k) B))
    let Z := P.discard (unstableCenters Q P i)
    let Z' := P'.discard (unstableCenters Q' P' i)
    (τ x ∈ Z'.active ↔ x ∈ Z.active) ∧
    (τ x ∈ eligibleZeroSources Q' Z' (5^i) bin' bit ↔
      x ∈ eligibleZeroSources Q Z (5^i) bin bit) ∧
    highestTargets Q' (5^i) bin' bit (τ x) =
      (highestTargets Q (5^i) bin bit x).image τ := by
  have hxW : x ∈ supportRootDomain Q D u :=
    supportRootDomain_mono Q u x (by omega : q ≤ D) hx
  have hJ := two_sided_decision_rim_in_outer_domain Q Q' σ τ u x
    VQ hself hself' hdiam hdiam' hx hx' hDJ houter
  have h0 := two_sided_decision_rim_in_outer_domain Q Q' σ τ u x
    VQ hself hself' hdiam hdiam' hx hx' hD0 houter
  have h1 := two_sided_decision_rim_in_outer_domain Q Q' σ τ u x
    VQ hself hself' hdiam hdiam' hx hx' hD1 houter
  have hPZ := VQ.actual_P_Z_active_local (i := i) (J := J)
    (k := k) (B := B) x hxW hJ.1 hJ.2 h0.1 h0.2 h1.1 h1.2
  have hRC := VQ.eligible_choice_local_at bin bin' bit hbin x hxW
    hPZ.2 h0.1 h0.2
  exact ⟨hPZ.2, hRC.1, hRC.2⟩

end ryo.Planar.TargetChoice
end Unit167
section Unit169
-- ryo.TargetSixthLeftClosure
open Finset SimpleGraph
open scoped Classical
namespace ryo.Planar.TargetChoice
open ryo.Planar.BagState
open ryo.Planar.ChoiceFamily

/-- A source whose support meets the inner ball has its complete actual
    highest-target equality fiber and its selected targets inside one outer
    support-root domain. The fiber radius dominates the target radius. -/
theorem highest_target_fiber_and_targets_in_supportRootDomain
    {n q₀ r L : ℕ} {G : SimpleGraph (Fin n)}
    (S : State G) (hself : SelfSupported S)
    (hdiam : ∀ z ∈ S.active,
      ∀ a b : (S.support z : Set (Fin n)),
      ∃ path : (G.induce (S.support z : Set (Fin n))).Walk a b,
        path.length ≤ L)
    (bin : Fin n → ℕ) (bit : ℕ → Bool)
    (R : Finset (Fin n)) (hRactive : R ⊆ S.active)
    (hRnonempty : ∀ x ∈ R, (highestTargets S r bin bit x).Nonempty)
    (u p : Fin n) (hpR : p ∈ R)
    (hpInner : p ∈ supportRootDomain S q₀ u) :
    (∀ z ∈ fiber R (highestTargets S r bin bit) p,
      z ∈ supportRootDomain S (q₀ + (2*r+3)*(L+1)) u) ∧
    (∀ t ∈ highestTargets S r bin bit (rep R (highestTargets S r bin bit) p),
      t ∈ supportRootDomain S (q₀ + (2*r+3)*(L+1)) u) := by
  obtain ⟨_, w, hw, hwNear⟩ :=
    (mem_supportRootDomain_iff S q₀ u p).1 hpInner
  have hpActive : p ∈ S.active := hRactive hpR
  constructor
  · intro z hz
    have hzR : z ∈ R := (Finset.mem_filter.mp hz).1
    have hzActive : z ∈ S.active := hRactive hzR
    have hzSupport : z ∈ S.support z := hself z hzActive
    have haug := equal_highest_targets_within S r bin bit p z
      (Finset.mem_filter.mp hz).2.symm (hRnonempty p hpR)
    have hzNear := augmented_support_within_original_ball S L q₀
      (2*r+2) hdiam u p z hpActive haug
      ⟨w, hw, hwNear⟩ z hzSupport
    exact (mem_supportRootDomain_iff S _ u z).2
      ⟨hzActive, z, hzSupport, by simpa only
        [show (2*r+2)+1 = 2*r+3 by omega] using hzNear⟩
  · intro t ht
    have hrepChoice : highestTargets S r bin bit
        (rep R (highestTargets S r bin bit) p) =
        highestTargets S r bin bit p :=
      rep_choice R (highestTargets S r bin bit) hpR
    rw [hrepChoice] at ht
    have htActive : t ∈ S.active :=
      (highestTargets_reachable S r bin bit p t ht).2.2
    have htSupport : t ∈ S.support t := hself t htActive
    have haug := highestTarget_within_augmented S r bin bit p t ht
    have htNear := augmented_support_within_original_ball S L q₀
      (r+1) hdiam u p t hpActive haug
      ⟨w, hw, hwNear⟩ t htSupport
    exact (mem_supportRootDomain_iff S _ u t).2
      ⟨htActive, t, htSupport,
        ryo.StableTargets.within_mono
          (by simpa only [show (r+1)+1 = r+2 by omega] using htNear)
          (Nat.add_le_add_left
            (Nat.mul_le_mul_right (L+1) (by omega : r+2 ≤ 2*r+3)) q₀)⟩

/-- A right q-near actual output representative anchors a left source at
    inner radius q+Lnew. The actual nonempty highest-target geometry then
    covers its entire left equality fiber and all its chosen targets at
    D=q+Lnew+(2r+3)(L+1). -/
theorem right_output_source_left_fiber_and_targets_in_outer_domain
    {n q r L Lnew : ℕ} {G G' : SimpleGraph (Fin n)}
    (S : State G) (S' live' M' : State G')
    (σ τ : Equiv.Perm (Fin n)) (u : Fin n)
    (bin : Fin n → ℕ) (bit : ℕ → Bool)
    (R R' : Finset (Fin n)) (choice' : Fin n → Finset (Fin n))
    (hphysical' : SixthPhysicalOutput live' M' R' choice'
      (fun x => (insert x (others R' choice' x)).biUnion
        (ryo.StableCorridors.corridor S'.auxiliary S'.support r)))
    (hRactive : R ⊆ S.active) (hRactive' : R' ⊆ S'.active)
    (hRnonempty : ∀ x ∈ R, (highestTargets S r bin bit x).Nonempty)
    (hself : SelfSupported S) (hself' : SelfSupported S')
    (hdiam : ∀ z ∈ S.active,
      ∀ a b : (S.support z : Set (Fin n)),
      ∃ path : (G.induce (S.support z : Set (Fin n))).Walk a b,
        path.length ≤ L)
    (hdiamM' : ∀ j ∈ M'.active,
      ∀ a b : (M'.support j : Set (Fin n)),
      ∃ path : (G'.induce (M'.support j : Set (Fin n))).Walk a b,
        path.length ≤ Lnew)
    (V : PhysicalViewOn S S' σ τ
      (supportRootDomain S (q + Lnew + (2*r+3)*(L+1)) u))
    (houter : ∀ x, τ x ∈ supportRootDomain S'
        (q + Lnew + (2*r+3)*(L+1)) (σ u) ↔
      x ∈ supportRootDomain S
        (q + Lnew + (2*r+3)*(L+1)) u)
    (hwalkInner : ∀ w,
      ryo.StableTargets.within G (q + Lnew) u w ↔
      ryo.StableTargets.within G' (q + Lnew) (σ u) (σ w))
    (hR : ∀ p ∈ supportRootDomain S
        (q + Lnew + (2*r+3)*(L+1)) u,
      τ p ∈ R' ↔ p ∈ R)
    (j' : Fin n) (hj' : j' ∈ indices R' choice')
    (hj'Domain : j' ∈ supportRootDomain M' q (σ u)) :
    let p := τ.symm j'
    (∀ z ∈ fiber R (highestTargets S r bin bit) p,
      z ∈ supportRootDomain S
        (q + Lnew + (2*r+3)*(L+1)) u) ∧
    (∀ t ∈ highestTargets S r bin bit
        (rep R (highestTargets S r bin bit) p),
      t ∈ supportRootDomain S
        (q + Lnew + (2*r+3)*(L+1)) u) := by
  let p := τ.symm j'
  let D := q + Lnew + (2*r+3)*(L+1)
  have hinner := V.inner_domain_transport_of_outer u
    (by omega : q + Lnew ≤ D) houter hwalkInner
  have hj'R : j' ∈ R' := ((indexed_fibers R' choice').1 j' hj').1
  have hj'Fiber : j' ∈ fiber R' choice' j' :=
    Finset.mem_filter.mpr ⟨hj'R, rfl⟩
  have hpRight := sixthPhysicalOutput_output_domain_fiber_old_domain
    S' live' M' R' choice' hphysical' hRactive' hself' hdiamM'
    (σ u) j' j' hj' hj'Domain hj'Fiber
  have hpInner : p ∈ supportRootDomain S (q + Lnew) u :=
    (hinner p).1 (by simpa [p] using hpRight)
  have hpOuter : p ∈ supportRootDomain S D u :=
    supportRootDomain_mono S u p (by omega) hpInner
  have hpR : p ∈ R := (hR p hpOuter).1 (by simpa [p] using hj'R)
  simpa [p, D] using
    highest_target_fiber_and_targets_in_supportRootDomain
      S hself hdiam bin bit R hRactive hRnonempty
      u p hpR hpInner

end ryo.Planar.TargetChoice
end Unit169
section Unit170
-- ryo.TargetActualSmallDecision
open Finset SimpleGraph
open scoped Classical
namespace ryo.Planar.TargetChoice
open ryo.Planar.BagState
open ryo.Planar.ChoiceFamily

/-- The global equal-choice mass test is local at a rooted source when
    actual R₀/choice decisions are known only on the bounded fiber domain. -/
theorem PhysicalViewOn.smallSources_local_of_inner_decisions
    {n q r L D : ℕ} {G G' : SimpleGraph (Fin n)}
    (Q : State G) (Q' : State G')
    (σ τ : Equiv.Perm (Fin n)) (u x : Fin n)
    (bin bin' : Fin n → ℕ) (bit : ℕ → Bool)
    (R₀ R₀' : Finset (Fin n)) (ρ : ℝ) (F : ℕ)
    (VQ : PhysicalViewOn Q Q' σ τ (supportRootDomain Q D u))
    (hD : q + (2*r+3)*(L+1) ≤ D)
    (hdomDec : ∀ z, τ z ∈ supportRootDomain Q'
        (q + (2*r+3)*(L+1)) (σ u) ↔
      z ∈ supportRootDomain Q (q + (2*r+3)*(L+1)) u)
    (hR₀active : R₀ ⊆ Q.active) (hR₀active' : R₀' ⊆ Q'.active)
    (hR₀nonempty : ∀ z ∈ R₀, (highestTargets Q r bin bit z).Nonempty)
    (hR₀nonempty' : ∀ z ∈ R₀', (highestTargets Q' r bin' bit z).Nonempty)
    (hself : SelfSupported Q) (hself' : SelfSupported Q')
    (hdiam : ∀ z ∈ Q.active,
      ∀ a b : (Q.support z : Set (Fin n)),
      ∃ path : (G.induce (Q.support z : Set (Fin n))).Walk a b,
        path.length ≤ L)
    (hdiam' : ∀ z ∈ Q'.active,
      ∀ a b : (Q'.support z : Set (Fin n)),
      ∃ path : (G'.induce (Q'.support z : Set (Fin n))).Walk a b,
        path.length ≤ L)
    (hx : x ∈ supportRootDomain Q q u)
    (hx' : τ x ∈ supportRootDomain Q' q (σ u))
    (hR₀dec : ∀ z ∈ supportRootDomain Q (q + (2*r+3)*(L+1)) u,
      τ z ∈ R₀' ↔ z ∈ R₀)
    (hchoiceDec : ∀ z ∈ supportRootDomain Q (q + (2*r+3)*(L+1)) u,
      highestTargets Q' r bin' bit (τ z) =
        (highestTargets Q r bin bit z).image τ) :
    τ x ∈ smallSources Q' R₀' (highestTargets Q' r bin' bit) ρ F ↔
      x ∈ smallSources Q R₀ (highestTargets Q r bin bit) ρ F := by
  let qdec := q + (2*r+3)*(L+1)
  let Wdec := supportRootDomain Q qdec u
  have hsub : Wdec ⊆ supportRootDomain Q D u := by
    intro z hz
    exact supportRootDomain_mono Q u z hD hz
  have hxDec : x ∈ Wdec :=
    supportRootDomain_mono Q u x (by omega : q ≤ qdec) hx
  have hRx := hR₀dec x hxDec
  by_cases hxR : x ∈ R₀
  · have hxR' : τ x ∈ R₀' := hRx.2 hxR
    have hleft := highest_target_fiber_and_targets_in_supportRootDomain
      Q hself hdiam bin bit R₀ hR₀active hR₀nonempty u x hxR hx
    have hright := highest_target_fiber_and_targets_in_supportRootDomain
      Q' hself' hdiam' bin' bit R₀' hR₀active' hR₀nonempty'
      (σ u) (τ x) hxR' hx'
    have hleftCover : ∀ z ∈ R₀,
        highestTargets Q r bin bit z = highestTargets Q r bin bit x →
        z ∈ Wdec := by
      intro z hzR hzEq
      exact hleft.1 z (Finset.mem_filter.mpr ⟨hzR, hzEq⟩)
    have hrightCover : ∀ z' ∈ R₀',
        highestTargets Q' r bin' bit z' =
          highestTargets Q' r bin' bit (τ x) → τ.symm z' ∈ Wdec := by
      intro z' hzR hzEq
      have hzDec := hright.1 z' (Finset.mem_filter.mpr ⟨hzR, hzEq⟩)
      exact (hdomDec (τ.symm z')).1 (by simpa [qdec] using hzDec)
    have htargets : ∀ t ∈ highestTargets Q r bin bit x,
        t ∈ supportRootDomain Q D u := by
      intro t ht
      have htDec := hleft.2 t (by
        simpa [rep_choice R₀ (highestTargets Q r bin bit) hxR] using ht)
      exact hsub (by simpa [Wdec, qdec] using htDec)
    exact VQ.smallSources_local_at hsub R₀ R₀'
      (highestTargets Q r bin bit) (highestTargets Q' r bin' bit)
      ρ F hR₀dec hchoiceDec x hxDec hleftCover hrightCover htargets
  · have hxR' : τ x ∉ R₀' := fun h => hxR (hRx.1 h)
    simp [smallSources, hxR, hxR']

end ryo.Planar.TargetChoice
end Unit170
section Unit171
-- ryo.TargetActualLiveRDecision
open Finset SimpleGraph
open scoped Classical
namespace ryo.Planar.TargetChoice
open ryo.Planar.BagState
open ryo.Planar.ExceptionalActualCenters

/-- The actual sixth-stage small discard, surviving R, and live active bit
    at an inner source are determined by one outer Q view. -/
theorem PhysicalViewOn.actual_live_R_choice_local_at
    {n i J k B q L D F : ℕ} {G G' : SimpleGraph (Fin n)}
    {Q : State G} {Q' : State G'}
    {σ τ : Equiv.Perm (Fin n)} (u x : Fin n)
    (VQ : PhysicalViewOn Q Q' σ τ (supportRootDomain Q D u))
    (houter : ∀ a, τ a ∈ supportRootDomain Q' D (σ u) ↔
      a ∈ supportRootDomain Q D u)
    (hself : SelfSupported Q) (hself' : SelfSupported Q')
    (hdiam : ∀ z ∈ Q.active,
      ∀ a b : (Q.support z : Set (Fin n)),
      ∃ path : (G.induce (Q.support z : Set (Fin n))).Walk a b,
        path.length ≤ L)
    (hdiam' : ∀ z ∈ Q'.active,
      ∀ a b : (Q'.support z : Set (Fin n)),
      ∃ path : (G'.induce (Q'.support z : Set (Fin n))).Walk a b,
        path.length ≤ L)
    (hx : x ∈ supportRootDomain Q q u)
    (hD : q + (2*5^i+3)*(L+1) ≤ D)
    (hDJ : q + (2*5^i+3)*(L+1) + (5^J+2)*(L+1) ≤ D)
    (hD0 : q + (2*5^i+3)*(L+1) + (5^i+2)*(L+1) ≤ D)
    (hD1 : q + (2*5^i+3)*(L+1) + (5^(i+1)+2)*(L+1) ≤ D)
    (hwalkq : ∀ w,
      ryo.StableTargets.within G q u w ↔
      ryo.StableTargets.within G' q (σ u) (σ w))
    (hwalkDec : ∀ w,
      ryo.StableTargets.within G
        (q + (2*5^i+3)*(L+1)) u w ↔
      ryo.StableTargets.within G'
        (q + (2*5^i+3)*(L+1)) (σ u) (σ w))
    (bin bin' : Fin n → ℕ) (bit : ℕ → Bool)
    (hbin : ∀ t ∈ supportRootDomain Q D u, bin' (τ t) = bin t)
    (ρ : ℝ) :
    let P := Q.discard ((Finset.range (scaleCount Q)).biUnion
      (centers Q (5^J) (2^k) B))
    let P' := Q'.discard ((Finset.range (scaleCount Q')).biUnion
      (centers Q' (5^J) (2^k) B))
    let Z := P.discard (unstableCenters Q P i)
    let Z' := P'.discard (unstableCenters Q' P' i)
    let R₀ := eligibleZeroSources Q Z (5^i) bin bit
    let R₀' := eligibleZeroSources Q' Z' (5^i) bin' bit
    let choice := highestTargets Q (5^i) bin bit
    let choice' := highestTargets Q' (5^i) bin' bit
    let small := smallSources Q R₀ choice ρ F
    let small' := smallSources Q' R₀' choice' ρ F
    let R := R₀ \ small
    let R' := R₀' \ small'
    let live := Z.discard small
    let live' := Z'.discard small'
    (τ x ∈ R' ↔ x ∈ R) ∧
    (τ x ∈ live'.active ↔ x ∈ live.active) ∧
    choice' (τ x) = (choice x).image τ := by
  let qdec := q + (2*5^i+3)*(L+1)
  let P := Q.discard ((Finset.range (scaleCount Q)).biUnion
    (centers Q (5^J) (2^k) B))
  let P' := Q'.discard ((Finset.range (scaleCount Q')).biUnion
    (centers Q' (5^J) (2^k) B))
  let Z := P.discard (unstableCenters Q P i)
  let Z' := P'.discard (unstableCenters Q' P' i)
  let R₀ := eligibleZeroSources Q Z (5^i) bin bit
  let R₀' := eligibleZeroSources Q' Z' (5^i) bin' bit
  let choice := highestTargets Q (5^i) bin bit
  let choice' := highestTargets Q' (5^i) bin' bit
  let small := smallSources Q R₀ choice ρ F
  let small' := smallSources Q' R₀' choice' ρ F
  have hdomq := VQ.inner_domain_transport_of_outer u
    (by omega : q ≤ D) houter hwalkq
  have hdomDec := VQ.inner_domain_transport_of_outer u
    hD houter hwalkDec
  have hx' : τ x ∈ supportRootDomain Q' q (σ u) := (hdomq x).2 hx
  have hdec : ∀ z ∈ supportRootDomain Q qdec u,
      (τ z ∈ Z'.active ↔ z ∈ Z.active) ∧
      (τ z ∈ R₀' ↔ z ∈ R₀) ∧ choice' (τ z) = (choice z).image τ := by
    intro z hz
    have hz' : τ z ∈ supportRootDomain Q' qdec (σ u) :=
      (hdomDec z).2 hz
    exact VQ.actual_R0_choice_local_at u z houter hself hself'
      hdiam hdiam' hz hz' hDJ hD0 hD1 bin bin' bit hbin
  have hR₀active : R₀ ⊆ Q.active := by
    intro z hz
    have hzZ : z ∈ Z.active := (Finset.mem_filter.mp hz).1
    change z ∈ P.active \ unstableCenters Q P i at hzZ
    have hzP : z ∈ P.active := (Finset.mem_sdiff.mp hzZ).1
    change z ∈ Q.active \ ((Finset.range (scaleCount Q)).biUnion
      (centers Q (5^J) (2^k) B)) at hzP
    exact (Finset.mem_sdiff.mp hzP).1
  have hR₀active' : R₀' ⊆ Q'.active := by
    intro z hz
    have hzZ : z ∈ Z'.active := (Finset.mem_filter.mp hz).1
    change z ∈ P'.active \ unstableCenters Q' P' i at hzZ
    have hzP : z ∈ P'.active := (Finset.mem_sdiff.mp hzZ).1
    change z ∈ Q'.active \ ((Finset.range (scaleCount Q')).biUnion
      (centers Q' (5^J) (2^k) B)) at hzP
    exact (Finset.mem_sdiff.mp hzP).1
  have hR₀nonempty : ∀ z ∈ R₀, (choice z).Nonempty := by
    intro z hz
    exact (highestTargets_spec Q (5^i) bin bit z).2
      (Finset.mem_filter.mp hz).2.2
  have hR₀nonempty' : ∀ z ∈ R₀', (choice' z).Nonempty := by
    intro z hz
    exact (highestTargets_spec Q' (5^i) bin' bit z).2
      (Finset.mem_filter.mp hz).2.2
  have hsmall : τ x ∈ small' ↔ x ∈ small :=
    PhysicalViewOn.smallSources_local_of_inner_decisions Q Q' σ τ u x bin bin' bit
      R₀ R₀' ρ F VQ hD hdomDec hR₀active hR₀active'
      hR₀nonempty hR₀nonempty' hself hself' hdiam hdiam' hx hx'
      (fun z hz => (hdec z hz).2.1)
      (fun z hz => (hdec z hz).2.2)
  have hxDec : x ∈ supportRootDomain Q qdec u :=
    supportRootDomain_mono Q u x (by omega : q ≤ qdec) hx
  have hAtX := hdec x hxDec
  dsimp only
  constructor
  · simp only [Finset.mem_sdiff]
    exact and_congr hAtX.2.1 (not_congr hsmall)
  · constructor
    · change (τ x ∈ Z'.active \ small') ↔ (x ∈ Z.active \ small)
      simp only [Finset.mem_sdiff]
      exact and_congr hAtX.1 (not_congr hsmall)
    · exact hAtX.2.2

end ryo.Planar.TargetChoice
end Unit171
section Unit172
-- ryo.TargetLiveRestriction
open Finset SimpleGraph
open scoped Classical
namespace ryo.Planar.TargetChoice
open ryo.Planar.BagState

/-- All physical fields of a state obtained only by discarding whole bags. -/
structure StateRestriction {n : ℕ} {G : SimpleGraph (Fin n)}
    (Q live : State G) : Prop where
  active_subset : live.active ⊆ Q.active
  bag : live.bag = Q.bag
  support : live.support = Q.support
  marked : ∀ a b, live.marked.Adj a b ↔
    Q.marked.Adj a b ∧ a ∈ live.active ∧ b ∈ live.active
  H : ∀ u v, live.H.Adj u v ↔
    Q.H.Adj u v ∧ u ∈ live.active.biUnion Q.bag ∧
      v ∈ live.active.biUnion Q.bag

theorem StateRestriction.discard
    {n : ℕ} {G : SimpleGraph (Fin n)}
    (Q : State G) (R : Finset (Fin n)) :
    StateRestriction Q (Q.discard R) := by
  refine ⟨Finset.sdiff_subset, rfl, rfl, ?_, ?_⟩
  · intro a b
    rfl
  · intro u v
    rfl

theorem StateRestriction.trans
    {n : ℕ} {G : SimpleGraph (Fin n)}
    {Q A B : State G}
    (hQA : StateRestriction Q A) (hAB : StateRestriction A B) :
    StateRestriction Q B := by
  have hBA : B.active ⊆ A.active := hAB.active_subset
  have hBQ : B.active ⊆ Q.active := hBA.trans hQA.active_subset
  have hcover : B.active.biUnion Q.bag ⊆ A.active.biUnion Q.bag := by
    intro v hv
    obtain ⟨a, ha, hba⟩ := Finset.mem_biUnion.mp hv
    exact Finset.mem_biUnion.mpr ⟨a, hBA ha, hba⟩
  refine ⟨hBQ, hAB.bag.trans hQA.bag,
    hAB.support.trans hQA.support, ?_, ?_⟩
  · intro a b
    rw [hAB.marked, hQA.marked]
    constructor
    · rintro ⟨⟨hm, haA, hbA⟩, haB, hbB⟩
      exact ⟨hm, haB, hbB⟩
    · rintro ⟨hm, haB, hbB⟩
      exact ⟨⟨hm, hBA haB, hBA hbB⟩, haB, hbB⟩
  · intro u v
    have hcovA : A.active.biUnion A.bag = A.active.biUnion Q.bag := by
      rw [hQA.bag]
    have hcovB : B.active.biUnion A.bag = B.active.biUnion Q.bag := by
      rw [hQA.bag]
    rw [hAB.H, hQA.H, hcovB]
    constructor
    · rintro ⟨⟨huv, huA, hvA⟩, huB, hvB⟩
      exact ⟨huv, huB, hvB⟩
    · rintro ⟨huv, huB, hvB⟩
      exact ⟨⟨huv, hcover huB, hcover hvB⟩, huB, hvB⟩

/-- Three successive actual discards are one restriction of frozen Q. -/
theorem StateRestriction.discard_three
    {n : ℕ} {G : SimpleGraph (Fin n)}
    (Q : State G) (E U small : Finset (Fin n)) :
    StateRestriction Q (((Q.discard E).discard U).discard small) :=
  (StateRestriction.discard Q E).trans
    ((StateRestriction.discard (Q.discard E) U).trans
      (StateRestriction.discard ((Q.discard E).discard U) small))

private theorem covered_iff_active_of_restriction
    {n : ℕ} {G : SimpleGraph (Fin n)}
    {Q live : State G} (h : StateRestriction Q live)
    (a u : Fin n) (ha : a ∈ Q.active) (hu : u ∈ Q.bag a) :
    u ∈ live.active.biUnion Q.bag ↔ a ∈ live.active := by
  constructor
  · intro hc
    obtain ⟨b, hb, hub⟩ := Finset.mem_biUnion.mp hc
    have hab := Q.bag_unique ha (h.active_subset hb) hu hub
    simpa [hab] using hb
  · intro haLive
    exact Finset.mem_biUnion.mpr ⟨a, haLive, hu⟩

/-- A Q-view restricts to the actual live states when their active decisions
    agree locally; no intermediate P-view is needed. -/
theorem PhysicalViewOn.restriction
    {n : ℕ} {G G' : SimpleGraph (Fin n)}
    {Q : State G} {Q' : State G'}
    {live : State G} {live' : State G'}
    {σ τ : Equiv.Perm (Fin n)} {W : Finset (Fin n)}
    (VQ : PhysicalViewOn Q Q' σ τ W)
    (hQactive : ∀ a ∈ W, a ∈ Q.active)
    (hL : StateRestriction Q live)
    (hL' : StateRestriction Q' live')
    (hactive : ∀ a ∈ W, τ a ∈ live'.active ↔ a ∈ live.active) :
    PhysicalViewOn live live' σ τ W := by
  refine ⟨hactive, ?_, ?_, ?_, ?_, ?_⟩
  · intro a ha
    rw [hL.bag, hL'.bag]
    exact VQ.bag a ha
  · intro a ha
    rw [hL.support, hL'.support]
    exact VQ.support a ha
  · intro a ha b hb
    rw [hL.marked, hL'.marked, VQ.marked a ha b hb,
      hactive a ha, hactive b hb]
  · intro a ha b hb u hu v hv
    have hua : u ∈ Q.bag a := by simpa [hL.bag] using hu
    have hvb : v ∈ Q.bag b := by simpa [hL.bag] using hv
    have ha' : τ a ∈ Q'.active := (VQ.active a ha).2 (hQactive a ha)
    have hb' : τ b ∈ Q'.active := (VQ.active b hb).2 (hQactive b hb)
    have hu' : σ u ∈ Q'.bag (τ a) := by
      rw [VQ.bag a ha]
      exact Finset.mem_image.mpr ⟨u, hua, rfl⟩
    have hv' : σ v ∈ Q'.bag (τ b) := by
      rw [VQ.bag b hb]
      exact Finset.mem_image.mpr ⟨v, hvb, rfl⟩
    rw [hL.H, hL'.H,
      covered_iff_active_of_restriction hL a u (hQactive a ha) hua,
      covered_iff_active_of_restriction hL b v (hQactive b hb) hvb,
      covered_iff_active_of_restriction hL' (τ a) (σ u) ha' hu',
      covered_iff_active_of_restriction hL' (τ b) (σ v) hb' hv',
      VQ.surviving a ha b hb u hua v hvb,
      hactive a ha, hactive b hb]
  · intro a ha
    simp only [State.mass, hL.bag, hL'.bag]
    exact VQ.mass a ha

end ryo.Planar.TargetChoice
end Unit172
section Unit176
-- ryo.TargetLocalSixthMarkedView
open Finset SimpleGraph
open scoped Classical
namespace ryo.Planar.TargetChoice
open ryo.Planar.BagState
open ryo.Planar.ChoiceFamily

/-- The original-edge field of an output view follows when every vertex
in an inspected merged bag came from a source bag covered by the old view. -/
theorem sixthSurviving_local_of_bag_coverage
    {n : ℕ} {G G' : SimpleGraph (Fin n)}
    {S M : State G} {S' M' : State G'}
    {σ τ : Equiv.Perm (Fin n)} {W Wout : Finset (Fin n)}
    (V : PhysicalViewOn S S' σ τ W)
    (hH : M.H = S.H) (hH' : M'.H = S'.H)
    (hcoverage : ∀ a ∈ Wout, ∀ u ∈ M.bag a,
      ∃ p ∈ W, u ∈ S.bag p)
    (a : Fin n) (ha : a ∈ Wout)
    (b : Fin n) (hb : b ∈ Wout)
    (u : Fin n) (hu : u ∈ M.bag a)
    (v : Fin n) (hv : v ∈ M.bag b) :
    M'.H.Adj (σ u) (σ v) ↔ M.H.Adj u v := by
  obtain ⟨p, hp, hup⟩ := hcoverage a ha u hu
  obtain ⟨q, hq, hvq⟩ := hcoverage b hb v hv
  rw [hH, hH']
  exact V.surviving p hp q hq u hup v hvq

/-- The exact simultaneous-merge equations expressed with the entire
choice fiber instead of its arbitrary least-label representative. -/
theorem sixthPhysicalOutput_merged_fiber
    {n : ℕ} {G : SimpleGraph (Fin n)}
    (S M : State G) (R : Finset (Fin n))
    (choice : Fin n → Finset (Fin n))
    (corridor : Fin n → Finset (Fin n))
    (h : SixthPhysicalOutput S M R choice
      (fun x => (insert x (others R choice x)).biUnion corridor))
    (i : Fin n) (hi : i ∈ indices R choice) :
    M.bag i = (fiber R choice i).biUnion S.bag ∧
    M.support i = (fiber R choice i).biUnion corridor ∪
      (choice i).biUnion S.support := by
  obtain ⟨hs, hb⟩ := h.2.1 i hi
  constructor
  · rw [hb, ← carrier_eq_fiber R choice i hi]
    simp only [Finset.biUnion_insert]
  · rw [hs]
    simp only [ryo.TargetOverlapCount.groupSupport]
    rw [carrier_eq_fiber R choice i hi]

/-- One merged output bag/support/mass transports using only its complete
source fiber and selected target sets. The output representative j may differ
from τ i, since least labels are not invariant under τ. -/
theorem sixthMergedFiber_local_transport
    {n : ℕ} {G G' : SimpleGraph (Fin n)}
    {S M : State G} {S' M' : State G'}
    {σ τ : Equiv.Perm (Fin n)} {W : Finset (Fin n)}
    (V : PhysicalViewOn S S' σ τ W)
    (R R' : Finset (Fin n))
    (choice choice' : Fin n → Finset (Fin n))
    (corridor corridor' : Fin n → Finset (Fin n))
    (hphysical : SixthPhysicalOutput S M R choice
      (fun x => (insert x (others R choice x)).biUnion corridor))
    (hphysical' : SixthPhysicalOutput S' M' R' choice'
      (fun x => (insert x (others R' choice' x)).biUnion corridor'))
    (i j : Fin n) (hi : i ∈ indices R choice)
    (hj : j ∈ indices R' choice')
    (hfiber : fiber R' choice' j = (fiber R choice i).image τ)
    (hchoice : choice' j = (choice i).image τ)
    (hWfiber : ∀ p ∈ fiber R choice i, p ∈ W)
    (hWchoice : ∀ p ∈ choice i, p ∈ W)
    (hcorridor : ∀ p ∈ fiber R choice i,
      corridor' (τ p) = (corridor p).image σ)
    (hmass : M.mass i = ∑ p ∈ fiber R choice i, S.mass p)
    (hmass' : M'.mass j = ∑ p ∈ fiber R' choice' j, S'.mass p) :
    M'.bag j = (M.bag i).image σ ∧
    M'.support j = (M.support i).image σ ∧
    M'.mass j = M.mass i := by
  obtain ⟨hb, hs⟩ := sixthPhysicalOutput_merged_fiber S M R choice
    corridor hphysical i hi
  obtain ⟨hb', hs'⟩ := sixthPhysicalOutput_merged_fiber S' M' R' choice'
    corridor' hphysical' j hj
  constructor
  · rw [hb', hb, hfiber, Finset.image_biUnion, Finset.biUnion_image]
    apply Finset.biUnion_congr rfl
    intro p hp
    exact V.bag p (hWfiber p hp)
  constructor
  · rw [hs', hs, hfiber, hchoice, Finset.image_union,
      Finset.image_biUnion, Finset.biUnion_image,
      Finset.image_biUnion, Finset.biUnion_image]
    congr 1
    · apply Finset.biUnion_congr rfl
      intro p hp
      exact hcorridor p hp
    · apply Finset.biUnion_congr rfl
      intro p hp
      exact V.support p (hWchoice p hp)
  · rw [hmass', hmass, hfiber, Finset.sum_image]
    · exact Finset.sum_congr rfl (fun p hp => V.mass p (hWfiber p hp))
    · exact fun _ _ _ _ h => τ.injective h

/-- Two-sided coverage of a complete equality fiber and local choice
transport identify the fiber without global membership in R. -/
theorem choiceFiber_local_bipermutation
    {n : ℕ} (R R' : Finset (Fin n))
    (choice choice' : Fin n → Finset (Fin n))
    (τ : Equiv.Perm (Fin n)) (W : Finset (Fin n))
    (i : Fin n) (hi : i ∈ W)
    (hR : ∀ p ∈ W, τ p ∈ R' ↔ p ∈ R)
    (hchoice : ∀ p ∈ W,
      choice' (τ p) = (choice p).image τ)
    (hleft : ∀ p ∈ fiber R choice i, p ∈ W)
    (hright : ∀ p ∈ fiber R' choice' (τ i), τ.symm p ∈ W) :
    fiber R' choice' (τ i) = (fiber R choice i).image τ := by
  ext z
  let p := τ.symm z
  have hz : z = τ p := by simp [p]
  rw [hz]
  simp only [Finset.mem_image, fiber, Finset.mem_filter]
  constructor
  · intro h
    have hpW : p ∈ W := by
      simpa using hright (τ p) (Finset.mem_filter.mpr h)
    have hpR : p ∈ R := (hR p hpW).1 h.1
    have heq : choice p = choice i := by
      have he := h.2
      rw [hchoice p hpW, hchoice i hi] at he
      exact Finset.image_inj τ.injective |>.mp he
    exact ⟨p, ⟨hpR, heq⟩, rfl⟩
  · rintro ⟨q, hq, heq⟩
    have hqp : q = p := τ.injective heq
    subst q
    have hpW : p ∈ W := hleft p (Finset.mem_filter.mpr hq)
    refine ⟨(hR p hpW).2 hq.1, ?_⟩
    rw [hchoice p hpW, hchoice i hi, hq.2]

/-- The mass equation supplied by `preRound_sixth_merge_with_marks` is
exactly the sum over the entire representative-free source fiber. -/
theorem sixthMergedMass_fiber
    {n : ℕ} {G : SimpleGraph (Fin n)}
    (S M : State G) (R : Finset (Fin n))
    (choice : Fin n → Finset (Fin n))
    (hmass : ∀ i ∈ indices R choice,
      M.mass i = S.mass i + ∑ p ∈ others R choice i, S.mass p)
    (i : Fin n) (hi : i ∈ indices R choice) :
    M.mass i = ∑ p ∈ fiber R choice i, S.mass p := by
  rw [hmass i hi, ← carrier_eq_fiber R choice i hi,
    Finset.sum_insert ((indexed_fibers R choice).1 i hi).2.2]

/-- Canonical relabeled representatives of distinct inspected choice fibers
are distinct, even though they need not be images of the old representatives. -/
theorem sixthRepresentative_injective_on_view
    {n : ℕ} (R R' : Finset (Fin n))
    (choice choice' : Fin n → Finset (Fin n))
    (τ : Equiv.Perm (Fin n)) (W : Finset (Fin n))
    (hR : ∀ i ∈ W, τ i ∈ R' ↔ i ∈ R)
    (hc : ∀ i ∈ W, choice' (τ i) = (choice i).image τ)
    {i j : Fin n} (hi : i ∈ indices R choice) (hj : j ∈ indices R choice)
    (hiW : i ∈ W) (hjW : j ∈ W)
    (heq : rep R' choice' (τ i) = rep R' choice' (τ j)) : i = j := by
  have hiR : i ∈ R := ((indexed_fibers R choice).1 i hi).1
  have hjR : j ∈ R := ((indexed_fibers R choice).1 j hj).1
  have hiR' : τ i ∈ R' := (hR i hiW).2 hiR
  have hjR' : τ j ∈ R' := (hR j hjW).2 hjR
  have hchoice' : choice' (τ i) = choice' (τ j) := by
    rw [← rep_choice R' choice' hiR', ← rep_choice R' choice' hjR', heq]
  rw [hc i hiW, hc j hjW] at hchoice'
  have hchoice : choice i = choice j :=
    Finset.image_inj τ.injective |>.mp hchoice'
  have hrep : rep R choice i = rep R choice j :=
    rep_eq_of_choice_eq R choice hiR hjR hchoice
  rw [((indexed_fibers R choice).1 i hi).2.1,
    ((indexed_fibers R choice).1 j hj).2.1] at hrep
  exact hrep

/-- A relabeled merged representative lies in the selected source set,
while a relabeled unmerged label lies outside it. -/
theorem sixthRepresentative_ne_unmerged
    {n : ℕ} (R R' : Finset (Fin n))
    (choice choice' : Fin n → Finset (Fin n))
    (τ : Equiv.Perm (Fin n)) (W : Finset (Fin n))
    (hR : ∀ p ∈ W, τ p ∈ R' ↔ p ∈ R)
    (i b : Fin n) (hi : i ∈ indices R choice)
    (hiW : i ∈ W) (hbW : b ∈ W) (hb : b ∉ R) :
    rep R' choice' (τ i) ≠ τ b := by
  have hiR : i ∈ R := ((indexed_fibers R choice).1 i hi).1
  have hiR' : τ i ∈ R' := (hR i hiW).2 hiR
  have hjR' := rep_mem R' choice' hiR'
  exact fun heq => (fun h => hb ((hR b hbW).1 h)) (heq ▸ hjR')

/-- Any injective assignment on finitely many bag labels extends to a
permutation of all labels. This only sets inactive labels arbitrarily. -/
theorem finite_output_label_map_extends
    {n : ℕ} (A : Finset (Fin n)) (φ : Fin n → Fin n)
    (hinj : Set.InjOn φ A) :
    ∃ υ : Equiv.Perm (Fin n), ∀ a ∈ A, υ a = φ a := by
  classical
  have hcard : Fintype.card (Fin n) =
      (Finset.univ : Finset (Fin n)).card := by simp
  have hmap : A.image φ ⊆ (Finset.univ : Finset (Fin n)) := by simp
  obtain ⟨e, he⟩ := Finset.exists_equiv_extend_of_card_eq hcard hmap hinj
  let υ : Equiv.Perm (Fin n) :=
    e.trans (Equiv.subtypeUnivEquiv (fun x : Fin n => Finset.mem_univ x))
  exact ⟨υ, fun a ha => he a ha⟩

/-- On any inspected subset of the actual output labels, transport merged
representatives by re-choosing the least label and keep unmerged labels at τ.
The two classes are disjoint and the resulting partial map extends to one υ. -/
theorem sixthLocalOutputPermutation_exists
    {n : ℕ} (R R' : Finset (Fin n))
    (choice choice' : Fin n → Finset (Fin n))
    (τ : Equiv.Perm (Fin n)) (W A : Finset (Fin n))
    (hA : A ⊆ indices R choice ∪ (Finset.univ \ R))
    (hAW : A ⊆ W)
    (hR : ∀ p ∈ W, τ p ∈ R' ↔ p ∈ R)
    (hc : ∀ p ∈ W, choice' (τ p) = (choice p).image τ) :
    ∃ υ : Equiv.Perm (Fin n),
      (∀ i ∈ A, i ∈ indices R choice →
        υ i = rep R' choice' (τ i)) ∧
      (∀ b ∈ A, b ∉ R → υ b = τ b) := by
  let φ : Fin n → Fin n := fun a =>
    if a ∈ indices R choice then rep R' choice' (τ a) else τ a
  have hinj : Set.InjOn φ A := by
    intro a ha b hb hab
    have haW : a ∈ W := hAW ha
    have hbW : b ∈ W := hAW hb
    by_cases haI : a ∈ indices R choice
    · by_cases hbI : b ∈ indices R choice
      · exact sixthRepresentative_injective_on_view R R' choice choice'
          τ W hR hc haI hbI haW hbW (by simpa [φ, haI, hbI] using hab)
      · have hbNotR : b ∉ R := by
          rcases Finset.mem_union.mp (hA hb) with h | h
          · exact False.elim (hbI h)
          · exact (Finset.mem_sdiff.mp h).2
        exact False.elim ((sixthRepresentative_ne_unmerged R R'
          choice choice' τ W hR a b haI haW hbW hbNotR)
          (by simpa [φ, haI, hbI] using hab))
    · by_cases hbI : b ∈ indices R choice
      · have haNotR : a ∉ R := by
          rcases Finset.mem_union.mp (hA ha) with h | h
          · exact False.elim (haI h)
          · exact (Finset.mem_sdiff.mp h).2
        exact False.elim ((sixthRepresentative_ne_unmerged R R'
          choice choice' τ W hR b a hbI hbW haW haNotR)
          (by simpa [φ, haI, hbI] using hab.symm))
      · exact τ.injective (by simpa [φ, haI, hbI] using hab)
  obtain ⟨υ, hυ⟩ := finite_output_label_map_extends A φ hinj
  refine ⟨υ, ?_, ?_⟩
  · intro i hi hiI
    rw [hυ i hi]
    simp [φ, hiI]
  · intro b hb hbR
    have hbI : b ∉ indices R choice := by
      intro h
      exact hbR ((indexed_fibers R choice).1 b h).1
    rw [hυ b hb]
    simp [φ, hbI]

/-- A canonical version of the one-fiber result, naming the output label
selected by the relabeled equality fiber. -/
theorem sixthMergedRepresentative_local_exact
    {n : ℕ} {G G' : SimpleGraph (Fin n)}
    {S M : State G} {S' M' : State G'}
    {σ τ : Equiv.Perm (Fin n)} {W : Finset (Fin n)}
    (V : PhysicalViewOn S S' σ τ W)
    (R R' : Finset (Fin n))
    (choice choice' : Fin n → Finset (Fin n))
    (corridor corridor' : Fin n → Finset (Fin n))
    (hphysical : SixthPhysicalOutput S M R choice
      (fun x => (insert x (others R choice x)).biUnion corridor))
    (hphysical' : SixthPhysicalOutput S' M' R' choice'
      (fun x => (insert x (others R' choice' x)).biUnion corridor'))
    (hmass : ∀ i ∈ indices R choice,
      M.mass i = S.mass i + ∑ p ∈ others R choice i, S.mass p)
    (hmass' : ∀ j ∈ indices R' choice',
      M'.mass j = S'.mass j + ∑ p ∈ others R' choice' j, S'.mass p)
    (i : Fin n) (hi : i ∈ indices R choice) (hiW : i ∈ W)
    (hR : ∀ p ∈ W, τ p ∈ R' ↔ p ∈ R)
    (hchoice : ∀ p ∈ W, choice' (τ p) = (choice p).image τ)
    (hleft : ∀ p ∈ fiber R choice i, p ∈ W)
    (hright : ∀ p ∈ fiber R' choice' (τ i), τ.symm p ∈ W)
    (hWchoice : ∀ p ∈ choice i, p ∈ W)
    (hcorridor : ∀ p ∈ fiber R choice i,
      corridor' (τ p) = (corridor p).image σ) :
    let j := rep R' choice' (τ i)
    j ∈ indices R' choice' ∧
    M'.bag j = (M.bag i).image σ ∧
    M'.support j = (M.support i).image σ ∧
    M'.mass j = M.mass i := by
  have hiR : i ∈ R := ((indexed_fibers R choice).1 i hi).1
  have hτiR : τ i ∈ R' := (hR i hiW).2 hiR
  let j := rep R' choice' (τ i)
  have hj : j ∈ indices R' choice' :=
    Finset.mem_image.mpr ⟨τ i, hτiR, rfl⟩
  have hcj : choice' j = (choice i).image τ := by
    change choice' (rep R' choice' (τ i)) = _
    rw [rep_choice R' choice' hτiR]
    exact hchoice i hiW
  have hfj : fiber R' choice' j = (fiber R choice i).image τ := by
    have hc : choice' j = choice' (τ i) := by
      change choice' (rep R' choice' (τ i)) = _
      exact rep_choice R' choice' hτiR
    have hf : fiber R' choice' j = fiber R' choice' (τ i) := by
      ext p
      simp [fiber, hc]
    rw [hf]
    exact choiceFiber_local_bipermutation R R' choice choice'
      τ W i hiW hR hchoice hleft hright
  refine ⟨hj, ?_⟩
  exact sixthMergedFiber_local_transport V R R' choice choice'
    corridor corridor' hphysical hphysical' i j hi hj hfj hcj
    hleft hWchoice hcorridor
    (sixthMergedMass_fiber S M R choice hmass i hi)
    (sixthMergedMass_fiber S' M' R' choice' hmass' j hj)

/-- Quotient adjacency depends on output active labels, bags and surviving
original edges; marked adjacency is irrelevant. -/
theorem local_quotient_adj_of_physical_fields
    {n : ℕ} {G G' : SimpleGraph (Fin n)}
    {M : State G} {M' : State G'}
    (σ υ : Equiv.Perm (Fin n)) (A : Finset (Fin n))
    (ha : ∀ x ∈ A, υ x ∈ M'.active ↔ x ∈ M.active)
    (hb : ∀ x ∈ A, M'.bag (υ x) = (M.bag x).image σ)
    (hH : ∀ x ∈ A, ∀ y ∈ A,
      ∀ u ∈ M.bag x, ∀ v ∈ M.bag y,
        M'.H.Adj (σ u) (σ v) ↔ M.H.Adj u v)
    (x : Fin n) (hx : x ∈ A) (y : Fin n) (hy : y ∈ A) :
    (quotient M'.H M'.active M'.bag).Adj (υ x) (υ y) ↔
      (quotient M.H M.active M.bag).Adj x y := by
  change (υ x ≠ υ y ∧ υ x ∈ M'.active ∧ υ y ∈ M'.active ∧
    ∃ u ∈ M'.bag (υ x), ∃ v ∈ M'.bag (υ y), M'.H.Adj u v) ↔
    (x ≠ y ∧ x ∈ M.active ∧ y ∈ M.active ∧
    ∃ u ∈ M.bag x, ∃ v ∈ M.bag y, M.H.Adj u v)
  rw [hb x hx, hb y hy]
  simp only [υ.injective.ne_iff, ha x hx, ha y hy]
  constructor
  · rintro ⟨hne, hxa, hya, u, hu, v, hv, huv⟩
    obtain ⟨u₀, hu₀, rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨v₀, hv₀, rfl⟩ := Finset.mem_image.mp hv
    exact ⟨hne, hxa, hya, u₀, hu₀, v₀, hv₀,
      (hH x hx y hy u₀ hu₀ v₀ hv₀).1 huv⟩
  · rintro ⟨hne, hxa, hya, u, hu, v, hv, huv⟩
    exact ⟨hne, hxa, hya, σ u,
      Finset.mem_image.mpr ⟨u, hu, rfl⟩, σ v,
      Finset.mem_image.mpr ⟨v, hv, rfl⟩,
      (hH x hx y hy u hu v hv).2 huv⟩

/-- Local physical transport for the *normalized* common-seed output.
Marks are read from quotient adjacency and endpoint masses, so the theorem
does not assume a pre-normalization pushforward map or marked graph. -/
theorem sixthPhysicalView_mixed_normalized
    {n : ℕ} {G G' : SimpleGraph (Fin n)}
    {S M : State G} {S' M' : State G'}
    {σ τ : Equiv.Perm (Fin n)} {W A : Finset (Fin n)}
    (V : PhysicalViewOn S S' σ τ W)
    (R R' : Finset (Fin n))
    (choice choice' : Fin n → Finset (Fin n))
    (corridor corridor' : Fin n → Finset (Fin n))
    (hphysical : SixthPhysicalOutput S M R choice
      (fun x => (insert x (others R choice x)).biUnion corridor))
    (hphysical' : SixthPhysicalOutput S' M' R' choice'
      (fun x => (insert x (others R' choice' x)).biUnion corridor'))
    (hmass : ∀ i ∈ indices R choice,
      M.mass i = S.mass i + ∑ p ∈ others R choice i, S.mass p)
    (hmass' : ∀ j ∈ indices R' choice',
      M'.mass j = S'.mass j + ∑ p ∈ others R' choice' j, S'.mass p)
    (hmassStable : ∀ b ∈ S.active \ R, M.mass b = S.mass b)
    (hmassStable' : ∀ b ∈ S'.active \ R', M'.mass b = S'.mass b)
    (hH : M.H = S.H) (hH' : M'.H = S'.H)
    (k : ℕ)
    (hmark : ∀ x y, M.marked.Adj x y ↔
      (quotient M.H M.active M.bag).Adj x y ∧
        M.mass x ≤ M.mass y * 2 ^ k ∧
        M.mass y ≤ M.mass x * 2 ^ k)
    (hmark' : ∀ x y, M'.marked.Adj x y ↔
      (quotient M'.H M'.active M'.bag).Adj x y ∧
        M'.mass x ≤ M'.mass y * 2 ^ k ∧
        M'.mass y ≤ M'.mass x * 2 ^ k)
    (hA : A ⊆ indices R choice ∪ (S.active \ R))
    (hAW : A ⊆ W)
    (hR : ∀ p ∈ W, τ p ∈ R' ↔ p ∈ R)
    (hchoice : ∀ p ∈ W, choice' (τ p) = (choice p).image τ)
    (hleftFiber : ∀ i ∈ A, i ∈ indices R choice →
      ∀ p ∈ fiber R choice i, p ∈ W)
    (hrightFiber : ∀ i ∈ A, i ∈ indices R choice →
      ∀ p ∈ fiber R' choice' (τ i), τ.symm p ∈ W)
    (htargets : ∀ i ∈ A, i ∈ indices R choice →
      ∀ p ∈ choice i, p ∈ W)
    (hcorridor : ∀ i ∈ A, i ∈ indices R choice →
      ∀ p ∈ fiber R choice i,
      corridor' (τ p) = (corridor p).image σ) :
    ∃ υ : Equiv.Perm (Fin n), PhysicalViewOn M M' σ υ A := by
  have hA' : A ⊆ indices R choice ∪ (Finset.univ \ R) := by
    intro a ha
    rcases Finset.mem_union.mp (hA ha) with hi | hs
    · exact Finset.mem_union_left _ hi
    · exact Finset.mem_union_right _
        (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,
          (Finset.mem_sdiff.mp hs).2⟩)
  obtain ⟨υ, hυI, hυstable⟩ :=
    sixthLocalOutputPermutation_exists R R' choice choice' τ W A
      hA' hAW hR hchoice
  have hdata : ∀ a ∈ A,
      υ a ∈ M'.active ∧ a ∈ M.active ∧
      M'.bag (υ a) = (M.bag a).image σ ∧
      M'.support (υ a) = (M.support a).image σ ∧
      M'.mass (υ a) = M.mass a := by
    intro a ha
    have haW : a ∈ W := hAW ha
    rcases Finset.mem_union.mp (hA ha) with hi | hs
    · have hd := sixthMergedRepresentative_local_exact V R R'
        choice choice' corridor corridor' hphysical hphysical'
        hmass hmass' a hi haW hR hchoice
        (hleftFiber a ha hi) (hrightFiber a ha hi)
        (htargets a ha hi) (hcorridor a ha hi)
      have hυa : υ a = rep R' choice' (τ a) := hυI a ha hi
      rw [hυa]
      refine ⟨?_, ?_, hd.2.1, hd.2.2.1, hd.2.2.2⟩
      · rw [hphysical'.1]
        exact Finset.mem_union_left _ hd.1
      · rw [hphysical.1]
        exact Finset.mem_union_left _ hi
    · have hnotR : a ∉ R := (Finset.mem_sdiff.mp hs).2
      have hs' : τ a ∈ S'.active \ R' := by
        apply Finset.mem_sdiff.mpr
        constructor
        · exact (V.active a haW).2 (Finset.mem_sdiff.mp hs).1
        · exact fun h => hnotR ((hR a haW).1 h)
      have hυa : υ a = τ a := hυstable a ha hnotR
      rw [hυa]
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · rw [hphysical'.1]
        exact Finset.mem_union_right _ hs'
      · rw [hphysical.1]
        exact Finset.mem_union_right _ hs
      · rw [(hphysical'.2.2.1 (τ a) hs').2,
          (hphysical.2.2.1 a hs).2]
        exact V.bag a haW
      · rw [(hphysical'.2.2.1 (τ a) hs').1,
          (hphysical.2.2.1 a hs).1]
        exact V.support a haW
      · rw [hmassStable' (τ a) hs', hmassStable a hs]
        exact V.mass a haW
  have hcoverage : ∀ a ∈ A, ∀ u ∈ M.bag a,
      ∃ p ∈ W, u ∈ S.bag p := by
    intro a ha u hu
    rcases Finset.mem_union.mp (hA ha) with hi | hs
    · have hb := (sixthPhysicalOutput_merged_fiber S M R choice
        corridor hphysical a hi).1
      rw [hb] at hu
      obtain ⟨p, hp, hup⟩ := Finset.mem_biUnion.mp hu
      exact ⟨p, hleftFiber a ha hi p hp, hup⟩
    · have hb := (hphysical.2.2.1 a hs).2
      rw [hb] at hu
      exact ⟨a, hAW ha, hu⟩
  have haField : ∀ a ∈ A, υ a ∈ M'.active ↔ a ∈ M.active := by
    intro a ha
    exact ⟨fun _ => (hdata a ha).2.1,
      fun _ => (hdata a ha).1⟩
  have hbField : ∀ a ∈ A, M'.bag (υ a) = (M.bag a).image σ :=
    fun a ha => (hdata a ha).2.2.1
  have hsurv : ∀ a ∈ A, ∀ b ∈ A,
      ∀ u ∈ M.bag a, ∀ v ∈ M.bag b,
        M'.H.Adj (σ u) (σ v) ↔ M.H.Adj u v := by
    intro a ha b hb u hu v hv
    exact sixthSurviving_local_of_bag_coverage V hH hH'
      hcoverage a ha b hb u hu v hv
  refine ⟨υ, ⟨haField, hbField,
    (fun a ha => (hdata a ha).2.2.2.1), ?_, hsurv,
    (fun a ha => (hdata a ha).2.2.2.2)⟩⟩
  intro a ha b hb
  rw [hmark' (υ a) (υ b), hmark a b,
    local_quotient_adj_of_physical_fields σ υ A haField hbField hsurv a ha b hb,
    (hdata a ha).2.2.2.2, (hdata b hb).2.2.2.2]

end ryo.Planar.TargetChoice
end Unit176
section Unit177
-- ryo.TargetCombinedQDomain
open Finset SimpleGraph
open scoped Classical
namespace ryo.Planar.TargetChoice
open ryo.Planar.ChoiceFamily

/-- Identify the right canonical representative supplied by the reverse
    bridge once its right index has been pulled back into the old view. -/
theorem reverse_matched_index_eq_canonical
    {n : ℕ} (R R' : Finset (Fin n))
    (choice choice' : Fin n → Finset (Fin n))
    (τ : Equiv.Perm (Fin n)) (W : Finset (Fin n))
    (hR : ∀ p ∈ W, τ p ∈ R' ↔ p ∈ R)
    (hc : ∀ p ∈ W, choice' (τ p) = (choice p).image τ)
    (i j : Fin n) (hi : i ∈ indices R choice)
    (hiW : i ∈ W) (hj : j ∈ indices R' choice')
    (hpW : τ.symm j ∈ W)
    (hmatch : rep R choice (τ.symm j) = i) :
    rep R' choice' (τ i) = j := by
  have hiR : i ∈ R := ((indexed_fibers R choice).1 i hi).1
  have hjR : j ∈ R' := ((indexed_fibers R' choice').1 j hj).1
  have hpR : τ.symm j ∈ R := (hR (τ.symm j) hpW).1 (by simpa using hjR)
  have hτiR : τ i ∈ R' := (hR i hiW).2 hiR
  have hchoice : choice i = choice (τ.symm j) := by
    rw [← hmatch]
    exact rep_choice R choice hpR
  have hchoice' : choice' (τ i) = choice' j := by
    calc
      choice' (τ i) = (choice i).image τ := hc i hiW
      _ = (choice (τ.symm j)).image τ := by rw [hchoice]
      _ = choice' (τ (τ.symm j)) := (hc (τ.symm j) hpW).symm
      _ = choice' j := by simp
  have heq := rep_eq_of_choice_eq R' choice' hτiR hjR hchoice'
  rw [((indexed_fibers R' choice').1 j hj).2.1] at heq
  exact heq

/-- Assemble a full output-domain bijection from the two merged and two
    stable cases, using the canonical partial output-label map. -/
theorem sixthOutputDomain_eq_of_merged_stable_cases
    {n : ℕ} (R R' : Finset (Fin n))
    (choice choice' : Fin n → Finset (Fin n))
    (τ : Equiv.Perm (Fin n)) (W A B : Finset (Fin n))
    (hA : A ⊆ indices R choice ∪ (Finset.univ \ R))
    (hAW : A ⊆ W)
    (hR : ∀ p ∈ W, τ p ∈ R' ↔ p ∈ R)
    (hc : ∀ p ∈ W, choice' (τ p) = (choice p).image τ)
    (hBSplit : B ⊆ indices R' choice' ∪ (Finset.univ \ R'))
    (hMergedF : ∀ i ∈ A, i ∈ indices R choice →
      rep R' choice' (τ i) ∈ B)
    (hStableF : ∀ x ∈ A, x ∉ R → τ x ∈ B)
    (hMergedB : ∀ j ∈ B, j ∈ indices R' choice' →
      ∃ i ∈ A, i ∈ indices R choice ∧ rep R' choice' (τ i) = j)
    (hStableB : ∀ y ∈ B, y ∉ R' →
      τ.symm y ∈ A ∧ τ.symm y ∉ R) :
    ∃ υ : Equiv.Perm (Fin n),
      (∀ i ∈ A, i ∈ indices R choice →
        υ i = rep R' choice' (τ i)) ∧
      (∀ x ∈ A, x ∉ R → υ x = τ x) ∧
      (∀ x, υ x ∈ B ↔ x ∈ A) := by
  obtain ⟨υ, hυMerged, hυStable⟩ :=
    sixthLocalOutputPermutation_exists R R' choice choice' τ W A
      hA hAW hR hc
  refine ⟨υ, hυMerged, hυStable, ?_⟩
  have hforward : ∀ x ∈ A, υ x ∈ B := by
    intro x hx
    rcases Finset.mem_union.mp (hA hx) with hi | hstable
    · rw [hυMerged x hx hi]
      exact hMergedF x hx hi
    · have hnotR := (Finset.mem_sdiff.mp hstable).2
      rw [hυStable x hx hnotR]
      exact hStableF x hx hnotR
  have hback : ∀ y ∈ B, ∃ x ∈ A, υ x = y := by
    intro y hy
    rcases Finset.mem_union.mp (hBSplit hy) with hi | hstable
    · obtain ⟨i, hiA, hiI, hrep⟩ := hMergedB y hy hi
      exact ⟨i, hiA, (hυMerged i hiA hiI).trans hrep⟩
    · obtain ⟨hxA, hxNotR⟩ := hStableB y hy
        (Finset.mem_sdiff.mp hstable).2
      exact ⟨τ.symm y, hxA, by simpa using hυStable (τ.symm y) hxA hxNotR⟩
  intro x
  constructor
  · intro hx
    obtain ⟨a, ha, hea⟩ := hback (υ x) hx
    have : a = x := υ.injective (by rw [hea])
    simpa [this] using ha
  · exact hforward x

end ryo.Planar.TargetChoice
end Unit177
section Unit178
-- ryo.TargetReversePhysicalView
open Finset SimpleGraph
open scoped Classical
namespace ryo.Planar.TargetChoice
open ryo.Planar.BagState

/-- Restrict a physical view to the corresponding right rooted domain and
    reverse the two independent permutations. -/
theorem PhysicalViewOn.symm_supportRootDomain
    {n q : ℕ} {G G' : SimpleGraph (Fin n)}
    {S : State G} {S' : State G'}
    {σ τ : Equiv.Perm (Fin n)} {u : Fin n}
    (V : PhysicalViewOn S S' σ τ (supportRootDomain S q u))
    (hdom : ∀ x, τ x ∈ supportRootDomain S' q (σ u) ↔
      x ∈ supportRootDomain S q u) :
    PhysicalViewOn S' S σ.symm τ.symm
      (supportRootDomain S' q (σ u)) := by
  have hmem (y : Fin n)
      (hy : y ∈ supportRootDomain S' q (σ u)) :
      τ.symm y ∈ supportRootDomain S q u := by
    exact (hdom (τ.symm y)).1 (by simpa using hy)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a ha
    simpa using (V.active (τ.symm a) (hmem a ha)).symm
  · intro a ha
    have h := V.bag (τ.symm a) (hmem a ha)
    have h' : S'.bag a = (S.bag (τ.symm a)).image σ := by simpa using h
    rw [h']
    ext z
    simp
  · intro a ha
    have h := V.support (τ.symm a) (hmem a ha)
    have h' : S'.support a = (S.support (τ.symm a)).image σ := by simpa using h
    rw [h']
    ext z
    simp
  · intro a ha b hb
    simpa using (V.marked (τ.symm a) (hmem a ha)
      (τ.symm b) (hmem b hb)).symm
  · intro a ha b hb v hv w hw
    have hbagA := V.bag (τ.symm a) (hmem a ha)
    have hbagB := V.bag (τ.symm b) (hmem b hb)
    have hv' : σ.symm v ∈ S.bag (τ.symm a) := by
      rw [show a = τ (τ.symm a) by simp, hbagA] at hv
      obtain ⟨v₀, hv₀, rfl⟩ := Finset.mem_image.mp hv
      simpa using hv₀
    have hw' : σ.symm w ∈ S.bag (τ.symm b) := by
      rw [show b = τ (τ.symm b) by simp, hbagB] at hw
      obtain ⟨w₀, hw₀, rfl⟩ := Finset.mem_image.mp hw
      simpa using hw₀
    simpa using (V.surviving (τ.symm a) (hmem a ha)
      (τ.symm b) (hmem b hb) (σ.symm v) hv' (σ.symm w) hw').symm
  · intro a ha
    simpa using (V.mass (τ.symm a) (hmem a ha)).symm

end ryo.Planar.TargetChoice
end Unit178
section Unit179
-- ryo.TargetStableOutputDomainTransport
open Finset SimpleGraph
open scoped Classical
namespace ryo.Planar.TargetChoice
open ryo.Planar.BagState
open ryo.Planar.ChoiceFamily

/-- A q-near unchanged sixth-output label already lies in the old q-domain. -/
theorem sixthStable_output_domain_in_old_domain
    {n q : ℕ} {G : SimpleGraph (Fin n)}
    (old live M : State G) (R : Finset (Fin n))
    (choice : Fin n → Finset (Fin n)) (src : Fin n → Finset (Fin n))
    (hphysical : SixthPhysicalOutput live M R choice src)
    (hLive : live.active ⊆ old.active)
    (hsupport : live.support = old.support)
    (u x : Fin n) (hxStable : x ∈ live.active \ R)
    (hx : x ∈ supportRootDomain M q u) :
    x ∈ supportRootDomain old q u := by
  obtain ⟨_, w, hw, hnear⟩ := (mem_supportRootDomain_iff M q u x).1 hx
  have hxOld : x ∈ old.active := hLive (Finset.mem_sdiff.mp hxStable).1
  have hwOld : w ∈ old.support x := by
    rw [(hphysical.2.2.1 x hxStable).1, hsupport] at hw
    exact hw
  exact (mem_supportRootDomain_iff old q u x).2 ⟨hxOld, w, hwOld, hnear⟩

/-- Exact q-domain transport for a label unchanged by both sixth merges.
    Stable membership on both sides is an explicit local decision. -/
theorem sixthStable_output_domain_transport
    {n q : ℕ} {G G' : SimpleGraph (Fin n)}
    (old live M : State G) (old' live' M' : State G')
    (σ τ : Equiv.Perm (Fin n)) (u : Fin n)
    (R R' : Finset (Fin n))
    (choice choice' : Fin n → Finset (Fin n))
    (src src' : Fin n → Finset (Fin n))
    (hphysical : SixthPhysicalOutput live M R choice src)
    (hphysical' : SixthPhysicalOutput live' M' R' choice' src')
    (hLive : live.active ⊆ old.active)
    (hLive' : live'.active ⊆ old'.active)
    (hsupport : live.support = old.support)
    (hsupport' : live'.support = old'.support)
    (V : PhysicalViewOn old old' σ τ (supportRootDomain old q u))
    (hdom : ∀ x, τ x ∈ supportRootDomain old' q (σ u) ↔
      x ∈ supportRootDomain old q u)
    (hwalk : ∀ w, ryo.StableTargets.within G q u w ↔
      ryo.StableTargets.within G' q (σ u) (σ w))
    (x : Fin n) (hxStable : x ∈ live.active \ R)
    (hxStable' : τ x ∈ live'.active \ R') :
    τ x ∈ supportRootDomain M' q (σ u) ↔
      x ∈ supportRootDomain M q u := by
  constructor
  · intro hx'
    have hxOld' := sixthStable_output_domain_in_old_domain old' live' M'
      R' choice' src' hphysical' hLive' hsupport' (σ u) (τ x) hxStable' hx'
    have hxOld : x ∈ supportRootDomain old q u := (hdom x).1 hxOld'
    have hV : old'.support (τ x) = (old.support x).image σ :=
      V.support x hxOld
    obtain ⟨_, w', hw', hnear'⟩ :=
      (mem_supportRootDomain_iff M' q (σ u) (τ x)).1 hx'
    rw [(hphysical'.2.2.1 (τ x) hxStable').1, hsupport', hV] at hw'
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hw'
    have hnear : ryo.StableTargets.within G q u w := (hwalk w).2 hnear'
    exact (mem_supportRootDomain_iff M q u x).2
      ⟨by rw [hphysical.1]; exact Finset.mem_union_right _ hxStable,
       w, by simpa only [(hphysical.2.2.1 x hxStable).1, hsupport] using hw,
       hnear⟩
  · intro hx
    have hxOld := sixthStable_output_domain_in_old_domain old live M
      R choice src hphysical hLive hsupport u x hxStable hx
    have hV : old'.support (τ x) = (old.support x).image σ :=
      V.support x hxOld
    obtain ⟨_, w, hw, hnear⟩ :=
      (mem_supportRootDomain_iff M q u x).1 hx
    have hwOld : w ∈ old.support x := by
      rw [(hphysical.2.2.1 x hxStable).1, hsupport] at hw
      exact hw
    have hwNew : σ w ∈ M'.support (τ x) := by
      rw [(hphysical'.2.2.1 (τ x) hxStable').1, hsupport', hV]
      exact Finset.mem_image.mpr ⟨w, hwOld, rfl⟩
    exact (mem_supportRootDomain_iff M' q (σ u) (τ x)).2
      ⟨by rw [hphysical'.1]; exact Finset.mem_union_right _ hxStable',
       σ w, hwNew, (hwalk w).1 hnear⟩

/-- A one-sided q-near stable label gets its opposite stable status from
    local live/discard decisions on the old q-domain. -/
theorem sixthStable_output_domain_transport_of_local_decisions
    {n q : ℕ} {G G' : SimpleGraph (Fin n)}
    (old live M : State G) (old' live' M' : State G')
    (σ τ : Equiv.Perm (Fin n)) (u : Fin n)
    (R R' : Finset (Fin n))
    (choice choice' : Fin n → Finset (Fin n))
    (src src' : Fin n → Finset (Fin n))
    (hphysical : SixthPhysicalOutput live M R choice src)
    (hphysical' : SixthPhysicalOutput live' M' R' choice' src')
    (hLive : live.active ⊆ old.active)
    (hLive' : live'.active ⊆ old'.active)
    (hsupport : live.support = old.support)
    (hsupport' : live'.support = old'.support)
    (V : PhysicalViewOn old old' σ τ (supportRootDomain old q u))
    (hdom : ∀ x, τ x ∈ supportRootDomain old' q (σ u) ↔
      x ∈ supportRootDomain old q u)
    (hwalk : ∀ w, ryo.StableTargets.within G q u w ↔
      ryo.StableTargets.within G' q (σ u) (σ w))
    (hstable : ∀ x ∈ supportRootDomain old q u,
      τ x ∈ live'.active \ R' ↔ x ∈ live.active \ R) :
    (∀ x, τ x ∈ live'.active \ R' →
      τ x ∈ supportRootDomain M' q (σ u) →
      x ∈ live.active \ R ∧ x ∈ supportRootDomain M q u ∧
        M'.support (τ x) = (M.support x).image σ) ∧
    (∀ x, x ∈ live.active \ R →
      x ∈ supportRootDomain M q u →
      τ x ∈ live'.active \ R' ∧
        τ x ∈ supportRootDomain M' q (σ u) ∧
        M'.support (τ x) = (M.support x).image σ) := by
  have hsupportStable (x : Fin n)
      (hxOld : x ∈ supportRootDomain old q u)
      (hxStable : x ∈ live.active \ R)
      (hxStable' : τ x ∈ live'.active \ R') :
      M'.support (τ x) = (M.support x).image σ := by
    rw [(hphysical'.2.2.1 (τ x) hxStable').1, hsupport',
      V.support x hxOld, (hphysical.2.2.1 x hxStable).1, hsupport]
  constructor
  · intro x hxStable' hx'
    have hxOld' := sixthStable_output_domain_in_old_domain old' live' M'
      R' choice' src' hphysical' hLive' hsupport' (σ u) (τ x) hxStable' hx'
    have hxOld : x ∈ supportRootDomain old q u := (hdom x).1 hxOld'
    have hxStable : x ∈ live.active \ R := (hstable x hxOld).1 hxStable'
    exact ⟨hxStable, (sixthStable_output_domain_transport
      old live M old' live' M' σ τ u R R' choice choice' src src'
      hphysical hphysical' hLive hLive' hsupport hsupport' V hdom hwalk
      x hxStable hxStable').1 hx', hsupportStable x hxOld hxStable hxStable'⟩
  · intro x hxStable hx
    have hxOld := sixthStable_output_domain_in_old_domain old live M
      R choice src hphysical hLive hsupport u x hxStable hx
    have hxStable' : τ x ∈ live'.active \ R' := (hstable x hxOld).2 hxStable
    exact ⟨hxStable', (sixthStable_output_domain_transport
      old live M old' live' M' σ τ u R R' choice choice' src src'
      hphysical hphysical' hLive hLive' hsupport hsupport' V hdom hwalk
      x hxStable hxStable').2 hx, hsupportStable x hxOld hxStable hxStable'⟩

end ryo.Planar.TargetChoice
end Unit179
section Unit180
-- ryo.TargetSixthMatchedIndex
open Finset SimpleGraph
open scoped Classical
namespace ryo.Planar.TargetChoice
open ryo.Planar.ChoiceFamily

/-- Right inverse-fiber coverage and local R/choice agreement identify a
    left source, but left-fiber coverage is also needed to keep the canonical
    left representative inside W. The latter is an explicit hypothesis. -/
theorem right_index_has_local_left_matched_index
    {n : ℕ} (R R' : Finset (Fin n))
    (choice choice' : Fin n → Finset (Fin n))
    (τ : Equiv.Perm (Fin n)) (W : Finset (Fin n))
    (hR : ∀ p ∈ W, τ p ∈ R' ↔ p ∈ R)
    (hchoice : ∀ p ∈ W,
      choice' (τ p) = (choice p).image τ)
    (j' : Fin n) (hj' : j' ∈ indices R' choice')
    (hright : ∀ p' ∈ fiber R' choice' j', τ.symm p' ∈ W)
    (hleft : ∀ p ∈ fiber R choice (τ.symm j'), p ∈ W) :
    ∃ i ∈ indices R choice, i ∈ W ∧
      rep R' choice' (τ i) = j' := by
  have hj'R : j' ∈ R' := ((indexed_fibers R' choice').1 j' hj').1
  have hj'Fiber : j' ∈ fiber R' choice' j' :=
    Finset.mem_filter.mpr ⟨hj'R, rfl⟩
  let p := τ.symm j'
  have hpW : p ∈ W := hright j' hj'Fiber
  have hpR : p ∈ R := (hR p hpW).1 (by simpa [p] using hj'R)
  let i := rep R choice p
  have hiR : i ∈ R := rep_mem R choice hpR
  have hiIndex : i ∈ indices R choice := by
    change i ∈ R.image (rep R choice)
    exact Finset.mem_image.mpr ⟨p, hpR, rfl⟩
  have hiFiber : i ∈ fiber R choice p :=
    Finset.mem_filter.mpr ⟨hiR, rep_choice R choice hpR⟩
  have hiW : i ∈ W := hleft i (by simpa [p] using hiFiber)
  refine ⟨i, hiIndex, hiW, ?_⟩
  have hτiR : τ i ∈ R' := (hR i hiW).2 hiR
  have hchoiceEq : choice' (τ i) = choice' j' := by
    calc
      choice' (τ i) = (choice i).image τ := hchoice i hiW
      _ = (choice p).image τ := by rw [show choice i = choice p from rep_choice R choice hpR]
      _ = choice' (τ p) := (hchoice p hpW).symm
      _ = choice' j' := by simp [p]
  have hrepEq := rep_eq_of_choice_eq R' choice' hτiR hj'R hchoiceEq
  rw [((indexed_fibers R' choice').1 j' hj').2.1] at hrepEq
  exact hrepEq

end ryo.Planar.TargetChoice
end Unit180
section Unit182
-- ryo.TargetNormalizedFiberClosure
open Finset SimpleGraph
open scoped Classical
namespace ryo.Planar.TargetChoice
open ryo.Planar.BagState
open ryo.Planar.ChoiceFamily

/-- Frozen corridor correspondence follows from a finite physical view
    covering both auxiliary radius-(r+1) balls around its source. -/
theorem PhysicalViewOn.corridor_local
    {n r : ℕ} {G G' : SimpleGraph (Fin n)}
    {S : State G} {S' : State G'}
    {σ τ : Equiv.Perm (Fin n)} {W : Finset (Fin n)}
    (V : PhysicalViewOn S S' σ τ W)
    (p : Fin n)
    (hcover : ∀ a,
      (ryo.StableTargets.within S.auxiliary (r+1) p a ∨
       ryo.StableTargets.within S'.auxiliary (r+1) (τ p) (τ a)) → a ∈ W) :
    ryo.StableCorridors.corridor S'.auxiliary S'.support r (τ p) =
      (ryo.StableCorridors.corridor S.auxiliary S.support r p).image σ := by
  classical
  have hreach (a : Fin n) :
      ryo.StableTargets.within S.auxiliary r p a ↔
      ryo.StableTargets.within S'.auxiliary r (τ p) (τ a) :=
    within_equiv_of_local_edges S.auxiliary S'.auxiliary τ p a
      (V.local_auxiliary_edges p hcover)
  have hmem (u : Fin n) :
      σ u ∈ ryo.StableCorridors.corridor S'.auxiliary S'.support r (τ p) ↔
      u ∈ ryo.StableCorridors.corridor S.auxiliary S.support r p := by
    rw [ryo.StableCorridors.mem_corridor_iff,
      ryo.StableCorridors.mem_corridor_iff]
    simp only [ryo.StableTargets.supportBall, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨a', ha', hu'⟩
      let a := τ.symm a'
      have heq : a' = τ a := by simp [a]
      rw [heq] at ha' hu'
      have ha : ryo.StableTargets.within S.auxiliary r p a :=
        (hreach a).2 ha'
      have haW : a ∈ W := hcover a (Or.inl
        (ryo.StableTargets.within_mono ha (by omega)))
      have hus : u ∈ S.support a := by
        rw [V.support a haW] at hu'
        simpa using hu'
      exact ⟨a, ha, hus⟩
    · rintro ⟨a, ha, hu⟩
      have haW : a ∈ W := hcover a (Or.inl
        (ryo.StableTargets.within_mono ha (by omega)))
      have hus : σ u ∈ S'.support (τ a) := by
        rw [V.support a haW]
        exact Finset.mem_image.mpr ⟨u, hu, rfl⟩
      exact ⟨τ a, (hreach a).1 ha, hus⟩
  ext v
  let u := σ.symm v
  have hv : v = σ u := by simp [u]
  rw [hv]
  simpa using (hmem u)

end ryo.Planar.TargetChoice
end Unit182
section Unit184
-- ryo.TargetSixthMatchedOutputDomain
open Finset SimpleGraph
open scoped Classical
namespace ryo.Planar.TargetChoice
open ryo.Planar.BagState
open ryo.Planar.ChoiceFamily

/-- A matched right q-near merged output has a q-near left representative.
    The complete left fiber, complete right inverse fiber, chosen targets,
    and right-fiber corridor correspondence are explicit local closure data. -/
theorem right_merged_output_has_left_q_matched_representative
    {n q : ℕ} {G G' : SimpleGraph (Fin n)}
    (S M : State G) (S' M' : State G')
    (σ τ : Equiv.Perm (Fin n)) (W : Finset (Fin n)) (u : Fin n)
    (V : PhysicalViewOn S S' σ τ W)
    (R R' : Finset (Fin n)) (choice choice' : Fin n → Finset (Fin n))
    (corridor corridor' : Fin n → Finset (Fin n))
    (hphysical : SixthPhysicalOutput S M R choice
      (fun x => (insert x (others R choice x)).biUnion corridor))
    (hphysical' : SixthPhysicalOutput S' M' R' choice'
      (fun x => (insert x (others R' choice' x)).biUnion corridor'))
    (hmass : ∀ i ∈ indices R choice,
      M.mass i = S.mass i + ∑ p ∈ others R choice i, S.mass p)
    (hmass' : ∀ j ∈ indices R' choice',
      M'.mass j = S'.mass j + ∑ p ∈ others R' choice' j, S'.mass p)
    (hR : ∀ p ∈ W, τ p ∈ R' ↔ p ∈ R)
    (hchoice : ∀ p ∈ W, choice' (τ p) = (choice p).image τ)
    (hwalkq : ∀ w, ryo.StableTargets.within G q u w ↔
      ryo.StableTargets.within G' q (σ u) (σ w))
    (j' : Fin n) (hj' : j' ∈ indices R' choice')
    (hj'Domain : j' ∈ supportRootDomain M' q (σ u))
    (hright : ∀ p' ∈ fiber R' choice' j', τ.symm p' ∈ W)
    (hleft : ∀ p ∈ fiber R choice (τ.symm j'), p ∈ W)
    (htargets : ∀ t ∈ choice (rep R choice (τ.symm j')), t ∈ W)
    (hcorridorRight : ∀ p' ∈ fiber R' choice' j',
      corridor' p' = (corridor (τ.symm p')).image σ) :
    ∃ i ∈ indices R choice,
      i ∈ supportRootDomain M q u ∧
      rep R' choice' (τ i) = j' ∧
      M'.support j' = (M.support i).image σ := by
  obtain ⟨i, hi, hiW, hmatch⟩ :=
    right_index_has_local_left_matched_index R R' choice choice' τ W
      hR hchoice j' hj' hright hleft
  let p := τ.symm j'
  have hj'R : j' ∈ R' := ((indexed_fibers R' choice').1 j' hj').1
  have hpW : p ∈ W := hright j'
    (Finset.mem_filter.mpr ⟨hj'R, rfl⟩)
  have hpR : p ∈ R := (hR p hpW).1 (by simpa [p] using hj'R)
  have hiEq : i = rep R choice p := by
    -- The index witness above is the canonical representative.
    have hiChoice : choice i = choice p := by
      have hτiR : τ i ∈ R' := (hR i hiW).2
        ((indexed_fibers R choice).1 i hi).1
      have hτiChoice : choice' (τ i) = choice' j' := by
        rw [← hmatch, rep_choice R' choice' hτiR]
      rw [hchoice i hiW] at hτiChoice
      have himage : (choice i).image τ = (choice p).image τ := by
        calc
          (choice i).image τ = choice' j' := hτiChoice
          _ = choice' (τ p) := by simp [p]
          _ = (choice p).image τ := hchoice p hpW
      exact Finset.image_inj τ.injective |>.mp himage
    have hrepEq := rep_eq_of_choice_eq R choice
      ((indexed_fibers R choice).1 i hi).1 hpR hiChoice
    rw [((indexed_fibers R choice).1 i hi).2.1] at hrepEq
    exact hrepEq
  have hleftI : ∀ z ∈ fiber R choice i, z ∈ W := by
    intro z hz
    have hc : choice i = choice p := by
      rw [hiEq]
      exact rep_choice R choice hpR
    exact hleft z (by simpa [fiber, p, hc] using hz)
  have hrightI : ∀ z' ∈ fiber R' choice' (τ i), τ.symm z' ∈ W := by
    intro z' hz'
    have hτiR : τ i ∈ R' := (hR i hiW).2
      ((indexed_fibers R choice).1 i hi).1
    have hc : choice' (τ i) = choice' j' := by
      rw [← hmatch, rep_choice R' choice' hτiR]
    exact hright z' (by simpa [fiber, hc] using hz')
  have hcorridorI : ∀ z ∈ fiber R choice i,
      corridor' (τ z) = (corridor z).image σ := by
    intro z hz
    have hzW := hleftI z hz
    have hzR : z ∈ R := (Finset.mem_filter.mp hz).1
    have hzi : choice z = choice i := (Finset.mem_filter.mp hz).2
    have hτzR : τ z ∈ R' := (hR z hzW).2 hzR
    have hτiR : τ i ∈ R' := (hR i hiW).2
      ((indexed_fibers R choice).1 i hi).1
    have hc : choice' (τ z) = choice' j' := by
      calc
        choice' (τ z) = (choice z).image τ := hchoice z hzW
        _ = (choice i).image τ := by rw [hzi]
        _ = choice' (τ i) := (hchoice i hiW).symm
        _ = choice' j' := by rw [← hmatch, rep_choice R' choice' hτiR]
    have hzRight : τ z ∈ fiber R' choice' j' :=
      Finset.mem_filter.mpr ⟨hτzR, hc⟩
    simpa using hcorridorRight (τ z) hzRight
  have hd := sixthMergedRepresentative_local_exact V R R' choice choice'
    corridor corridor' hphysical hphysical' hmass hmass'
    i hi hiW hR hchoice hleftI hrightI
    (by simpa [hiEq, p] using htargets) hcorridorI
  have hsupp : M'.support j' = (M.support i).image σ := by
    simpa [hmatch] using hd.2.2.1
  obtain ⟨_, w', hw', hnear'⟩ :=
    (mem_supportRootDomain_iff M' q (σ u) j').1 hj'Domain
  have hiActive : i ∈ M.active := by
    rw [hphysical.1]
    exact Finset.mem_union_left _ hi
  rw [hsupp] at hw'
  obtain ⟨w, hw, hwσ⟩ := Finset.mem_image.mp hw'
  have hnear : ryo.StableTargets.within G q u w :=
    (hwalkq w).2 (by simpa [hwσ] using hnear')
  exact ⟨i, hi, (mem_supportRootDomain_iff M q u i).2
    ⟨hiActive, w, hw, hnear⟩, hmatch, hsupp⟩

end ryo.Planar.TargetChoice
end Unit184
section Unit185
-- ryo.TargetSixthCorridorMonotone
open Finset SimpleGraph
open scoped Classical
namespace ryo.Planar.TargetChoice
open ryo.Planar.BagState
open ryo.Planar.ChoiceFamily

/-- The corridor proof tolerates any outer support-root domain at least as
    large as q+Lnew+(r+2)(L+1). This lets the larger equality-fiber radius
    serve as the single inspected view. -/
theorem right_output_fiber_corridor_eq_of_large_outer_domain
    {n q r L Lnew D : ℕ} {G G' : SimpleGraph (Fin n)}
    (old : State G) (old' live' M' : State G')
    (σ τ : Equiv.Perm (Fin n)) (u : Fin n)
    (R' : Finset (Fin n)) (choice' : Fin n → Finset (Fin n))
    (hphysical' : SixthPhysicalOutput live' M' R' choice'
      (fun x => (insert x (others R' choice' x)).biUnion
        (ryo.StableCorridors.corridor old'.auxiliary old'.support r)))
    (hR' : R' ⊆ old'.active)
    (hself : SelfSupported old) (hself' : SelfSupported old')
    (hdiam : ∀ z ∈ old.active,
      ∀ a b : (old.support z : Set (Fin n)),
      ∃ path : (G.induce (old.support z : Set (Fin n))).Walk a b,
        path.length ≤ L)
    (hdiamOld' : ∀ z ∈ old'.active,
      ∀ a b : (old'.support z : Set (Fin n)),
      ∃ path : (G'.induce (old'.support z : Set (Fin n))).Walk a b,
        path.length ≤ L)
    (hdiamM' : ∀ j ∈ M'.active,
      ∀ a b : (M'.support j : Set (Fin n)),
      ∃ path : (G'.induce (M'.support j : Set (Fin n))).Walk a b,
        path.length ≤ Lnew)
    (hD : q + Lnew + (r+2)*(L+1) ≤ D)
    (V : PhysicalViewOn old old' σ τ (supportRootDomain old D u))
    (houter : ∀ x, τ x ∈ supportRootDomain old' D (σ u) ↔
      x ∈ supportRootDomain old D u)
    (hwalk : ∀ w,
      ryo.StableTargets.within G (q + Lnew) u w ↔
      ryo.StableTargets.within G' (q + Lnew) (σ u) (σ w))
    (j' : Fin n) (hj' : j' ∈ indices R' choice')
    (hj'Domain : j' ∈ supportRootDomain M' q (σ u))
    (p' : Fin n) (hp' : p' ∈ fiber R' choice' j') :
    ryo.StableCorridors.corridor old'.auxiliary old'.support r p' =
      (ryo.StableCorridors.corridor old.auxiliary old.support r
        (τ.symm p')).image σ := by
  have hinner := V.inner_domain_transport_of_outer u
    (by omega : q + Lnew ≤ D) houter hwalk
  have hpRight : p' ∈ supportRootDomain old' (q + Lnew) (σ u) :=
    sixthPhysicalOutput_output_domain_fiber_old_domain old' live' M'
      R' choice' hphysical' hR' hself' hdiamM'
        (σ u) j' p' hj' hj'Domain hp'
  have hpLeft : τ.symm p' ∈ supportRootDomain old (q + Lnew) u :=
    (hinner (τ.symm p')).1 (by simpa using hpRight)
  have hcover : ∀ a,
      (ryo.StableTargets.within old.auxiliary (r+1) (τ.symm p') a ∨
       ryo.StableTargets.within old'.auxiliary (r+1) p' (τ a)) →
      a ∈ supportRootDomain old D u := by
    intro a ha
    rcases ha with hl | hr
    · have h := aux_ball_in_supportRootDomain_buffer old hself hdiam
        u (τ.symm p') a hpLeft hl
      have h' : a ∈ supportRootDomain old
          (q + Lnew + (r+2)*(L+1)) u := by
        simpa [Nat.add_assoc] using h
      exact supportRootDomain_mono old u a hD h'
    · have h := aux_ball_in_supportRootDomain_buffer old' hself' hdiamOld'
        (σ u) p' (τ a) hpRight hr
      have h' : τ a ∈ supportRootDomain old'
          (q + Lnew + (r+2)*(L+1)) (σ u) := by
        simpa [Nat.add_assoc] using h
      exact (houter a).1 (supportRootDomain_mono old' (σ u) (τ a) hD h')
  simpa using V.corridor_local (τ.symm p') (by simpa using hcover)

end ryo.Planar.TargetChoice
end Unit185
section Unit189
-- ryo.TargetFrozenLiveMergedBridge
open Finset SimpleGraph
open scoped Classical
namespace ryo.Planar.TargetChoice
open ryo.Planar.BagState
open ryo.Planar.ChoiceFamily

/-- One q-near right merged output matches a left output when targets and
    corridors are frozen in Q but the merge acts on the discarded live state. -/
theorem right_q_merged_output_matched_frozen_live
    {n q r L Lnew : ℕ} {G G' : SimpleGraph (Fin n)}
    (Q live M : State G) (Q' live' M' : State G')
    (σ τ : Equiv.Perm (Fin n)) (u : Fin n)
    (bin bin' : Fin n → ℕ) (bit : ℕ → Bool)
    (R R' : Finset (Fin n))
    (hphysical : SixthPhysicalOutput live M R (highestTargets Q r bin bit)
      (fun x => (insert x (others R (highestTargets Q r bin bit) x)).biUnion
        (ryo.StableCorridors.corridor Q.auxiliary Q.support r)))
    (hphysical' : SixthPhysicalOutput live' M' R' (highestTargets Q' r bin' bit)
      (fun x => (insert x (others R' (highestTargets Q' r bin' bit) x)).biUnion
        (ryo.StableCorridors.corridor Q'.auxiliary Q'.support r)))
    (hmass : ∀ i ∈ indices R (highestTargets Q r bin bit),
      M.mass i = live.mass i + ∑ p ∈ others R (highestTargets Q r bin bit) i, live.mass p)
    (hmass' : ∀ j ∈ indices R' (highestTargets Q' r bin' bit),
      M'.mass j = live'.mass j + ∑ p ∈ others R' (highestTargets Q' r bin' bit) j, live'.mass p)
    (hRactive : R ⊆ Q.active) (hRactive' : R' ⊆ Q'.active)
    (hRnonempty : ∀ x ∈ R, (highestTargets Q r bin bit x).Nonempty)
    (hself : SelfSupported Q) (hself' : SelfSupported Q')
    (hdiam : ∀ z ∈ Q.active,
      ∀ a b : (Q.support z : Set (Fin n)),
      ∃ path : (G.induce (Q.support z : Set (Fin n))).Walk a b,
        path.length ≤ L)
    (hdiam' : ∀ z ∈ Q'.active,
      ∀ a b : (Q'.support z : Set (Fin n)),
      ∃ path : (G'.induce (Q'.support z : Set (Fin n))).Walk a b,
        path.length ≤ L)
    (hdiamM' : ∀ j ∈ M'.active,
      ∀ a b : (M'.support j : Set (Fin n)),
      ∃ path : (G'.induce (M'.support j : Set (Fin n))).Walk a b,
        path.length ≤ Lnew)
    (VQ : PhysicalViewOn Q Q' σ τ
      (supportRootDomain Q (q + Lnew + (2*r+3)*(L+1)) u))
    (Vlive : PhysicalViewOn live live' σ τ
      (supportRootDomain Q (q + Lnew + (2*r+3)*(L+1)) u))
    (houter : ∀ x, τ x ∈ supportRootDomain Q'
        (q + Lnew + (2*r+3)*(L+1)) (σ u) ↔
      x ∈ supportRootDomain Q (q + Lnew + (2*r+3)*(L+1)) u)
    (hwalkInner : ∀ w,
      ryo.StableTargets.within G (q + Lnew) u w ↔
      ryo.StableTargets.within G' (q + Lnew) (σ u) (σ w))
    (hwalkq : ∀ w,
      ryo.StableTargets.within G q u w ↔
      ryo.StableTargets.within G' q (σ u) (σ w))
    (hR : ∀ p ∈ supportRootDomain Q
        (q + Lnew + (2*r+3)*(L+1)) u,
      τ p ∈ R' ↔ p ∈ R)
    (hchoice : ∀ p ∈ supportRootDomain Q
        (q + Lnew + (2*r+3)*(L+1)) u,
      highestTargets Q' r bin' bit (τ p) =
        (highestTargets Q r bin bit p).image τ)
    (j' : Fin n) (hj' : j' ∈ indices R' (highestTargets Q' r bin' bit))
    (hj'Q : j' ∈ supportRootDomain M' q (σ u)) :
    ∃ i ∈ indices R (highestTargets Q r bin bit),
      i ∈ supportRootDomain M q u ∧
      rep R' (highestTargets Q' r bin' bit) (τ i) = j' ∧
      M'.support j' = (M.support i).image σ := by
  let D := q + Lnew + (2*r+3)*(L+1)
  let W := supportRootDomain Q D u
  have hclosures := right_output_source_left_fiber_and_targets_in_outer_domain
    Q Q' live' M' σ τ u bin bit R R' (highestTargets Q' r bin' bit)
    hphysical' hRactive hRactive' hRnonempty hself hself'
    hdiam hdiamM' VQ houter hwalkInner hR j' hj' hj'Q
  have hinner := VQ.inner_domain_transport_of_outer u
    (by omega : q + Lnew ≤ D) houter hwalkInner
  have hright : ∀ p' ∈ fiber R' (highestTargets Q' r bin' bit) j',
      τ.symm p' ∈ W := by
    intro p' hp'
    have hpInner := right_output_fiber_preimage_in_old_domain
      Q Q' live' M' σ τ u R' (highestTargets Q' r bin' bit)
      hphysical' hRactive' hself' hdiamM' hinner j' hj' hj'Q p' hp'
    exact supportRootDomain_mono Q u (τ.symm p') (by omega) hpInner
  have hDcorr : q + Lnew + (r+2)*(L+1) ≤ D := by
    dsimp [D]
    exact Nat.add_le_add_left
      (Nat.mul_le_mul_right (L+1) (by omega : r+2 ≤ 2*r+3))
      (q+Lnew)
  have hcorridor : ∀ p' ∈ fiber R' (highestTargets Q' r bin' bit) j',
      ryo.StableCorridors.corridor Q'.auxiliary Q'.support r p' =
        (ryo.StableCorridors.corridor Q.auxiliary Q.support r
          (τ.symm p')).image σ := by
    intro p' hp'
    exact right_output_fiber_corridor_eq_of_large_outer_domain
      Q Q' live' M' σ τ u R' (highestTargets Q' r bin' bit)
      hphysical' hRactive' hself hself' hdiam hdiam' hdiamM'
      hDcorr VQ houter hwalkInner j' hj' hj'Q p' hp'
  exact right_merged_output_has_left_q_matched_representative
    live M live' M' σ τ W u Vlive R R'
    (highestTargets Q r bin bit) (highestTargets Q' r bin' bit)
    (ryo.StableCorridors.corridor Q.auxiliary Q.support r)
    (ryo.StableCorridors.corridor Q'.auxiliary Q'.support r)
    hphysical hphysical' hmass hmass' hR hchoice hwalkq
    j' hj' hj'Q hright hclosures.1 hclosures.2 hcorridor

end ryo.Planar.TargetChoice
end Unit189
section Unit190
-- ryo.TargetReverseQDomainView
open Finset SimpleGraph
open scoped Classical
namespace ryo.Planar.TargetChoice
open ryo.Planar.BagState

theorem PhysicalViewOn.symm_on_Q_domain
    {n q : ℕ} {G G' : SimpleGraph (Fin n)}
    {S Q : State G} {S' Q' : State G'}
    {σ τ : Equiv.Perm (Fin n)} {u : Fin n}
    (V : PhysicalViewOn S S' σ τ (supportRootDomain Q q u))
    (hdom : ∀ x, τ x ∈ supportRootDomain Q' q (σ u) ↔
      x ∈ supportRootDomain Q q u) :
    PhysicalViewOn S' S σ.symm τ.symm
      (supportRootDomain Q' q (σ u)) := by
  have hmem (y : Fin n)
      (hy : y ∈ supportRootDomain Q' q (σ u)) :
      τ.symm y ∈ supportRootDomain Q q u := by
    exact (hdom (τ.symm y)).1 (by simpa using hy)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a ha
    simpa using (V.active (τ.symm a) (hmem a ha)).symm
  · intro a ha
    have h := V.bag (τ.symm a) (hmem a ha)
    have h' : S'.bag a = (S.bag (τ.symm a)).image σ := by simpa using h
    rw [h']
    ext z
    simp
  · intro a ha
    have h := V.support (τ.symm a) (hmem a ha)
    have h' : S'.support a = (S.support (τ.symm a)).image σ := by simpa using h
    rw [h']
    ext z
    simp
  · intro a ha b hb
    simpa using (V.marked (τ.symm a) (hmem a ha)
      (τ.symm b) (hmem b hb)).symm
  · intro a ha b hb v hv w hw
    have hbagA := V.bag (τ.symm a) (hmem a ha)
    have hbagB := V.bag (τ.symm b) (hmem b hb)
    have hv' : σ.symm v ∈ S.bag (τ.symm a) := by
      rw [show a = τ (τ.symm a) by simp, hbagA] at hv
      obtain ⟨v₀, hv₀, rfl⟩ := Finset.mem_image.mp hv
      simpa using hv₀
    have hw' : σ.symm w ∈ S.bag (τ.symm b) := by
      rw [show b = τ (τ.symm b) by simp, hbagB] at hw
      obtain ⟨w₀, hw₀, rfl⟩ := Finset.mem_image.mp hw
      simpa using hw₀
    simpa using (V.surviving (τ.symm a) (hmem a ha)
      (τ.symm b) (hmem b hb) (σ.symm v) hv' (σ.symm w) hw').symm
  · intro a ha
    simpa using (V.mass (τ.symm a) (hmem a ha)).symm

end ryo.Planar.TargetChoice
end Unit190
section Unit191
-- ryo.TargetFrozenLiveReverseBridge
open Finset SimpleGraph
open scoped Classical
namespace ryo.Planar.TargetChoice
open ryo.Planar.BagState
open ryo.Planar.ChoiceFamily

theorem left_q_merged_output_matched_frozen_live
    {n q r L Lnew : ℕ} {G G' : SimpleGraph (Fin n)}
    (Q live M : State G) (Q' live' M' : State G')
    (σ τ : Equiv.Perm (Fin n)) (u : Fin n)
    (bin bin' : Fin n → ℕ) (bit : ℕ → Bool)
    (R R' : Finset (Fin n))
    (hphysical : SixthPhysicalOutput live M R (highestTargets Q r bin bit)
      (fun x => (insert x (others R (highestTargets Q r bin bit) x)).biUnion
        (ryo.StableCorridors.corridor Q.auxiliary Q.support r)))
    (hphysical' : SixthPhysicalOutput live' M' R' (highestTargets Q' r bin' bit)
      (fun x => (insert x (others R' (highestTargets Q' r bin' bit) x)).biUnion
        (ryo.StableCorridors.corridor Q'.auxiliary Q'.support r)))
    (hmass : ∀ i ∈ indices R (highestTargets Q r bin bit),
      M.mass i = live.mass i + ∑ p ∈ others R (highestTargets Q r bin bit) i, live.mass p)
    (hmass' : ∀ j ∈ indices R' (highestTargets Q' r bin' bit),
      M'.mass j = live'.mass j + ∑ p ∈ others R' (highestTargets Q' r bin' bit) j, live'.mass p)
    (hRactive : R ⊆ Q.active) (hRactive' : R' ⊆ Q'.active)
    (hRnonempty' : ∀ x ∈ R', (highestTargets Q' r bin' bit x).Nonempty)
    (hself : SelfSupported Q) (hself' : SelfSupported Q')
    (hdiam : ∀ z ∈ Q.active,
      ∀ a b : (Q.support z : Set (Fin n)),
      ∃ path : (G.induce (Q.support z : Set (Fin n))).Walk a b,
        path.length ≤ L)
    (hdiam' : ∀ z ∈ Q'.active,
      ∀ a b : (Q'.support z : Set (Fin n)),
      ∃ path : (G'.induce (Q'.support z : Set (Fin n))).Walk a b,
        path.length ≤ L)
    (hdiamM : ∀ j ∈ M.active,
      ∀ a b : (M.support j : Set (Fin n)),
      ∃ path : (G.induce (M.support j : Set (Fin n))).Walk a b,
        path.length ≤ Lnew)
    (VQ : PhysicalViewOn Q Q' σ τ
      (supportRootDomain Q (q + Lnew + (2*r+3)*(L+1)) u))
    (Vlive : PhysicalViewOn live live' σ τ
      (supportRootDomain Q (q + Lnew + (2*r+3)*(L+1)) u))
    (houter : ∀ x, τ x ∈ supportRootDomain Q'
        (q + Lnew + (2*r+3)*(L+1)) (σ u) ↔
      x ∈ supportRootDomain Q (q + Lnew + (2*r+3)*(L+1)) u)
    (hwalkInner : ∀ w,
      ryo.StableTargets.within G (q + Lnew) u w ↔
      ryo.StableTargets.within G' (q + Lnew) (σ u) (σ w))
    (hwalkq : ∀ w,
      ryo.StableTargets.within G q u w ↔
      ryo.StableTargets.within G' q (σ u) (σ w))
    (hR : ∀ p ∈ supportRootDomain Q
        (q + Lnew + (2*r+3)*(L+1)) u,
      τ p ∈ R' ↔ p ∈ R)
    (hchoice : ∀ p ∈ supportRootDomain Q
        (q + Lnew + (2*r+3)*(L+1)) u,
      highestTargets Q' r bin' bit (τ p) =
        (highestTargets Q r bin bit p).image τ)
    (i : Fin n) (hi : i ∈ indices R (highestTargets Q r bin bit))
    (hiDomain : i ∈ supportRootDomain M q u) :
    ∃ j ∈ indices R' (highestTargets Q' r bin' bit),
      j ∈ supportRootDomain M' q (σ u) ∧
      rep R (highestTargets Q r bin bit) (τ.symm j) = i ∧
      M.support i = (M'.support j).image σ.symm := by
  let D := q + Lnew + (2*r+3)*(L+1)
  have Vrev : PhysicalViewOn Q' Q σ.symm τ.symm
      (supportRootDomain Q' D (σ u)) :=
    VQ.symm_supportRootDomain houter
  have Vliverev : PhysicalViewOn live' live σ.symm τ.symm
      (supportRootDomain Q' D (σ u)) :=
    Vlive.symm_on_Q_domain houter
  have houterRev : ∀ y,
      τ.symm y ∈ supportRootDomain Q D (σ.symm (σ u)) ↔
      y ∈ supportRootDomain Q' D (σ u) := by
    intro y
    simpa [D] using (houter (τ.symm y)).symm
  have hwalkInnerRev : ∀ w,
      ryo.StableTargets.within G' (q + Lnew) (σ u) w ↔
      ryo.StableTargets.within G (q + Lnew) (σ.symm (σ u)) (σ.symm w) := by
    intro w
    simpa using (hwalkInner (σ.symm w)).symm
  have hwalkqRev : ∀ w,
      ryo.StableTargets.within G' q (σ u) w ↔
      ryo.StableTargets.within G q (σ.symm (σ u)) (σ.symm w) := by
    intro w
    simpa using (hwalkq (σ.symm w)).symm
  have hRRev : ∀ y ∈ supportRootDomain Q' D (σ u),
      τ.symm y ∈ R ↔ y ∈ R' := by
    intro y hy
    have hx : τ.symm y ∈ supportRootDomain Q D u :=
      (houter (τ.symm y)).1 (by simpa [D] using hy)
    simpa using (hR (τ.symm y) hx).symm
  have hchoiceRev : ∀ y ∈ supportRootDomain Q' D (σ u),
      highestTargets Q r bin bit (τ.symm y) =
        (highestTargets Q' r bin' bit y).image τ.symm := by
    intro y hy
    have hx : τ.symm y ∈ supportRootDomain Q D u :=
      (houter (τ.symm y)).1 (by simpa [D] using hy)
    have h := hchoice (τ.symm y) hx
    have h' : highestTargets Q' r bin' bit y =
        (highestTargets Q r bin bit (τ.symm y)).image τ := by
      simpa using h
    rw [h']
    ext z
    simp
  simpa using right_q_merged_output_matched_frozen_live
    Q' live' M' Q live M σ.symm τ.symm (σ u) bin' bin bit R' R
    hphysical' hphysical hmass' hmass hRactive' hRactive
    hRnonempty' hself' hself hdiam' hdiam hdiamM
    Vrev Vliverev houterRev hwalkInnerRev hwalkqRev hRRev hchoiceRev
    i hi (by simpa using hiDomain)

end ryo.Planar.TargetChoice
end Unit191
section Unit192
-- ryo.TargetFrozenLiveQDomain
open Finset SimpleGraph
open scoped Classical
namespace ryo.Planar.TargetChoice
open ryo.Planar.BagState
open ryo.Planar.ChoiceFamily

theorem sixth_frozen_live_two_sided_q_output_domain
    {n q r L Lnew : ℕ} {G G' : SimpleGraph (Fin n)}
    (Q live M : State G) (Q' live' M' : State G')
    (σ τ : Equiv.Perm (Fin n)) (u : Fin n)
    (bin bin' : Fin n → ℕ) (bit : ℕ → Bool)
    (R R' : Finset (Fin n))
    (hphysical : SixthPhysicalOutput live M R (highestTargets Q r bin bit)
      (fun x => (insert x (others R (highestTargets Q r bin bit) x)).biUnion
        (ryo.StableCorridors.corridor Q.auxiliary Q.support r)))
    (hphysical' : SixthPhysicalOutput live' M' R' (highestTargets Q' r bin' bit)
      (fun x => (insert x (others R' (highestTargets Q' r bin' bit) x)).biUnion
        (ryo.StableCorridors.corridor Q'.auxiliary Q'.support r)))
    (hmass : ∀ i ∈ indices R (highestTargets Q r bin bit),
      M.mass i = live.mass i + ∑ p ∈ others R (highestTargets Q r bin bit) i, live.mass p)
    (hmass' : ∀ j ∈ indices R' (highestTargets Q' r bin' bit),
      M'.mass j = live'.mass j + ∑ p ∈ others R' (highestTargets Q' r bin' bit) j, live'.mass p)
    (hLive : live.active ⊆ Q.active) (hLive' : live'.active ⊆ Q'.active)
    (hsupport : live.support = Q.support)
    (hsupport' : live'.support = Q'.support)
    (hRactive : R ⊆ Q.active) (hRactive' : R' ⊆ Q'.active)
    (hRnonempty : ∀ x ∈ R, (highestTargets Q r bin bit x).Nonempty)
    (hRnonempty' : ∀ x ∈ R', (highestTargets Q' r bin' bit x).Nonempty)
    (hself : SelfSupported Q) (hself' : SelfSupported Q')
    (hdiam : ∀ z ∈ Q.active,
      ∀ a b : (Q.support z : Set (Fin n)),
      ∃ path : (G.induce (Q.support z : Set (Fin n))).Walk a b,
        path.length ≤ L)
    (hdiam' : ∀ z ∈ Q'.active,
      ∀ a b : (Q'.support z : Set (Fin n)),
      ∃ path : (G'.induce (Q'.support z : Set (Fin n))).Walk a b,
        path.length ≤ L)
    (hdiamM : ∀ j ∈ M.active,
      ∀ a b : (M.support j : Set (Fin n)),
      ∃ path : (G.induce (M.support j : Set (Fin n))).Walk a b,
        path.length ≤ Lnew)
    (hdiamM' : ∀ j ∈ M'.active,
      ∀ a b : (M'.support j : Set (Fin n)),
      ∃ path : (G'.induce (M'.support j : Set (Fin n))).Walk a b,
        path.length ≤ Lnew)
    (VQ : PhysicalViewOn Q Q' σ τ
      (supportRootDomain Q (q + Lnew + (2*r+3)*(L+1)) u))
    (Vlive : PhysicalViewOn live live' σ τ
      (supportRootDomain Q (q + Lnew + (2*r+3)*(L+1)) u))
    (hLiveDecision : ∀ p ∈ supportRootDomain Q
        (q + Lnew + (2*r+3)*(L+1)) u,
      τ p ∈ live'.active ↔ p ∈ live.active)
    (houter : ∀ x, τ x ∈ supportRootDomain Q'
        (q + Lnew + (2*r+3)*(L+1)) (σ u) ↔
      x ∈ supportRootDomain Q (q + Lnew + (2*r+3)*(L+1)) u)
    (hwalkInner : ∀ w,
      ryo.StableTargets.within G (q + Lnew) u w ↔
      ryo.StableTargets.within G' (q + Lnew) (σ u) (σ w))
    (hwalkq : ∀ w,
      ryo.StableTargets.within G q u w ↔
      ryo.StableTargets.within G' q (σ u) (σ w))
    (hR : ∀ p ∈ supportRootDomain Q
        (q + Lnew + (2*r+3)*(L+1)) u,
      τ p ∈ R' ↔ p ∈ R)
    (hchoice : ∀ p ∈ supportRootDomain Q
        (q + Lnew + (2*r+3)*(L+1)) u,
      highestTargets Q' r bin' bit (τ p) =
        (highestTargets Q r bin bit p).image τ) :
    ∃ υ : Equiv.Perm (Fin n),
      ∀ x, υ x ∈ supportRootDomain M' q (σ u) ↔
        x ∈ supportRootDomain M q u := by
  let D := q + Lnew + (2*r+3)*(L+1)
  let W := supportRootDomain Q D u
  let A := supportRootDomain M q u
  let B := supportRootDomain M' q (σ u)
  have hAOld (x : Fin n) (hx : x ∈ A) : x ∈ W := by
    have h := sixthPhysicalOutput_output_domain_subset_old_domain
      Q live M R (highestTargets Q r bin bit) hphysical hsupport
      hLive hRactive hself hdiamM u x hx
    exact supportRootDomain_mono Q u x (by omega : q + Lnew ≤ D) h
  have hBOld (y : Fin n) (hy : y ∈ B) :
      τ.symm y ∈ W := by
    have h := sixthPhysicalOutput_output_domain_subset_old_domain
      Q' live' M' R' (highestTargets Q' r bin' bit) hphysical' hsupport'
      hLive' hRactive' hself' hdiamM' (σ u) y hy
    exact (houter (τ.symm y)).1 (by
      simpa using supportRootDomain_mono Q' (σ u) y
        (by omega : q + Lnew ≤ D) h)
  have hqdom : ∀ x, τ x ∈ supportRootDomain Q' q (σ u) ↔
      x ∈ supportRootDomain Q q u :=
    VQ.inner_domain_transport_of_outer u (by omega : q ≤ D) houter hwalkq
  have Vq : PhysicalViewOn Q Q' σ τ (supportRootDomain Q q u) := by
    have hsub : supportRootDomain Q q u ⊆ W := by
      intro x hx
      exact supportRootDomain_mono Q u x (by omega : q ≤ D) hx
    exact ⟨fun x hx => VQ.active x (hsub hx),
      fun x hx => VQ.bag x (hsub hx),
      fun x hx => VQ.support x (hsub hx),
      fun x hx y hy => VQ.marked x (hsub hx) y (hsub hy),
      fun x hx y hy a ha b hb => VQ.surviving x (hsub hx) y (hsub hy) a ha b hb,
      fun x hx => VQ.mass x (hsub hx)⟩
  have hstable : ∀ x ∈ supportRootDomain Q q u,
      τ x ∈ live'.active \ R' ↔ x ∈ live.active \ R := by
    intro x hx
    have hxW : x ∈ W := supportRootDomain_mono Q u x
      (by omega : q ≤ D) hx
    simp only [Finset.mem_sdiff, hLiveDecision x hxW, hR x hxW]
  have hstableBridge := sixthStable_output_domain_transport_of_local_decisions
    Q live M Q' live' M' σ τ u R R'
    (highestTargets Q r bin bit) (highestTargets Q' r bin' bit)
    (fun x => (insert x (others R (highestTargets Q r bin bit) x)).biUnion
      (ryo.StableCorridors.corridor Q.auxiliary Q.support r))
    (fun x => (insert x (others R' (highestTargets Q' r bin' bit) x)).biUnion
      (ryo.StableCorridors.corridor Q'.auxiliary Q'.support r))
    hphysical hphysical' hLive hLive'
    hsupport hsupport' Vq hqdom hwalkq hstable
  have hASplit : A ⊆ indices R (highestTargets Q r bin bit) ∪
      (Finset.univ \ R) := by
    intro x hx
    have hxA := (mem_supportRootDomain_iff M q u x).1 hx |>.1
    rw [hphysical.1] at hxA
    rcases Finset.mem_union.mp hxA with hi | hs
    · exact Finset.mem_union_left _ hi
    · exact Finset.mem_union_right _
        (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, (Finset.mem_sdiff.mp hs).2⟩)
  have hBSplit : B ⊆ indices R' (highestTargets Q' r bin' bit) ∪
      (Finset.univ \ R') := by
    intro y hy
    have hyA := (mem_supportRootDomain_iff M' q (σ u) y).1 hy |>.1
    rw [hphysical'.1] at hyA
    rcases Finset.mem_union.mp hyA with hi | hs
    · exact Finset.mem_union_left _ hi
    · exact Finset.mem_union_right _
        (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, (Finset.mem_sdiff.mp hs).2⟩)
  have hMergedB : ∀ j ∈ B, j ∈ indices R' (highestTargets Q' r bin' bit) →
      ∃ i ∈ A, i ∈ indices R (highestTargets Q r bin bit) ∧
        rep R' (highestTargets Q' r bin' bit) (τ i) = j := by
    intro j hjB hjI
    obtain ⟨i, hiI, hiA, hmatch, _⟩ :=
      right_q_merged_output_matched_frozen_live
        Q live M Q' live' M' σ τ u bin bin' bit R R'
        hphysical hphysical' hmass hmass' hRactive hRactive'
        hRnonempty hself hself' hdiam hdiam' hdiamM' VQ Vlive houter
        hwalkInner hwalkq hR hchoice j hjI hjB
    exact ⟨i, hiA, hiI, hmatch⟩
  have hMergedF : ∀ i ∈ A, i ∈ indices R (highestTargets Q r bin bit) →
      rep R' (highestTargets Q' r bin' bit) (τ i) ∈ B := by
    intro i hiA hiI
    obtain ⟨j, hjI, hjB, hmatch, _⟩ :=
      left_q_merged_output_matched_frozen_live
        Q live M Q' live' M' σ τ u bin bin' bit R R' hphysical hphysical'
        hmass hmass' hRactive hRactive' hRnonempty' hself hself'
        hdiam hdiam' hdiamM VQ Vlive houter hwalkInner hwalkq hR hchoice
        i hiI hiA
    have heq := reverse_matched_index_eq_canonical R R'
      (highestTargets Q r bin bit) (highestTargets Q' r bin' bit)
      τ W hR hchoice i j hiI (hAOld i hiA) hjI (hBOld j hjB) hmatch
    rwa [heq]
  have hStableF : ∀ x ∈ A, x ∉ R → τ x ∈ B := by
    intro x hx hxNotR
    have hxActive := (mem_supportRootDomain_iff M q u x).1 hx |>.1
    rw [hphysical.1] at hxActive
    have hxStable : x ∈ live.active \ R := by
      rcases Finset.mem_union.mp hxActive with hi | hs
      · exact False.elim (hxNotR ((indexed_fibers R _).1 x hi).1)
      · exact hs
    exact (hstableBridge.2 x hxStable hx).2.1
  have hStableB : ∀ y ∈ B, y ∉ R' →
      τ.symm y ∈ A ∧ τ.symm y ∉ R := by
    intro y hy hyNotR
    have hyActive := (mem_supportRootDomain_iff M' q (σ u) y).1 hy |>.1
    rw [hphysical'.1] at hyActive
    have hyStable : y ∈ live'.active \ R' := by
      rcases Finset.mem_union.mp hyActive with hi | hs
      · exact False.elim (hyNotR ((indexed_fibers R' _).1 y hi).1)
      · exact hs
    have h := hstableBridge.1 (τ.symm y) (by simpa using hyStable)
      (by simpa using hy)
    exact ⟨h.2.1, (Finset.mem_sdiff.mp h.1).2⟩
  obtain ⟨υ, _, _, hdomOut⟩ := sixthOutputDomain_eq_of_merged_stable_cases
    R R' (highestTargets Q r bin bit) (highestTargets Q' r bin' bit)
    τ W A B hASplit hAOld hR hchoice hBSplit
    hMergedF hStableF hMergedB hStableB
  exact ⟨υ, hdomOut⟩

end ryo.Planar.TargetChoice
end Unit192
section Unit194
-- ryo.TargetFrozenLiveQClosures
open Finset SimpleGraph
open scoped Classical
namespace ryo.Planar.TargetChoice
open ryo.Planar.BagState
open ryo.Planar.ChoiceFamily

theorem sixth_frozen_live_q_merged_output_closures
    {n q r L Lnew : ℕ} {G G' : SimpleGraph (Fin n)}
    (Q live M : State G) (Q' live' M' : State G')
    (σ τ : Equiv.Perm (Fin n)) (u : Fin n)
    (bin bin' : Fin n → ℕ) (bit : ℕ → Bool)
    (R R' : Finset (Fin n))
    (hphysical : SixthPhysicalOutput live M R (highestTargets Q r bin bit)
      (fun x => (insert x (others R (highestTargets Q r bin bit) x)).biUnion
        (ryo.StableCorridors.corridor Q.auxiliary Q.support r)))
    (hphysical' : SixthPhysicalOutput live' M' R' (highestTargets Q' r bin' bit)
      (fun x => (insert x (others R' (highestTargets Q' r bin' bit) x)).biUnion
        (ryo.StableCorridors.corridor Q'.auxiliary Q'.support r)))
    (hRactive : R ⊆ Q.active) (hRactive' : R' ⊆ Q'.active)
    (hRnonempty : ∀ x ∈ R, (highestTargets Q r bin bit x).Nonempty)
    (hself : SelfSupported Q) (hself' : SelfSupported Q')
    (hdiam : ∀ z ∈ Q.active,
      ∀ a b : (Q.support z : Set (Fin n)),
      ∃ path : (G.induce (Q.support z : Set (Fin n))).Walk a b,
        path.length ≤ L)
    (hdiam' : ∀ z ∈ Q'.active,
      ∀ a b : (Q'.support z : Set (Fin n)),
      ∃ path : (G'.induce (Q'.support z : Set (Fin n))).Walk a b,
        path.length ≤ L)
    (hdiamM : ∀ j ∈ M.active,
      ∀ a b : (M.support j : Set (Fin n)),
      ∃ path : (G.induce (M.support j : Set (Fin n))).Walk a b,
        path.length ≤ Lnew)
    (hdiamM' : ∀ j ∈ M'.active,
      ∀ a b : (M'.support j : Set (Fin n)),
      ∃ path : (G'.induce (M'.support j : Set (Fin n))).Walk a b,
        path.length ≤ Lnew)
    (V : PhysicalViewOn Q Q' σ τ
      (supportRootDomain Q (q + Lnew + (2*r+3)*(L+1)) u))
    (houter : ∀ x, τ x ∈ supportRootDomain Q'
        (q + Lnew + (2*r+3)*(L+1)) (σ u) ↔
      x ∈ supportRootDomain Q (q + Lnew + (2*r+3)*(L+1)) u)
    (hwalkInner : ∀ w,
      ryo.StableTargets.within G (q + Lnew) u w ↔
      ryo.StableTargets.within G' (q + Lnew) (σ u) (σ w))
    (hR : ∀ p ∈ supportRootDomain Q
        (q + Lnew + (2*r+3)*(L+1)) u,
      τ p ∈ R' ↔ p ∈ R)
    (hchoice : ∀ p ∈ supportRootDomain Q
        (q + Lnew + (2*r+3)*(L+1)) u,
      highestTargets Q' r bin' bit (τ p) =
        (highestTargets Q r bin bit p).image τ)
    (i : Fin n) (hi : i ∈ indices R (highestTargets Q r bin bit))
    (hiQ : i ∈ supportRootDomain M q u)
    (j : Fin n) (hj : j ∈ indices R' (highestTargets Q' r bin' bit))
    (hjQ : j ∈ supportRootDomain M' q (σ u))
    (hmatch : rep R' (highestTargets Q' r bin' bit) (τ i) = j) :
    (∀ p ∈ fiber R (highestTargets Q r bin bit) i,
      p ∈ supportRootDomain Q (q + Lnew + (2*r+3)*(L+1)) u) ∧
    (∀ p' ∈ fiber R' (highestTargets Q' r bin' bit) (τ i),
      τ.symm p' ∈ supportRootDomain Q (q + Lnew + (2*r+3)*(L+1)) u) ∧
    (∀ t ∈ highestTargets Q r bin bit i,
      t ∈ supportRootDomain Q (q + Lnew + (2*r+3)*(L+1)) u) ∧
    (∀ p ∈ fiber R (highestTargets Q r bin bit) i,
      ryo.StableCorridors.corridor Q'.auxiliary Q'.support r (τ p) =
        (ryo.StableCorridors.corridor Q.auxiliary Q.support r p).image σ) := by
  let D := q + Lnew + (2*r+3)*(L+1)
  have hiR : i ∈ R := ((indexed_fibers R _).1 i hi).1
  have hiFiber : i ∈ fiber R (highestTargets Q r bin bit) i :=
    Finset.mem_filter.mpr ⟨hiR, rfl⟩
  have hiOld := sixthPhysicalOutput_output_domain_fiber_old_domain
    Q live M R (highestTargets Q r bin bit) hphysical hRactive hself hdiamM
    u i i hi hiQ hiFiber
  have hleft := highest_target_fiber_and_targets_in_supportRootDomain
    Q hself hdiam bin bit R hRactive hRnonempty u i hiR hiOld
  have hinner := V.inner_domain_transport_of_outer u
    (by omega : q + Lnew ≤ D) houter hwalkInner
  have hjR : j ∈ R' := ((indexed_fibers R' _).1 j hj).1
  have hiW : i ∈ supportRootDomain Q D u :=
    supportRootDomain_mono Q u i (by omega) hiOld
  have hτiR : τ i ∈ R' := (hR i hiW).2 hiR
  have hchoiceRight : highestTargets Q' r bin' bit (τ i) =
      highestTargets Q' r bin' bit j := by
    rw [← hmatch]
    exact (rep_choice R' (highestTargets Q' r bin' bit) hτiR).symm
  have hright : ∀ p' ∈ fiber R' (highestTargets Q' r bin' bit) (τ i),
      τ.symm p' ∈ supportRootDomain Q D u := by
    intro p' hp'
    have hpj : p' ∈ fiber R' (highestTargets Q' r bin' bit) j := by
      simpa [fiber, hchoiceRight] using hp'
    have hpInner := right_output_fiber_preimage_in_old_domain
      Q Q' live' M' σ τ u R' (highestTargets Q' r bin' bit)
      hphysical' hRactive' hself' hdiamM' hinner j hj hjQ p' hpj
    exact supportRootDomain_mono Q u (τ.symm p') (by omega) hpInner
  have hcorr : ∀ p ∈ fiber R (highestTargets Q r bin bit) i,
      ryo.StableCorridors.corridor Q'.auxiliary Q'.support r (τ p) =
        (ryo.StableCorridors.corridor Q.auxiliary Q.support r p).image σ := by
    intro p hp
    have hpW := hleft.1 p hp
    have hpR : p ∈ R := (Finset.mem_filter.mp hp).1
    have hpChoice : highestTargets Q r bin bit p =
        highestTargets Q r bin bit i := (Finset.mem_filter.mp hp).2
    have hτpR : τ p ∈ R' := (hR p hpW).2 hpR
    have hpRight : τ p ∈ fiber R' (highestTargets Q' r bin' bit) j := by
      apply Finset.mem_filter.mpr
      refine ⟨hτpR, ?_⟩
      calc
        highestTargets Q' r bin' bit (τ p) =
            (highestTargets Q r bin bit p).image τ := hchoice p hpW
        _ = (highestTargets Q r bin bit i).image τ := by rw [hpChoice]
        _ = highestTargets Q' r bin' bit (τ i) := (hchoice i hiW).symm
        _ = highestTargets Q' r bin' bit j := hchoiceRight
    have hD : q + Lnew + (r+2)*(L+1) ≤ D := by
      dsimp [D]
      exact Nat.add_le_add_left
        (Nat.mul_le_mul_right (L+1) (by omega : r+2 ≤ 2*r+3))
        (q+Lnew)
    simpa using right_output_fiber_corridor_eq_of_large_outer_domain
      Q Q' live' M' σ τ u R' (highestTargets Q' r bin' bit)
      hphysical' hRactive' hself hself' hdiam hdiam' hdiamM'
      hD V houter hwalkInner j hj hjQ (τ p) hpRight
  refine ⟨?_, hright, ?_, hcorr⟩
  · simpa [D] using hleft.1
  · intro t ht
    have ht' := hleft.2 t (by
      simpa [((indexed_fibers R (highestTargets Q r bin bit)).1 i hi).2.1]
        using ht)
    simpa [D] using ht'

end ryo.Planar.TargetChoice
end Unit194
section Unit195
-- ryo.TargetQViewCard
open Finset SimpleGraph
open scoped Classical
namespace ryo.Planar.TargetChoice
open ryo.Planar.BagState

/-- A view on the entire left q-domain gives a two-sided q-domain bijection
    once the two finite domains are known to have equal cardinality. -/
theorem PhysicalViewOn.output_q_domain_eq_of_card
    {n q : ℕ} {G G' : SimpleGraph (Fin n)}
    {M : State G} {M' : State G'}
    {σ υ : Equiv.Perm (Fin n)} {u : Fin n}
    (V : PhysicalViewOn M M' σ υ (supportRootDomain M q u))
    (hwalk : ∀ w, ryo.StableTargets.within G q u w ↔
      ryo.StableTargets.within G' q (σ u) (σ w))
    (hcard : (supportRootDomain M q u).card =
      (supportRootDomain M' q (σ u)).card) :
    ∀ x, υ x ∈ supportRootDomain M' q (σ u) ↔
      x ∈ supportRootDomain M q u := by
  let A := supportRootDomain M q u
  let B := supportRootDomain M' q (σ u)
  have himage : A.image υ ⊆ B := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨hxActive, w, hw, hwNear⟩ :=
      (mem_supportRootDomain_iff M q u x).1 hx
    exact (mem_supportRootDomain_iff M' q (σ u) (υ x)).2
      ⟨(V.active x hx).2 hxActive, σ w,
       by rw [V.support x hx]; exact Finset.mem_image.mpr ⟨w, hw, rfl⟩,
       (hwalk w).1 hwNear⟩
  have hcardImage : (A.image υ).card = B.card := by
    rw [Finset.card_image_iff.mpr (fun _ _ _ _ h => υ.injective h)]
    exact hcard
  have heq : A.image υ = B := Finset.eq_of_subset_of_card_le himage
    (by omega)
  intro x
  change υ x ∈ B ↔ x ∈ A
  rw [← heq]
  simp

end ryo.Planar.TargetChoice
end Unit195
section Unit196
-- ryo.TargetFrozenLiveQView
open Finset SimpleGraph
open scoped Classical
namespace ryo.Planar.TargetChoice
open ryo.Planar.BagState
open ryo.Planar.ChoiceFamily

theorem sixth_frozen_live_normalized_q_output_view
    {n q r L Lnew : ℕ} {G G' : SimpleGraph (Fin n)}
    (Q live M : State G) (Q' live' M' : State G')
    (σ τ : Equiv.Perm (Fin n)) (u : Fin n)
    (bin bin' : Fin n → ℕ) (bit : ℕ → Bool)
    (R R' : Finset (Fin n))
    (hphysical : SixthPhysicalOutput live M R (highestTargets Q r bin bit)
      (fun x => (insert x (others R (highestTargets Q r bin bit) x)).biUnion
        (ryo.StableCorridors.corridor Q.auxiliary Q.support r)))
    (hphysical' : SixthPhysicalOutput live' M' R' (highestTargets Q' r bin' bit)
      (fun x => (insert x (others R' (highestTargets Q' r bin' bit) x)).biUnion
        (ryo.StableCorridors.corridor Q'.auxiliary Q'.support r)))
    (hmass : ∀ i ∈ indices R (highestTargets Q r bin bit),
      M.mass i = live.mass i + ∑ p ∈ others R (highestTargets Q r bin bit) i, live.mass p)
    (hmass' : ∀ j ∈ indices R' (highestTargets Q' r bin' bit),
      M'.mass j = live'.mass j + ∑ p ∈ others R' (highestTargets Q' r bin' bit) j, live'.mass p)
    (hLive : live.active ⊆ Q.active) (hLive' : live'.active ⊆ Q'.active)
    (hsupport : live.support = Q.support)
    (hsupport' : live'.support = Q'.support)
    (hRactive : R ⊆ Q.active) (hRactive' : R' ⊆ Q'.active)
    (hRnonempty : ∀ x ∈ R, (highestTargets Q r bin bit x).Nonempty)
    (hRnonempty' : ∀ x ∈ R', (highestTargets Q' r bin' bit x).Nonempty)
    (hself : SelfSupported Q) (hself' : SelfSupported Q')
    (hdiam : ∀ z ∈ Q.active,
      ∀ a b : (Q.support z : Set (Fin n)),
      ∃ path : (G.induce (Q.support z : Set (Fin n))).Walk a b,
        path.length ≤ L)
    (hdiam' : ∀ z ∈ Q'.active,
      ∀ a b : (Q'.support z : Set (Fin n)),
      ∃ path : (G'.induce (Q'.support z : Set (Fin n))).Walk a b,
        path.length ≤ L)
    (hdiamM : ∀ j ∈ M.active,
      ∀ a b : (M.support j : Set (Fin n)),
      ∃ path : (G.induce (M.support j : Set (Fin n))).Walk a b,
        path.length ≤ Lnew)
    (hdiamM' : ∀ j ∈ M'.active,
      ∀ a b : (M'.support j : Set (Fin n)),
      ∃ path : (G'.induce (M'.support j : Set (Fin n))).Walk a b,
        path.length ≤ Lnew)
    (VQ : PhysicalViewOn Q Q' σ τ
      (supportRootDomain Q (q + Lnew + (2*r+3)*(L+1)) u))
    (Vlive : PhysicalViewOn live live' σ τ
      (supportRootDomain Q (q + Lnew + (2*r+3)*(L+1)) u))
    (hLiveDecision : ∀ p ∈ supportRootDomain Q
        (q + Lnew + (2*r+3)*(L+1)) u,
      τ p ∈ live'.active ↔ p ∈ live.active)
    (houter : ∀ x, τ x ∈ supportRootDomain Q'
        (q + Lnew + (2*r+3)*(L+1)) (σ u) ↔
      x ∈ supportRootDomain Q (q + Lnew + (2*r+3)*(L+1)) u)
    (hwalkInner : ∀ w,
      ryo.StableTargets.within G (q + Lnew) u w ↔
      ryo.StableTargets.within G' (q + Lnew) (σ u) (σ w))
    (hwalkq : ∀ w,
      ryo.StableTargets.within G q u w ↔
      ryo.StableTargets.within G' q (σ u) (σ w))
    (hR : ∀ p ∈ supportRootDomain Q
        (q + Lnew + (2*r+3)*(L+1)) u,
      τ p ∈ R' ↔ p ∈ R)
    (hchoice : ∀ p ∈ supportRootDomain Q
        (q + Lnew + (2*r+3)*(L+1)) u,
      highestTargets Q' r bin' bit (τ p) =
        (highestTargets Q r bin bit p).image τ)
    (hmassStable : ∀ b ∈ live.active \ R, M.mass b = live.mass b)
    (hmassStable' : ∀ b ∈ live'.active \ R', M'.mass b = live'.mass b)
    (hH : M.H = live.H) (hH' : M'.H = live'.H)
    (k : ℕ)
    (hmark : ∀ x y, M.marked.Adj x y ↔
      (quotient M.H M.active M.bag).Adj x y ∧
        M.mass x ≤ M.mass y * 2 ^ k ∧
        M.mass y ≤ M.mass x * 2 ^ k)
    (hmark' : ∀ x y, M'.marked.Adj x y ↔
      (quotient M'.H M'.active M'.bag).Adj x y ∧
        M'.mass x ≤ M'.mass y * 2 ^ k ∧
        M'.mass y ≤ M'.mass x * 2 ^ k) :
    ∃ υ : Equiv.Perm (Fin n),
      PhysicalViewOn M M' σ υ (supportRootDomain M q u) ∧
      ∀ x, υ x ∈ supportRootDomain M' q (σ u) ↔
        x ∈ supportRootDomain M q u := by
  let D := q + Lnew + (2*r+3)*(L+1)
  let W := supportRootDomain Q D u
  let A := supportRootDomain M q u
  let B := supportRootDomain M' q (σ u)
  have hAW : A ⊆ W := by
    intro x hx
    have h := sixthPhysicalOutput_output_domain_subset_old_domain
      Q live M R (highestTargets Q r bin bit) hphysical hsupport
      hLive hRactive hself hdiamM u x hx
    exact supportRootDomain_mono Q u x (by omega : q + Lnew ≤ D) h
  have hBOld : ∀ y ∈ B, τ.symm y ∈ W := by
    intro y hy
    have h := sixthPhysicalOutput_output_domain_subset_old_domain
      Q' live' M' R' (highestTargets Q' r bin' bit) hphysical' hsupport'
      hLive' hRactive' hself' hdiamM' (σ u) y hy
    exact (houter (τ.symm y)).1 (by
      simpa using supportRootDomain_mono Q' (σ u) y
        (by omega : q + Lnew ≤ D) h)
  have hASplit : A ⊆ indices R (highestTargets Q r bin bit) ∪
      (live.active \ R) := by
    intro x hx
    have hxA := (mem_supportRootDomain_iff M q u x).1 hx |>.1
    rw [hphysical.1] at hxA
    exact hxA
  have hrightMatch : ∀ i ∈ A, i ∈ indices R (highestTargets Q r bin bit) →
      ∃ j ∈ indices R' (highestTargets Q' r bin' bit),
        j ∈ B ∧
        rep R' (highestTargets Q' r bin' bit) (τ i) = j := by
    intro i hiA hiI
    obtain ⟨j, hjI, hjB, hmatch, _⟩ :=
      left_q_merged_output_matched_frozen_live
        Q live M Q' live' M' σ τ u bin bin' bit R R' hphysical hphysical'
        hmass hmass' hRactive hRactive' hRnonempty' hself hself'
        hdiam hdiam' hdiamM VQ Vlive houter hwalkInner hwalkq hR hchoice
        i hiI hiA
    have heq := reverse_matched_index_eq_canonical R R'
      (highestTargets Q r bin bit) (highestTargets Q' r bin' bit)
      τ W hR hchoice i j hiI (hAW hiA) hjI (hBOld j hjB) hmatch
    exact ⟨j, hjI, hjB, heq⟩
  have hclosure : ∀ i ∈ A, i ∈ indices R (highestTargets Q r bin bit) →
      (∀ p ∈ fiber R (highestTargets Q r bin bit) i, p ∈ W) ∧
      (∀ p' ∈ fiber R' (highestTargets Q' r bin' bit) (τ i), τ.symm p' ∈ W) ∧
      (∀ t ∈ highestTargets Q r bin bit i, t ∈ W) ∧
      (∀ p ∈ fiber R (highestTargets Q r bin bit) i,
        ryo.StableCorridors.corridor Q'.auxiliary Q'.support r (τ p) =
          (ryo.StableCorridors.corridor Q.auxiliary Q.support r p).image σ) := by
    intro i hiA hiI
    obtain ⟨j, hjI, hjB, hmatch⟩ := hrightMatch i hiA hiI
    exact sixth_frozen_live_q_merged_output_closures Q live M Q' live' M' σ τ u bin bin' bit R R'
      hphysical hphysical' hRactive hRactive' hRnonempty hself hself'
      hdiam hdiam' hdiamM hdiamM' VQ houter hwalkInner hR hchoice
      i hiI hiA j hjI hjB hmatch
  obtain ⟨υ, Vout⟩ := sixthPhysicalView_mixed_normalized
    Vlive R R' (highestTargets Q r bin bit) (highestTargets Q' r bin' bit)
    (ryo.StableCorridors.corridor Q.auxiliary Q.support r)
    (ryo.StableCorridors.corridor Q'.auxiliary Q'.support r)
    hphysical hphysical' hmass hmass' hmassStable hmassStable'
    hH hH' k hmark hmark' hASplit hAW hR hchoice
    (fun i hiA hiI => (hclosure i hiA hiI).1)
    (fun i hiA hiI => (hclosure i hiA hiI).2.1)
    (fun i hiA hiI => (hclosure i hiA hiI).2.2.1)
    (fun i hiA hiI => (hclosure i hiA hiI).2.2.2)
  obtain ⟨υ₀, hdom₀⟩ := sixth_frozen_live_two_sided_q_output_domain
    Q live M Q' live' M' σ τ u bin bin' bit R R' hphysical hphysical'
    hmass hmass' hLive hLive' hsupport hsupport'
    hRactive hRactive' hRnonempty hRnonempty'
    hself hself' hdiam hdiam' hdiamM hdiamM' VQ Vlive hLiveDecision houter
    hwalkInner hwalkq hR hchoice
  have hcard : A.card = B.card := by
    have heq : A.image υ₀ = B := by
      ext y
      simp only [Finset.mem_image]
      constructor
      · rintro ⟨x, hx, rfl⟩
        exact (hdom₀ x).2 hx
      · intro hy
        refine ⟨υ₀.symm y, ?_, by simp⟩
        exact (hdom₀ (υ₀.symm y)).1 (by simpa using hy)
    rw [← heq, Finset.card_image_iff.mpr
      (fun _ _ _ _ h => υ₀.injective h)]
  exact ⟨υ, Vout,
    Vout.output_q_domain_eq_of_card hwalkq hcard⟩

end ryo.Planar.TargetChoice
end Unit196
section Unit197
-- ryo.TargetOneSixthLocalView
set_option maxHeartbeats 800000

open Finset SimpleGraph
open scoped Classical
namespace ryo.Planar.TargetChoice
open ryo.Planar.BagState
open ryo.Planar.ChoiceFamily

/-- The actual sixth-stage live state and retained source set. -/
noncomputable def ActualSelection
    {n : ℕ} {G : SimpleGraph (Fin n)}
    (Q live : State G) (bin : Fin n → ℕ) (bit : ℕ → Bool)
    (R : Finset (Fin n)) (ρ : ℝ) (F i J k B : ℕ) : Prop :=
  let P := Q.discard ((Finset.range (ryo.Planar.ExceptionalActualCenters.scaleCount Q)).biUnion
    (ryo.Planar.ExceptionalActualCenters.centers Q (5^J) (2^k) B))
  let Z := P.discard (ryo.Planar.ExceptionalActualCenters.unstableCenters Q P i)
  let R₀ := eligibleZeroSources Q Z (5^i) bin bit
  let small := smallSources Q R₀ (highestTargets Q (5^i) bin bit) ρ F
  live = Z.discard small ∧ R = R₀ \ small

end ryo.Planar.TargetChoice
end Unit197
section Unit198
-- ryo.TargetOneSixthLocalViewTwoK
set_option maxHeartbeats 800000

open Finset SimpleGraph
open scoped Classical
namespace ryo.Planar.TargetChoice
open ryo.Planar.BagState
open ryo.Planar.ChoiceFamily

theorem actual_one_sixth_normalized_q_output_view_two_k
    {n q i J B F L Lnew : ℕ} {G G' : SimpleGraph (Fin n)}
    (Q live M : State G) (Q' live' M' : State G')
    (σ τ : Equiv.Perm (Fin n)) (u : Fin n)
    (bin bin' : Fin n → ℕ) (bit : ℕ → Bool)
    (kGap kMark : ℕ)
    (R R' : Finset (Fin n))
    (ρ : ℝ)
    (hactual : ActualSelection Q live bin bit R ρ F i J kGap B)
    (hactual' : ActualSelection Q' live' bin' bit R' ρ F i J kGap B)
    (hphysical : SixthPhysicalOutput live M R (highestTargets Q (5^i) bin bit)
      (fun x => (insert x (others R (highestTargets Q (5^i) bin bit) x)).biUnion
        (ryo.StableCorridors.corridor Q.auxiliary Q.support (5^i))))
    (hphysical' : SixthPhysicalOutput live' M' R' (highestTargets Q' (5^i) bin' bit)
      (fun x => (insert x (others R' (highestTargets Q' (5^i) bin' bit) x)).biUnion
        (ryo.StableCorridors.corridor Q'.auxiliary Q'.support (5^i))))
    (hmass : ∀ j ∈ indices R (highestTargets Q (5^i) bin bit),
      M.mass j = live.mass j + ∑ p ∈ others R (highestTargets Q (5^i) bin bit) j, live.mass p)
    (hmass' : ∀ j ∈ indices R' (highestTargets Q' (5^i) bin' bit),
      M'.mass j = live'.mass j + ∑ p ∈ others R' (highestTargets Q' (5^i) bin' bit) j, live'.mass p)
    (hRactive : R ⊆ Q.active) (hRactive' : R' ⊆ Q'.active)
    (hRnonempty : ∀ x ∈ R, (highestTargets Q (5^i) bin bit x).Nonempty)
    (hRnonempty' : ∀ x ∈ R', (highestTargets Q' (5^i) bin' bit x).Nonempty)
    (hself : SelfSupported Q) (hself' : SelfSupported Q')
    (hdiam : ∀ z ∈ Q.active,
      ∀ a b : (Q.support z : Set (Fin n)),
      ∃ path : (G.induce (Q.support z : Set (Fin n))).Walk a b,
        path.length ≤ L)
    (hdiam' : ∀ z ∈ Q'.active,
      ∀ a b : (Q'.support z : Set (Fin n)),
      ∃ path : (G'.induce (Q'.support z : Set (Fin n))).Walk a b,
        path.length ≤ L)
    (hdiamM : ∀ j ∈ M.active,
      ∀ a b : (M.support j : Set (Fin n)),
      ∃ path : (G.induce (M.support j : Set (Fin n))).Walk a b,
        path.length ≤ Lnew)
    (hdiamM' : ∀ j ∈ M'.active,
      ∀ a b : (M'.support j : Set (Fin n)),
      ∃ path : (G'.induce (M'.support j : Set (Fin n))).Walk a b,
        path.length ≤ Lnew)
    (Vbig : PhysicalViewOn Q Q' σ τ
      (supportRootDomain Q
        (q + Lnew + (2*(5^i)+3)*(L+1) +
          (5^J+2*(5^i)+5)*(L+1)) u))
    (houterBig : ∀ x, τ x ∈ supportRootDomain Q'
        (q + Lnew + (2*(5^i)+3)*(L+1) +
          (5^J+2*(5^i)+5)*(L+1)) (σ u) ↔
      x ∈ supportRootDomain Q
        (q + Lnew + (2*(5^i)+3)*(L+1) +
          (5^J+2*(5^i)+5)*(L+1)) u)
    (hwalkD1 : ∀ w,
      ryo.StableTargets.within G
        (q + Lnew + (2*(5^i)+3)*(L+1)) u w ↔
      ryo.StableTargets.within G'
        (q + Lnew + (2*(5^i)+3)*(L+1)) (σ u) (σ w))
    (hwalkDec : ∀ w,
      ryo.StableTargets.within G
        (q + Lnew + (2*(5^i)+3)*(L+1) +
          (2*(5^i)+3)*(L+1)) u w ↔
      ryo.StableTargets.within G'
        (q + Lnew + (2*(5^i)+3)*(L+1) +
          (2*(5^i)+3)*(L+1)) (σ u) (σ w))
    (hbin : ∀ t ∈ supportRootDomain Q
        (q + Lnew + (2*(5^i)+3)*(L+1) +
          (5^J+2*(5^i)+5)*(L+1)) u,
      bin' (τ t) = bin t)
    (hi : i < J)
    (hwalkInner : ∀ w,
      ryo.StableTargets.within G (q + Lnew) u w ↔
      ryo.StableTargets.within G' (q + Lnew) (σ u) (σ w))
    (hwalkq : ∀ w,
      ryo.StableTargets.within G q u w ↔
      ryo.StableTargets.within G' q (σ u) (σ w))
    (hmassStable : ∀ b ∈ live.active \ R, M.mass b = live.mass b)
    (hmassStable' : ∀ b ∈ live'.active \ R', M'.mass b = live'.mass b)
    (hH : M.H = live.H) (hH' : M'.H = live'.H)
    (hmark : ∀ x y, M.marked.Adj x y ↔
      (quotient M.H M.active M.bag).Adj x y ∧
        M.mass x ≤ M.mass y * 2 ^ kMark ∧
        M.mass y ≤ M.mass x * 2 ^ kMark)
    (hmark' : ∀ x y, M'.marked.Adj x y ↔
      (quotient M'.H M'.active M'.bag).Adj x y ∧
        M'.mass x ≤ M'.mass y * 2 ^ kMark ∧
        M'.mass y ≤ M'.mass x * 2 ^ kMark) :
    ∃ υ : Equiv.Perm (Fin n),
      PhysicalViewOn M M' σ υ (supportRootDomain M q u) ∧
      ∀ x, υ x ∈ supportRootDomain M' q (σ u) ↔
        x ∈ supportRootDomain M q u := by
  let r := 5^i
  let D1 := q + Lnew + (2*r+3)*(L+1)
  let D2 := D1 + (5^J+2*r+5)*(L+1)
  let E := (Finset.range (ryo.Planar.ExceptionalActualCenters.scaleCount Q)).biUnion
    (ryo.Planar.ExceptionalActualCenters.centers Q (5^J) (2^kGap) B)
  let E' := (Finset.range (ryo.Planar.ExceptionalActualCenters.scaleCount Q')).biUnion
    (ryo.Planar.ExceptionalActualCenters.centers Q' (5^J) (2^kGap) B)
  let P := Q.discard E
  let P' := Q'.discard E'
  let U := ryo.Planar.ExceptionalActualCenters.unstableCenters Q P i
  let U' := ryo.Planar.ExceptionalActualCenters.unstableCenters Q' P' i
  let Z := P.discard U
  let Z' := P'.discard U'
  let R₀ := eligibleZeroSources Q Z r bin bit
  let R₀' := eligibleZeroSources Q' Z' r bin' bit
  let small := smallSources Q R₀ (highestTargets Q r bin bit) ρ F
  let small' := smallSources Q' R₀' (highestTargets Q' r bin' bit) ρ F
  have hact : live = Z.discard small ∧ R = R₀ \ small := by
    simpa [ActualSelection, r, E, P, U, Z, R₀, small] using hactual
  have hact' : live' = Z'.discard small' ∧ R' = R₀' \ small' := by
    simpa [ActualSelection, r, E', P', U', Z', R₀', small'] using hactual'
  have hRestr : StateRestriction Q live := by
    rw [hact.1]
    exact StateRestriction.discard_three Q E U small
  have hRestr' : StateRestriction Q' live' := by
    rw [hact'.1]
    exact StateRestriction.discard_three Q' E' U' small'
  have hD1 : D1 ≤ D2 := Nat.le_add_right D1 _
  have hDJ : D1 + (2*r+3)*(L+1) + (5^J+2)*(L+1) ≤ D2 := by
    dsimp [D1, D2, r]
    exact le_of_eq (by ring)
  have hDF : D1 + (2*r+3)*(L+1) ≤ D2 := by
    exact le_trans (Nat.le_add_right _ _) hDJ
  have hpow0 : 5^i ≤ 5^J :=
    pow_le_pow_right₀ (by omega) (Nat.le_of_lt hi)
  have hpow1 : 5^(i+1) ≤ 5^J :=
    pow_le_pow_right₀ (by omega) (by omega)
  have hD0 : D1 + (2*r+3)*(L+1) + (5^i+2)*(L+1) ≤ D2 := by
    have hmul := Nat.mul_le_mul_right (L+1) (by omega : 5^i+2 ≤ 5^J+2)
    exact le_trans (Nat.add_le_add_left hmul _) hDJ
  have hDNext : D1 + (2*r+3)*(L+1) + (5^(i+1)+2)*(L+1) ≤ D2 := by
    have hmul := Nat.mul_le_mul_right (L+1)
      (by omega : 5^(i+1)+2 ≤ 5^J+2)
    exact le_trans (Nat.add_le_add_left hmul _) hDJ
  have hdom1 : ∀ x, τ x ∈ supportRootDomain Q' D1 (σ u) ↔
      x ∈ supportRootDomain Q D1 u :=
    Vbig.inner_domain_transport_of_outer u hD1 houterBig hwalkD1
  have V1 : PhysicalViewOn Q Q' σ τ (supportRootDomain Q D1 u) := by
    have hsub : supportRootDomain Q D1 u ⊆ supportRootDomain Q D2 u := by
      intro x hx
      exact supportRootDomain_mono Q u x hD1 hx
    exact ⟨fun x hx => Vbig.active x (hsub hx),
      fun x hx => Vbig.bag x (hsub hx),
      fun x hx => Vbig.support x (hsub hx),
      fun x hx y hy => Vbig.marked x (hsub hx) y (hsub hy),
      fun x hx y hy a ha b hb => Vbig.surviving x (hsub hx) y (hsub hy) a ha b hb,
      fun x hx => Vbig.mass x (hsub hx)⟩
  have hdec : ∀ x ∈ supportRootDomain Q D1 u,
      (τ x ∈ R' ↔ x ∈ R) ∧
      (τ x ∈ live'.active ↔ x ∈ live.active) ∧
      highestTargets Q' r bin' bit (τ x) =
        (highestTargets Q r bin bit x).image τ := by
    intro x hx
    have h := PhysicalViewOn.actual_live_R_choice_local_at
      (i := i) (J := J) (k := kGap) (B := B) (F := F) (L := L)
      u x Vbig houterBig hself hself' hdiam hdiam' hx
      hDF hDJ hD0 hDNext hwalkD1 hwalkDec bin bin' bit hbin ρ
    change (τ x ∈ R₀' \ small' ↔ x ∈ R₀ \ small) ∧
      (τ x ∈ (Z'.discard small').active ↔ x ∈ (Z.discard small).active) ∧
      highestTargets Q' r bin' bit (τ x) =
        (highestTargets Q r bin bit x).image τ at h
    simpa only [hact.1, hact.2, hact'.1, hact'.2] using h
  have hLiveDecision : ∀ x ∈ supportRootDomain Q D1 u,
      τ x ∈ live'.active ↔ x ∈ live.active :=
    fun x hx => (hdec x hx).2.1
  have Vlive : PhysicalViewOn live live' σ τ (supportRootDomain Q D1 u) :=
    V1.restriction (fun x hx => (mem_supportRootDomain_iff Q D1 u x).1 hx |>.1)
      hRestr hRestr' hLiveDecision
  exact sixth_frozen_live_normalized_q_output_view
    Q live M Q' live' M' σ τ u bin bin' bit R R'
    hphysical hphysical' hmass hmass'
    hRestr.active_subset hRestr'.active_subset
    hRestr.support hRestr'.support
    hRactive hRactive' hRnonempty hRnonempty'
    hself hself' hdiam hdiam' hdiamM hdiamM'
    V1 Vlive hLiveDecision hdom1 hwalkInner hwalkq
    (fun x hx => (hdec x hx).1)
    (fun x hx => (hdec x hx).2.2)
    hmassStable hmassStable' hH hH' kMark hmark hmark'

end ryo.Planar.TargetChoice
end Unit198
section Unit204
-- ryo.TargetAmbientBits
open Finset SimpleGraph
open scoped Classical
namespace ryo.Planar.TargetChoice
open ryo.Planar.BagState

/-- All bit queries at realized bins agree with the ambient public mask. -/
theorem finiteBinBits_restrict {U V : Finset ℕ} (hUV : U ⊆ V)
    (bits : Finset {b : ℕ // b ∈ V}) {b : ℕ} (hb : b ∈ U) :
    finiteBinBits U (restrictBinMask U V hUV bits) b =
      finiteBinBits V bits b := by
  classical
  simp [finiteBinBits, restrictBinMask, hb, hUV hb]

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

end ryo.Planar.TargetChoice
end Unit205
section Unit244
-- ryo.TargetPublicBitNormalization
open Finset SimpleGraph
open scoped Classical
namespace ryo.Planar.TargetChoice
open ryo.Planar.BagState
open ryo.Planar.ChoiceFamily

/-- Sixth-stage choices depend only on bit values at realized vertex bins. -/
theorem candidates_congr_realized_bits
    {n : ℕ} {G : SimpleGraph (Fin n)}
    (Q : State G) (r : ℕ) (bin : Fin n → ℕ)
    (bit bit' : ℕ → Bool)
    (hbit : ∀ z : Fin n, bit (bin z) = bit' (bin z))
    (x : Fin n) :
    candidates Q r bin bit x = candidates Q r bin bit' x := by
  ext z
  simp only [candidates, Finset.mem_filter, Finset.mem_univ, true_and]
  rw [hbit z]

theorem highestTargets_congr_realized_bits
    {n : ℕ} {G : SimpleGraph (Fin n)}
    (Q : State G) (r : ℕ) (bin : Fin n → ℕ)
    (bit bit' : ℕ → Bool)
    (hbit : ∀ z : Fin n, bit (bin z) = bit' (bin z)) :
    highestTargets Q r bin bit = highestTargets Q r bin bit' := by
  funext x
  unfold highestTargets
  simp only [candidates_congr_realized_bits Q r bin bit bit' hbit x]

theorem eligibleZeroSources_congr_realized_bits
    {n : ℕ} {G : SimpleGraph (Fin n)}
    (Q Z : State G) (r : ℕ) (bin : Fin n → ℕ)
    (bit bit' : ℕ → Bool)
    (hbit : ∀ z : Fin n, bit (bin z) = bit' (bin z)) :
    eligibleZeroSources Q Z r bin bit =
      eligibleZeroSources Q Z r bin bit' := by
  ext x
  simp only [eligibleZeroSources, Finset.mem_filter]
  rw [hbit x, candidates_congr_realized_bits Q r bin bit bit' hbit x]

/-- The state-specific restricted mask and the public ambient mask give
    identical answers at every bin queried by this graph. -/
theorem restricted_joint_bit_eq_ambient_on_bins
    {n N m : ℕ} {G : SimpleGraph (Fin n)}
    (S : State G) (T : Fin N → ℕ)
    (hU : ∀ (i : Fin N) (s : Fin (T i)),
      Finset.univ.image (fun z : Fin n =>
        (Nat.log2 (S.mass z) + s.val) / T i) ⊆ Finset.range m)
    (i : Fin N) (s : Fin (T i)) (bits : Finset (Fin m))
    (z : Fin n) :
    let bin : Fin n → ℕ := fun z => (Nat.log2 (S.mass z) + s.val) / T i
    let U := Finset.univ.image bin
    finiteBinBits U
      (restrictBinMask U (Finset.range m) (hU i s)
        (finRangeMaskEquiv m bits)) (bin z) =
      finiteBinBits (Finset.range m) (finRangeMaskEquiv m bits) (bin z) := by
  dsimp
  exact finiteBinBits_restrict (hU i s) (finRangeMaskEquiv m bits)
    (Finset.mem_image.mpr ⟨z, Finset.mem_univ _, rfl⟩)

end ryo.Planar.TargetChoice
end Unit244
section Unit246
-- ryo.TargetPhysicalUniform
open Finset SimpleGraph
open scoped Classical BigOperators
namespace ryo.Planar.TargetChoice
open ryo.Planar.BagState
open ryo.Planar.ExceptionalActualCenters
open ryo.Planar.ChoiceFamily

/-- Exact physical bags recover the grouped and retained mass equations
for the same output state. -/
theorem sixthPhysicalOutput_mass_equations
    {n : ℕ} {G : SimpleGraph (Fin n)}
    (live M : State G) (R : Finset (Fin n))
    (choice : Fin n → Finset (Fin n))
    (src : Fin n → Finset (Fin n))
    (hR : R ⊆ live.active)
    (h : SixthPhysicalOutput live M R choice src) :
    (∀ x ∈ indices R choice,
      M.mass x = live.mass x +
        ∑ y ∈ others R choice x, live.mass y) ∧
    (∀ b ∈ live.active \ R, M.mass b = live.mass b) := by
  classical
  let I := indices R choice
  let U := others R choice
  constructor
  · intro x hx
    have hxR : x ∈ R := (indexed_fibers R choice).1 x hx |>.1
    have hxlive : x ∈ live.active := hR hxR
    have hxnot : x ∉ U x := (indexed_fibers R choice).1 x hx |>.2.2
    have hU : U x ⊆ live.active := by
      intro y hy
      exact hR ((indexed_fibers R choice).2.1 x hx y
        (Finset.mem_insert_of_mem hy)).1
    have hdisj : Disjoint (live.bag x) ((U x).biUnion live.bag) := by
      apply Finset.disjoint_left.mpr
      intro v hv hvU
      obtain ⟨y, hy, hvy⟩ := Finset.mem_biUnion.mp hvU
      exact hxnot ((live.bag_unique hxlive (hU hy) hv hvy) ▸ hy)
    have hpair : (↑(U x) : Set (Fin n)).PairwiseDisjoint live.bag := by
      intro a ha b hb hab
      exact live.disjoint a (hU ha) b (hU hb) hab
    have hbag := (h.2.1 x hx).2
    unfold State.mass
    rw [hbag, Finset.sum_union hdisj, Finset.sum_biUnion hpair]
  · intro b hb
    exact congrArg (fun bag : Finset (Fin n) =>
      bag.sum (fun v => 1 + G.degree v)) ((h.2.2.1 b hb).2)

end ryo.Planar.TargetChoice
end Unit246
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

end ryo.Planar.BagState
end Unit255
section Unit261
-- ryo.TargetPublicBitPhysicalWitness
set_option maxHeartbeats 800000

open Finset SimpleGraph
open scoped Classical
namespace ryo.Planar.TargetChoice
open ryo.Planar.BagState
open ryo.Planar.ChoiceFamily
open ryo.Planar.ExceptionalActualCenters

/-- Every retained actual source is active in the frozen state and live
    state, and has a nonempty highest target set. -/
theorem retained_actual_sources_ready
    {n r F : ℕ} {G : SimpleGraph (Fin n)}
    (Q Z : State G) (bin : Fin n → ℕ) (bit : ℕ → Bool)
    (ρ : ℝ) (hZ : Z.active ⊆ Q.active) :
    let R₀ := eligibleZeroSources Q Z r bin bit
    let choice := highestTargets Q r bin bit
    let small := smallSources Q R₀ choice ρ F
    let R := R₀ \ small
    let live := Z.discard small
    R ⊆ Q.active ∧ R ⊆ live.active ∧
      (∀ x ∈ R, (choice x).Nonempty) := by
  dsimp only
  let R₀ := eligibleZeroSources Q Z r bin bit
  let choice := highestTargets Q r bin bit
  let small := smallSources Q R₀ choice ρ F
  constructor
  · intro x hx
    exact hZ (Finset.mem_filter.mp (Finset.mem_sdiff.mp hx).1).1
  constructor
  · intro x hx
    change x ∈ Z.active \ small
    exact Finset.mem_sdiff.mpr
      ⟨(Finset.mem_filter.mp (Finset.mem_sdiff.mp hx).1).1,
        (Finset.mem_sdiff.mp hx).2⟩
  · intro x hx
    exact (highestTargets_spec Q r bin bit x).2
      (Finset.mem_filter.mp (Finset.mem_sdiff.mp hx).1).2.2

/-- Normalize one seed's exact physical witness to the common ambient mask. -/
theorem jointSixthPhysicalInvariant_public_bit_physical
    {n N J m : ℕ} (g : AtlasA.Graph n)
    (S : State (ryo.PlaneDrawingBridge.graph g))
    (τ ρ : ℝ) (D : ℕ) (k B T : Fin N → ℕ)
    (hU : ∀ (i : Fin N) (s : Fin (T i)),
      Finset.univ.image (fun z : Fin n =>
        (Nat.log2 (S.mass z) + s.val) / T i) ⊆ Finset.range m)
    (K t kp : (i : Fin N) → Fin J → ℕ)
    (i : Fin N) (s : Fin (T i)) (j : Fin J) (bits : Finset (Fin m))
    (M : State (ryo.PlaneDrawingBridge.graph g))
    (hInv : jointSixthPhysicalInvariant g S τ ρ D k B T hU K t kp
      i s j bits M) :
    let Q := S.preRound τ (k i) (B i) (T i) s
    let P := Q.discard ((Finset.range (scaleCount Q)).biUnion
      (centers Q (5^J) (2^k i) (B i)))
    let Z := P.discard (unstableCenters Q P j.val)
    let bin : Fin n → ℕ := fun z => (Nat.log2 (S.mass z) + s.val) / T i
    let bit := finiteBinBits (Finset.range m) (finRangeMaskEquiv m bits)
    let R₀ := eligibleZeroSources Q Z (5^j.val) bin bit
    let choice := highestTargets Q (5^j.val) bin bit
    let F := 2 ^ (2 * (3 * 2 ^ (2 * (D + 1)) * (3 * (D + 1))) +
      (3 * (D + 1)) * (D + 1))
    let small := smallSources Q R₀ choice ρ F
    let R := R₀ \ small
    let live := Z.discard small
    SixthPhysicalOutput live M R choice
      (fun x => (insert x (others R choice x)).biUnion
        (ryo.StableCorridors.corridor Q.auxiliary Q.support (5^j.val))) := by
  classical
  dsimp only
  let Q := S.preRound τ (k i) (B i) (T i) s
  let P := Q.discard ((Finset.range (scaleCount Q)).biUnion
    (centers Q (5^J) (2^k i) (B i)))
  let Z := P.discard (unstableCenters Q P j.val)
  let bin : Fin n → ℕ := fun z => (Nat.log2 (S.mass z) + s.val) / T i
  let U := Finset.univ.image bin
  let bit₀ := finiteBinBits U
    (restrictBinMask U (Finset.range m) (hU i s) (finRangeMaskEquiv m bits))
  let bit := finiteBinBits (Finset.range m) (finRangeMaskEquiv m bits)
  have hb : ∀ z : Fin n, bit₀ (bin z) = bit (bin z) := by
    intro z
    exact restricted_joint_bit_eq_ambient_on_bins S T hU i s bits z
  have hR0 : eligibleZeroSources Q Z (5^j.val) bin bit₀ =
      eligibleZeroSources Q Z (5^j.val) bin bit :=
    eligibleZeroSources_congr_realized_bits Q Z (5^j.val) bin bit₀ bit hb
  have hchoice : highestTargets Q (5^j.val) bin bit₀ =
      highestTargets Q (5^j.val) bin bit :=
    congrArg (fun f : Fin n → Finset (Fin n) => f)
      (highestTargets_congr_realized_bits Q (5^j.val) bin bit₀ bit hb)
  have hp := hInv.2.1
  change SixthPhysicalOutput
    (Z.discard (smallSources Q (eligibleZeroSources Q Z (5^j.val) bin bit₀)
      (highestTargets Q (5^j.val) bin bit₀) ρ
      (2 ^ (2 * (3 * 2 ^ (2 * (D + 1)) * (3 * (D + 1))) +
        (3 * (D + 1)) * (D + 1))))) M
    (eligibleZeroSources Q Z (5^j.val) bin bit₀ \
      smallSources Q (eligibleZeroSources Q Z (5^j.val) bin bit₀)
        (highestTargets Q (5^j.val) bin bit₀) ρ
        (2 ^ (2 * (3 * 2 ^ (2 * (D + 1)) * (3 * (D + 1))) +
          (3 * (D + 1)) * (D + 1))))
    (highestTargets Q (5^j.val) bin bit₀)
    (fun x => (insert x (others
      (eligibleZeroSources Q Z (5^j.val) bin bit₀ \
        smallSources Q (eligibleZeroSources Q Z (5^j.val) bin bit₀)
          (highestTargets Q (5^j.val) bin bit₀) ρ
          (2 ^ (2 * (3 * 2 ^ (2 * (D + 1)) * (3 * (D + 1))) +
            (3 * (D + 1)) * (D + 1))))
      (highestTargets Q (5^j.val) bin bit₀) x)).biUnion
      (ryo.StableCorridors.corridor Q.auxiliary Q.support (5^j.val))) at hp
  simpa only [hR0, hchoice] using hp

/-- The deleted original-edge graph also refers to the ambient-bit live
    state after normalizing the actual public seed. -/
theorem jointSixthPhysicalInvariant_public_bit_H
    {n N J m : ℕ} (g : AtlasA.Graph n)
    (S : State (ryo.PlaneDrawingBridge.graph g))
    (τ ρ : ℝ) (D : ℕ) (k B T : Fin N → ℕ)
    (hU : ∀ (i : Fin N) (s : Fin (T i)),
      Finset.univ.image (fun z : Fin n =>
        (Nat.log2 (S.mass z) + s.val) / T i) ⊆ Finset.range m)
    (K t kp : (i : Fin N) → Fin J → ℕ)
    (i : Fin N) (s : Fin (T i)) (j : Fin J) (bits : Finset (Fin m))
    (M : State (ryo.PlaneDrawingBridge.graph g))
    (hInv : jointSixthPhysicalInvariant g S τ ρ D k B T hU K t kp
      i s j bits M) :
    let Q := S.preRound τ (k i) (B i) (T i) s
    let P := Q.discard ((Finset.range (scaleCount Q)).biUnion
      (centers Q (5^J) (2^k i) (B i)))
    let Z := P.discard (unstableCenters Q P j.val)
    let bin : Fin n → ℕ := fun z => (Nat.log2 (S.mass z) + s.val) / T i
    let bit := finiteBinBits (Finset.range m) (finRangeMaskEquiv m bits)
    let R₀ := eligibleZeroSources Q Z (5^j.val) bin bit
    let choice := highestTargets Q (5^j.val) bin bit
    let F := 2 ^ (2 * (3 * 2 ^ (2 * (D + 1)) * (3 * (D + 1))) +
      (3 * (D + 1)) * (D + 1))
    let small := smallSources Q R₀ choice ρ F
    let live := Z.discard small
    M.H = live.H := by
  classical
  dsimp only
  let Q := S.preRound τ (k i) (B i) (T i) s
  let P := Q.discard ((Finset.range (scaleCount Q)).biUnion
    (centers Q (5^J) (2^k i) (B i)))
  let Z := P.discard (unstableCenters Q P j.val)
  let bin : Fin n → ℕ := fun z => (Nat.log2 (S.mass z) + s.val) / T i
  let U := Finset.univ.image bin
  let bit₀ := finiteBinBits U
    (restrictBinMask U (Finset.range m) (hU i s) (finRangeMaskEquiv m bits))
  let bit := finiteBinBits (Finset.range m) (finRangeMaskEquiv m bits)
  have hb : ∀ z : Fin n, bit₀ (bin z) = bit (bin z) := by
    intro z
    exact restricted_joint_bit_eq_ambient_on_bins S T hU i s bits z
  have hR0 := eligibleZeroSources_congr_realized_bits Q Z (5^j.val) bin bit₀ bit hb
  have hchoice := highestTargets_congr_realized_bits Q (5^j.val) bin bit₀ bit hb
  have hH := hInv.1.1
  change M.H = (Z.discard (smallSources Q
    (eligibleZeroSources Q Z (5^j.val) bin bit₀)
    (highestTargets Q (5^j.val) bin bit₀) ρ
    (2 ^ (2 * (3 * 2 ^ (2 * (D + 1)) * (3 * (D + 1))) +
      (3 * (D + 1)) * (D + 1))))).H at hH
  simpa only [hR0, hchoice] using hH

end ryo.Planar.TargetChoice
end Unit261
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

end ryo.Planar.TargetChoice
end Unit263
section Unit268
-- ryo.TargetIteratedPreRoundView
open Finset SimpleGraph
open scoped Classical
namespace ryo.Planar.TargetChoice
open ryo.Planar.BagState

/-- A single public radius covers every sixth index of a round. -/
theorem sixth_round_outer_radius_le
    (q L Lnew i J : ℕ) (hi : i < J) :
    q + Lnew + (2*(5^i)+3)*(L+1) +
        (5^J+2*(5^i)+5)*(L+1) ≤
      q + Lnew + (5*5^J+8)*(L+1) := by
  have hpow : 5^i ≤ 5^J :=
    pow_le_pow_right₀ (by omega) (Nat.le_of_lt hi)
  have hmul := Nat.mul_le_mul_right (L+1)
    (show 5^J + 4*(5^i) + 8 ≤ 5*5^J+8 by omega)
  calc
    q + Lnew + (2*(5^i)+3)*(L+1) +
        (5^J+2*(5^i)+5)*(L+1) =
      q + Lnew + (5^J+4*(5^i)+8)*(L+1) := by ring
    _ ≤ q + Lnew + (5*5^J+8)*(L+1) := by omega

/-- The physical output view at a rooted radius transfers through the next
    deterministic pre-round at that same radius. -/
theorem PhysicalViewOn.next_preRound_q_view
    {n q : ℕ} {G G' : SimpleGraph (Fin n)}
    {S : State G} {S' : State G'}
    {σ υ : Equiv.Perm (Fin n)} (u : Fin n)
    (V : PhysicalViewOn S S' σ υ (supportRootDomain S q u))
    (hdom : ∀ x, υ x ∈ supportRootDomain S' q (σ u) ↔
      x ∈ supportRootDomain S q u)
    (hwalk : ∀ w, ryo.StableTargets.within G q u w ↔
      ryo.StableTargets.within G' q (σ u) (σ w))
    (threshold : ℝ) (k B T : ℕ) (shift : Fin T) :
    let Q := S.preRound threshold k B T shift
    let Q' := S'.preRound threshold k B T shift
    PhysicalViewOn Q Q' σ υ (supportRootDomain Q q u) ∧
      (∀ x, υ x ∈ supportRootDomain Q' q (σ u) ↔
        x ∈ supportRootDomain Q q u) := by
  dsimp
  have hactive : ∀ x ∈ supportRootDomain S q u, x ∈ S.active := by
    intro x hx
    exact (mem_supportRootDomain_iff S q u x).1 hx |>.1
  have VP := V.preRound hactive threshold k B T shift
  have hsub : supportRootDomain (S.preRound threshold k B T shift) q u ⊆
      supportRootDomain S q u := by
    intro x hx
    exact supportRootDomain_preRound_subset S u threshold k B T shift x hx
  refine ⟨?_, V.preRound_supportRootDomain_transport u hwalk hdom
    threshold k B T shift⟩
  exact ⟨fun x hx => VP.active x (hsub hx),
    fun x hx => VP.bag x (hsub hx),
    fun x hx => VP.support x (hsub hx),
    fun x hx y hy => VP.marked x (hsub hx) y (hsub hy),
    fun x hx y hy a ha b hb =>
      VP.surviving x (hsub hx) y (hsub hy) a ha b hb,
    fun x hx => VP.mass x (hsub hx)⟩

end ryo.Planar.TargetChoice
end Unit268
section Unit270
-- ryo.TargetConcreteSeedLocalView
set_option maxHeartbeats 1200000

open Finset SimpleGraph
open scoped Classical BigOperators
namespace ryo.Planar.TargetChoice
open ryo.Planar.BagState
open ryo.Planar.ChoiceFamily
open ryo.Planar.ExceptionalActualCenters

/-- One actual public seed has a local rooted output view. The two graphs
    use the same ambient bit mask and public parameters, while the physical
    output witnesses and comparison permutation may differ. -/
theorem jointSixthPhysicalInvariant_local_q_view
    {n N J m q L Lnew : ℕ}
    (g g' : AtlasA.Graph n)
    (S : State (ryo.PlaneDrawingBridge.graph g))
    (S' : State (ryo.PlaneDrawingBridge.graph g'))
    (σ τ : Equiv.Perm (Fin n)) (u : Fin n)
    (threshold ρ : ℝ) (D : ℕ) (k B T : Fin N → ℕ)
    (hU : ∀ (i : Fin N) (s : Fin (T i)),
      Finset.univ.image (fun z : Fin n =>
        (Nat.log2 (S.mass z) + s.val) / T i) ⊆ Finset.range m)
    (hU' : ∀ (i : Fin N) (s : Fin (T i)),
      Finset.univ.image (fun z : Fin n =>
        (Nat.log2 (S'.mass z) + s.val) / T i) ⊆ Finset.range m)
    (K t kp : (i : Fin N) → Fin J → ℕ)
    (i : Fin N) (s : Fin (T i)) (j : Fin J) (bits : Finset (Fin m))
    (M : State (ryo.PlaneDrawingBridge.graph g))
    (M' : State (ryo.PlaneDrawingBridge.graph g'))
    (hInv : jointSixthPhysicalInvariant g S threshold ρ D k B T hU
      K t kp i s j bits M)
    (hInv' : jointSixthPhysicalInvariant g' S' threshold ρ D k B T hU'
      K t kp i s j bits M')
    (hself : SelfSupported S) (hself' : SelfSupported S')
    (hdiam : ∀ z ∈ S.active,
      ∀ a b : (S.support z : Set (Fin n)),
        ∃ p : ((ryo.PlaneDrawingBridge.graph g).induce
          (S.support z : Set (Fin n))).Walk a b, p.length ≤ L)
    (hdiam' : ∀ z ∈ S'.active,
      ∀ a b : (S'.support z : Set (Fin n)),
        ∃ p : ((ryo.PlaneDrawingBridge.graph g').induce
          (S'.support z : Set (Fin n))).Walk a b, p.length ≤ L)
    (hdiamM : ∀ z ∈ M.active,
      ∀ a b : (M.support z : Set (Fin n)),
        ∃ p : ((ryo.PlaneDrawingBridge.graph g).induce
          (M.support z : Set (Fin n))).Walk a b, p.length ≤ Lnew)
    (hdiamM' : ∀ z ∈ M'.active,
      ∀ a b : (M'.support z : Set (Fin n)),
        ∃ p : ((ryo.PlaneDrawingBridge.graph g').induce
          (M'.support z : Set (Fin n))).Walk a b, p.length ≤ Lnew)
    (hwalk : ∀ d, d ≤ q + Lnew + (5*5^J+8)*(L+1) → ∀ w,
      ryo.StableTargets.within (ryo.PlaneDrawingBridge.graph g) d u w ↔
      ryo.StableTargets.within (ryo.PlaneDrawingBridge.graph g') d
        (σ u) (σ w)) :
    let Q := S.preRound threshold (k i) (B i) (T i) s
    let Q' := S'.preRound threshold (k i) (B i) (T i) s
    let d2 := q + Lnew + (2*(5^j.val)+3)*(L+1) +
      (5^J+2*(5^j.val)+5)*(L+1)
    PhysicalViewOn Q Q' σ τ (supportRootDomain Q d2 u) →
    (∀ x, τ x ∈ supportRootDomain Q' d2 (σ u) ↔
      x ∈ supportRootDomain Q d2 u) →
    ∃ υ : Equiv.Perm (Fin n),
      PhysicalViewOn M M' σ υ (supportRootDomain M q u) ∧
      (∀ x, υ x ∈ supportRootDomain M' q (σ u) ↔
        x ∈ supportRootDomain M q u) := by
  classical
  dsimp only
  intro Vbig houterBig
  let Q := S.preRound threshold (k i) (B i) (T i) s
  let Q' := S'.preRound threshold (k i) (B i) (T i) s
  let P := Q.discard ((Finset.range (scaleCount Q)).biUnion
    (centers Q (5^J) (2^k i) (B i)))
  let P' := Q'.discard ((Finset.range (scaleCount Q')).biUnion
    (centers Q' (5^J) (2^k i) (B i)))
  let Z := P.discard (unstableCenters Q P j.val)
  let Z' := P'.discard (unstableCenters Q' P' j.val)
  let bin : Fin n → ℕ := fun z => (Nat.log2 (S.mass z) + s.val) / T i
  let bin' : Fin n → ℕ := fun z => (Nat.log2 (S'.mass z) + s.val) / T i
  let bit := finiteBinBits (Finset.range m) (finRangeMaskEquiv m bits)
  let R₀ := eligibleZeroSources Q Z (5^j.val) bin bit
  let R₀' := eligibleZeroSources Q' Z' (5^j.val) bin' bit
  let choice := highestTargets Q (5^j.val) bin bit
  let choice' := highestTargets Q' (5^j.val) bin' bit
  let F := 2 ^ (2 * (3 * 2 ^ (2 * (D + 1)) * (3 * (D + 1))) +
    (3 * (D + 1)) * (D + 1))
  let small := smallSources Q R₀ choice ρ F
  let small' := smallSources Q' R₀' choice' ρ F
  let R := R₀ \ small
  let R' := R₀' \ small'
  let live := Z.discard small
  let live' := Z'.discard small'
  have hphys : SixthPhysicalOutput live M R choice
      (fun x => (insert x (others R choice x)).biUnion
        (ryo.StableCorridors.corridor Q.auxiliary Q.support (5^j.val))) :=
    jointSixthPhysicalInvariant_public_bit_physical g S threshold ρ D
      k B T hU K t kp i s j bits M hInv
  have hphys' : SixthPhysicalOutput live' M' R' choice'
      (fun x => (insert x (others R' choice' x)).biUnion
        (ryo.StableCorridors.corridor Q'.auxiliary Q'.support (5^j.val))) :=
    jointSixthPhysicalInvariant_public_bit_physical g' S' threshold ρ D
      k B T hU' K t kp i s j bits M' hInv'
  have hZ : Z.active ⊆ Q.active := by
    intro x hx
    exact (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hx).1).1
  have hZ' : Z'.active ⊆ Q'.active := by
    intro x hx
    exact (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hx).1).1
  have hready := retained_actual_sources_ready (r := 5^j.val) (F := F)
    Q Z bin bit ρ hZ
  have hready' := retained_actual_sources_ready (r := 5^j.val) (F := F)
    Q' Z' bin' bit ρ hZ'
  have hmasses := sixthPhysicalOutput_mass_equations live M R choice
    (fun x => (insert x (others R choice x)).biUnion
      (ryo.StableCorridors.corridor Q.auxiliary Q.support (5^j.val)))
    hready.2.1 hphys
  have hmasses' := sixthPhysicalOutput_mass_equations live' M' R' choice'
    (fun x => (insert x (others R' choice' x)).biUnion
      (ryo.StableCorridors.corridor Q'.auxiliary Q'.support (5^j.val)))
    hready'.2.1 hphys'
  have hH : M.H = live.H :=
    jointSixthPhysicalInvariant_public_bit_H g S threshold ρ D
      k B T hU K t kp i s j bits M hInv
  have hH' : M'.H = live'.H :=
    jointSixthPhysicalInvariant_public_bit_H g' S' threshold ρ D
      k B T hU' K t kp i s j bits M' hInv'
  have hselfQ : SelfSupported Q :=
    hself.preRound threshold (k i) (B i) (T i) s
  have hselfQ' : SelfSupported Q' :=
    hself'.preRound threshold (k i) (B i) (T i) s
  have hdiamQ : ∀ z ∈ Q.active,
      ∀ a b : (Q.support z : Set (Fin n)),
        ∃ p : ((ryo.PlaneDrawingBridge.graph g).induce
          (Q.support z : Set (Fin n))).Walk a b, p.length ≤ L := by
    intro z hz a b
    exact hdiam z (S.preRound_active_subset threshold (k i) (B i) (T i) s hz) a b
  have hdiamQ' : ∀ z ∈ Q'.active,
      ∀ a b : (Q'.support z : Set (Fin n)),
        ∃ p : ((ryo.PlaneDrawingBridge.graph g').induce
          (Q'.support z : Set (Fin n))).Walk a b, p.length ≤ L := by
    intro z hz a b
    exact hdiam' z (S'.preRound_active_subset threshold (k i) (B i) (T i) s hz) a b
  have hbin : ∀ z ∈ supportRootDomain Q
      (q + Lnew + (2*(5^j.val)+3)*(L+1) +
        (5^J+2*(5^j.val)+5)*(L+1)) u,
      bin' (τ z) = bin z := by
    intro z hz
    have hm := Vbig.mass z hz
    change Q'.mass (τ z) = Q.mass z at hm
    simpa only [bin, bin', Q, Q', State.preRound_mass] using
      congrArg (fun v : ℕ => (Nat.log2 v + s.val) / T i) hm
  have hactual : ActualSelection Q live bin bit R ρ F j.val J (k i) (B i) :=
    ⟨rfl, rfl⟩
  have hactual' : ActualSelection Q' live' bin' bit R' ρ F j.val J (k i) (B i) :=
    ⟨rfl, rfl⟩
  have hD2 : q + Lnew + (2*(5^j.val)+3)*(L+1) +
      (5^J+2*(5^j.val)+5)*(L+1) ≤
      q + Lnew + (5*5^J+8)*(L+1) :=
    sixth_round_outer_radius_le q L Lnew j.val J j.isLt
  have hD1 : q + Lnew + (2*(5^j.val)+3)*(L+1) ≤
      q + Lnew + (5*5^J+8)*(L+1) :=
    (Nat.le_add_right _ _).trans hD2
  have hDdec : q + Lnew + (2*(5^j.val)+3)*(L+1) +
      (2*(5^j.val)+3)*(L+1) ≤
      q + Lnew + (5*5^J+8)*(L+1) := by
    have hcoef : 2*(5^j.val)+3 ≤ 5^J+2*(5^j.val)+5 := by
      have hpow : 0 ≤ 5^J := Nat.zero_le _
      omega
    exact (Nat.add_le_add_left (Nat.mul_le_mul_right (L+1) hcoef) _).trans hD2
  have hInner : q + Lnew ≤ q + Lnew + (5*5^J+8)*(L+1) := by omega
  have hq : q ≤ q + Lnew + (5*5^J+8)*(L+1) := by omega
  exact actual_one_sixth_normalized_q_output_view_two_k
    Q live M Q' live' M' σ τ u bin bin' bit (k i) (kp i j)
    R R' ρ hactual hactual' hphys hphys'
    hmasses.1 hmasses'.1 hready.1 hready'.1 hready.2.2 hready'.2.2
    hselfQ hselfQ' hdiamQ hdiamQ' hdiamM hdiamM'
    Vbig houterBig (hwalk _ hD1) (hwalk _ hDdec) hbin j.isLt
    (hwalk _ hInner) (hwalk _ hq) hmasses.2 hmasses'.2 hH hH'
    hInv.2.2 hInv'.2.2

end ryo.Planar.TargetChoice
end Unit270
section Unit277
-- ryo.TargetRoundParameterChoice
namespace ryo.Planar.TargetChoice

/-- Choose the first-cut threshold and the finite window and radius ranges
from the current degree bound and the desired cost fraction alone. -/
theorem exists_round_numerical_parameters
    (ρ : ℝ) (hρ : 0 < ρ) (D : ℕ) :
    ∃ τ : ℝ, ∃ Nw J : ℕ,
      0 < τ ∧ 0 < Nw ∧ 0 < J ∧
      (1 : ℝ) ≤ ρ * Nw ∧
      ((3 * (D + 1) : ℕ) : ℝ) ≤ ρ * J ∧
      2 * τ * ((3 * 2 ^ (2 * (D + 1)) + D : ℕ) : ℝ) ≤ ρ := by
  let C : ℝ := ((3 * 2 ^ (2 * (D + 1)) + D : ℕ) : ℝ)
  have hC : 0 < C := by
    dsimp [C]
    positivity
  let τ := ρ / (2 * C)
  have hτ : 0 < τ := div_pos hρ (mul_pos (by norm_num) hC)
  let Nw := ryo.Planar.BagRoundParameterChoice.coverCount ρ hρ 1
  let J := ryo.Planar.BagRoundParameterChoice.coverCount ρ hρ (3 * (D + 1))
  have hN : (1 : ℝ) ≤ ρ * Nw := by
    simpa only [Nw, Nat.cast_one, mul_comm] using
      ryo.Planar.BagRoundParameterChoice.coverCount_spec ρ hρ 1
  have hJ : ((3 * (D + 1) : ℕ) : ℝ) ≤ ρ * J := by
    simpa only [J, mul_comm] using
      ryo.Planar.BagRoundParameterChoice.coverCount_spec ρ hρ (3 * (D + 1))
  have hNpos : 0 < Nw := by
    by_contra h
    have hz : Nw = 0 := by omega
    simp [hz] at hN
    linarith
  have hJpos : 0 < J := by
    by_contra h
    have hz : J = 0 := by omega
    have hleft : (0 : ℝ) < ((3 * (D + 1) : ℕ) : ℝ) := by positivity
    simp [hz] at hJ
    linarith
  refine ⟨τ, Nw, J, hτ, hNpos, hJpos, hN, hJ, ?_⟩
  change 2 * (ρ / (2 * C)) * C ≤ ρ
  have hCn : C ≠ 0 := ne_of_gt hC
  field_simp
  norm_num

end ryo.Planar.TargetChoice
end Unit277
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
section Unit280
-- ryo.TargetRoundIterationCost
open Finset
open scoped BigOperators
namespace ryo.Planar.TargetChoice

/-- A potential inequality that couples one-round cost and next residual
still telescopes without requiring separate cost and progress outcomes. -/
theorem finite_potential_telescope
    (N : ℕ) (cost potential : ℕ → ℝ) (a : ℝ)
    (h : ∀ i < N, cost i + potential (i + 1) ≤ a + potential i) :
    (∑ i ∈ Finset.range N, cost i) + potential N ≤
      (N : ℝ) * a + potential 0 := by
  induction N with
  | zero => simp
  | succ N ih =>
      have hprev : ∀ i < N, cost i + potential (i + 1) ≤ a + potential i :=
        fun i hi => h i (by omega)
      have hih := ih hprev
      have hlast := h N (by omega)
      rw [Finset.sum_range_succ]
      push_cast
      nlinarith

/-- Scale the residual weights backwards. This converts the one-step
`15/16` contraction with cost into the paper's `N`-round loss bound. -/
theorem finite_weighted_residual_telescope
    (N : ℕ) (cost residual : ℕ → ℝ) (a : ℝ)
    (h : ∀ i < N,
      cost i + (15 / 16 : ℝ) ^ (N - (i + 1)) * residual (i + 1) ≤
        a + (15 / 16 : ℝ) ^ (N - i) * residual i) :
    (∑ i ∈ Finset.range N, cost i) + residual N ≤
      (N : ℝ) * a + (15 / 16 : ℝ) ^ N * residual 0 := by
  let potential : ℕ → ℝ := fun i => (15 / 16 : ℝ) ^ (N - i) * residual i
  have hstep : ∀ i < N, cost i + potential (i + 1) ≤ a + potential i := h
  have hout := finite_potential_telescope N cost potential a hstep
  simpa [potential] using hout

end ryo.Planar.TargetChoice
end Unit280
section Unit281
-- ryo.TargetRoundIteration
open Finset SimpleGraph
open scoped Classical BigOperators
namespace ryo.Planar.TargetChoice
open ryo.Planar.BagState

noncomputable def originalMass {n : ℕ} (g : AtlasA.Graph n) : ℝ :=
  ∑ u : Fin n, ((1 + (ryo.PlaneDrawingBridge.graph g).degree u : ℕ) : ℝ)

noncomputable def residualCount {n : ℕ} {g : AtlasA.Graph n}
    (R : RoundData g) : ℝ :=
  ∑ e : Fin n × Fin n,
    if R.state.UnmarkedCrossEdge e.1 e.2 then (1 : ℝ) else 0

/-- Singleton bags satisfy the iteration invariant with zero conflict
degree and no marks. -/
noncomputable def initialRoundData {n : ℕ}
    (g : AtlasA.Graph n) : RoundData g where
  state := initial (ryo.PlaneDrawingBridge.graph g)
  degreeBound := 0
  massExponent := 0
  degree_le := by
    intro x
    rw [initial_supportConflict_eq_bot]
    simp
  conflict_mass_le := by
    intro x y hxy
    rw [initial_supportConflict_eq_bot] at hxy
    simpa using hxy
  mark_mass_le := by
    intro x y hxy
    simp [initial] at hxy

end ryo.Planar.TargetChoice
end Unit281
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

/-- Specialize the physical weighted-residual bound to the count of actual
unmarked edges. This is the conditional inequality used by the public-history
potential argument. -/
theorem public_physical_weighted_count_step
    {n N J m : ℕ} (g : AtlasA.Graph n)
    (S : State (ryo.PlaneDrawingBridge.graph g))
    (T : Fin N → ℕ)
    (R : JointSeed N J m T → RoundData g) (ρ θ : ℝ)
    (hθ : 0 ≤ θ)
    (hres : ∀ u a b,
      (R u).state.UnmarkedCrossEdge a b → S.UnmarkedCrossEdge a b)
    (hCost : ∀ (weight : Fin n × Fin n → ℝ), (∀ e, 0 ≤ weight e) →
      (∑ u : JointSeed N J m T, jointSeedWeight u *
        (publicPhysicalCost S (R u).state +
          publicPhysicalResidual weight (R u).state)) ≤
        6 * ρ * ∑ x ∈ S.active, (S.mass x : ℝ) +
          (15 / 16 : ℝ) * ∑ e : Fin n × Fin n, weight e) :
    (∑ u : JointSeed N J m T, jointSeedWeight u *
      (publicPhysicalCost S (R u).state + θ * residualCount (R u))) ≤
      6 * ρ * ∑ x ∈ S.active, (S.mass x : ℝ) +
        (15 / 16 : ℝ) * θ *
          (∑ e : Fin n × Fin n,
            if S.UnmarkedCrossEdge e.1 e.2 then (1 : ℝ) else 0) := by
  classical
  let weight : Fin n × Fin n → ℝ := fun e =>
    if S.UnmarkedCrossEdge e.1 e.2 then θ else 0
  have hw : ∀ e, 0 ≤ weight e := by
    intro e
    dsimp [weight]
    split <;> linarith
  have hweightS :
      (∑ e : Fin n × Fin n, weight e) =
        θ * (∑ e : Fin n × Fin n,
          if S.UnmarkedCrossEdge e.1 e.2 then (1 : ℝ) else 0) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro e _
    by_cases he : S.UnmarkedCrossEdge e.1 e.2 <;> simp [weight, he]
  have hweightR (u : JointSeed N J m T) :
      publicPhysicalResidual weight (R u).state =
        θ * residualCount (R u) := by
    unfold publicPhysicalResidual residualCount
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro e _
    by_cases he : (R u).state.UnmarkedCrossEdge e.1 e.2
    · have hs := hres u e.1 e.2 he
      simp [weight, he, hs]
    · simp [he]
  have hc := hCost weight hw
  simp_rw [hweightR] at hc
  rw [hweightS] at hc
  nlinarith only [hc]

/-- The reflection needed for the count potential follows from the actual
sixth-stage physical invariant for every public outcome. -/
theorem public_physical_count_step_of_invariant
    {n N J m : ℕ} (g : AtlasA.Graph n)
    (S : State (ryo.PlaneDrawingBridge.graph g))
    (τ ρ : ℝ) (D : ℕ) (k B T : Fin N → ℕ)
    (hU : ∀ (i : Fin N) (s : Fin (T i)),
      Finset.univ.image (fun z : Fin n =>
        (Nat.log2 (S.mass z) + s.val) / T i) ⊆ Finset.range m)
    (K t kp : Fin N → Fin J → ℕ)
    (R : JointSeed N J m T → RoundData g)
    (hInv : ∀ u, jointSixthPhysicalInvariant g S τ ρ D k B T hU K t kp
      u.1 u.2.1 u.2.2.1 u.2.2.2 (R u).state)
    (hCost : ∀ (weight : Fin n × Fin n → ℝ), (∀ e, 0 ≤ weight e) →
      (∑ u : JointSeed N J m T, jointSeedWeight u *
        (publicPhysicalCost S (R u).state +
          publicPhysicalResidual weight (R u).state)) ≤
        6 * ρ * ∑ x ∈ S.active, (S.mass x : ℝ) +
          (15 / 16 : ℝ) * ∑ e : Fin n × Fin n, weight e)
    (θ : ℝ) (hθ : 0 ≤ θ) :
    (∑ u : JointSeed N J m T, jointSeedWeight u *
      (publicPhysicalCost S (R u).state + θ * residualCount (R u))) ≤
      6 * ρ * ∑ x ∈ S.active, (S.mass x : ℝ) +
        (15 / 16 : ℝ) * θ *
          (∑ e : Fin n × Fin n,
            if S.UnmarkedCrossEdge e.1 e.2 then (1 : ℝ) else 0) := by
  apply public_physical_weighted_count_step g S T R ρ θ hθ
  · intro u a b h
    exact ((hInv u).1.2.2.2.2.1 a b h).2
  · exact hCost

end ryo.Planar.TargetChoice
end Unit282
section Unit283
-- ryo.TargetPublicHistoryPotential
/-! A finite public-seed history keeps every outcome. No input-dependent
seed is selected at a round. -/
namespace ryo.Planar.TargetChoice.PublicHistory

open scoped Classical BigOperators

universe u

variable (Seed : ℕ → Type u)

@[reducible] def Hist (Seed : ℕ → Type u) : ℕ → Type u
  | 0 => PUnit
  | n + 1 => Hist Seed n × Seed n

variable [∀ i, Fintype (Seed i)]

noncomputable def allHist : (n : ℕ) → Finset (Hist Seed n)
  | 0 => {PUnit.unit}
  | n + 1 => allHist n ×ˢ Finset.univ

noncomputable def weight (p : ∀ i, Seed i → ℝ) :
    (n : ℕ) → Hist Seed n → ℝ
  | 0, _ => 1
  | n + 1, (h, u) => weight p n h * p n u

omit [∀ i, Fintype (Seed i)] in
theorem weight_nonneg (p : ∀ i, Seed i → ℝ)
    (hp : ∀ i u, 0 ≤ p i u) :
    ∀ n (h : Hist Seed n), 0 ≤ weight Seed p n h := by
  intro n
  induction n with
  | zero => intro h; simp [weight]
  | succ n ih =>
      rintro ⟨h, u⟩
      exact mul_nonneg (ih h) (hp n u)

theorem weight_sum_one (p : ∀ i, Seed i → ℝ)
    (hp : ∀ i, ∑ u : Seed i, p i u = 1) :
    ∀ n, (∑ h ∈ allHist Seed n, weight Seed p n h) = 1 := by
  intro n
  induction n with
  | zero => simp [weight, allHist]
  | succ n ih =>
      simp only [allHist, weight]
      rw [Finset.sum_product]
      simp_rw [← Finset.mul_sum, hp, mul_one]
      simpa using ih

theorem expectation_step_le
    (p : ∀ i, Seed i → ℝ)
    (hp0 : ∀ i u, 0 ≤ p i u)
    (hp1 : ∀ i, ∑ u : Seed i, p i u = 1)
    (n : ℕ) (cost : Hist Seed (n + 1) → ℝ)
    (r : Hist Seed n → ℝ) (r' : Hist Seed (n + 1) → ℝ)
    (θ q A : ℝ)
    (hstep : ∀ h : Hist Seed n,
      (∑ u : Seed n, p n u * (cost (h,u) + θ * r' (h,u))) ≤
        A + q * θ * r h) :
    (∑ h ∈ allHist Seed (n + 1),
      weight Seed p (n + 1) h * (cost h + θ * r' h)) ≤
      A + q * θ * (∑ h ∈ allHist Seed n, weight Seed p n h * r h) := by
  classical
  simp only [allHist, weight]
  rw [Finset.sum_product]
  simp_rw [mul_assoc, ← Finset.mul_sum]
  calc
    _ ≤ ∑ h ∈ allHist Seed n, weight Seed p n h * (A + q * θ * r h) := by
      apply Finset.sum_le_sum
      intro h _
      exact mul_le_mul_of_nonneg_left (hstep h) (weight_nonneg Seed p hp0 n h)
    _ = A + q * θ * (∑ h ∈ allHist Seed n, weight Seed p n h * r h) := by
      simp only [mul_add, Finset.sum_add_distrib]
      calc
        _ = (∑ h ∈ allHist Seed n, weight Seed p n h) * A +
            ∑ h ∈ allHist Seed n,
              (q * θ) * (weight Seed p n h * r h) := by
                rw [Finset.sum_mul]
                congr 1
                apply Finset.sum_congr rfl
                intro h _
                ring
        _ = _ := by
          rw [weight_sum_one Seed p hp1 n, one_mul, ← Finset.mul_sum]
    _ = _ := by ring

/-- Iterating the public distribution preserves every seed history. The
coupled one-round cost and residual estimate telescopes in expectation. -/
theorem expected_cost_residual_telescope
    (p : ∀ i, Seed i → ℝ)
    (hp0 : ∀ i u, 0 ≤ p i u)
    (hp1 : ∀ i, ∑ u : Seed i, p i u = 1)
    (N : ℕ) (cost : ∀ i, Hist Seed (i + 1) → ℝ)
    (residual : ∀ i, Hist Seed i → ℝ) (A : ℝ)
    (hstep : ∀ i < N, ∀ h : Hist Seed i,
      (∑ u : Seed i, p i u *
        (cost i (h,u) + (15 / 16 : ℝ) ^ (N - (i + 1)) *
          residual (i + 1) (h,u))) ≤
        A + (15 / 16 : ℝ) ^ (N - i) * residual i h) :
    (∑ i ∈ Finset.range N,
      ∑ h ∈ allHist Seed (i + 1),
        weight Seed p (i + 1) h * cost i h) +
      (∑ h ∈ allHist Seed N, weight Seed p N h * residual N h) ≤
      (N : ℝ) * A + (15 / 16 : ℝ) ^ N * residual 0 PUnit.unit := by
  classical
  let q : ℝ := 15 / 16
  let C : ℕ → ℝ := fun i =>
    ∑ h ∈ allHist Seed (i + 1), weight Seed p (i + 1) h * cost i h
  let R : ℕ → ℝ := fun i =>
    ∑ h ∈ allHist Seed i, weight Seed p i h * residual i h
  have hone (i : ℕ) (hi : i < N) :
      q * q ^ (N - (i + 1)) = q ^ (N - i) := by
    have hsub : N - i = (N - (i + 1)) + 1 := by omega
    rw [hsub, pow_succ]
    ring
  have hmean (i : ℕ) (hi : i < N) :
      C i + q ^ (N - (i + 1)) * R (i + 1) ≤
        A + q ^ (N - i) * R i := by
    have hlocal (h : Hist Seed i) :
        (∑ u : Seed i, p i u *
          (cost i (h,u) + q ^ (N - (i + 1)) *
            residual (i + 1) (h,u))) ≤
          A + q * q ^ (N - (i + 1)) * residual i h := by
      rw [hone i hi]
      exact hstep i hi h
    have h := expectation_step_le Seed p hp0 hp1 i
      (cost i) (residual i) (residual (i + 1))
      (q ^ (N - (i + 1))) q A hlocal
    dsimp only [C, R] at *
    simp only [mul_add, Finset.sum_add_distrib] at h
    have hfactor :
        (∑ x ∈ allHist Seed (i + 1),
          weight Seed p (i + 1) x *
            (q ^ (N - (i + 1)) * residual (i + 1) x)) =
          q ^ (N - (i + 1)) *
            (∑ x ∈ allHist Seed (i + 1),
              weight Seed p (i + 1) x * residual (i + 1) x) := by
      calc
        _ = ∑ x ∈ allHist Seed (i + 1),
            q ^ (N - (i + 1)) *
              (weight Seed p (i + 1) x * residual (i + 1) x) := by
                apply Finset.sum_congr rfl
                intro x _
                ring
        _ = _ := by rw [← Finset.mul_sum]
    rw [hfactor] at h
    rw [hone i hi] at h
    exact h
  have htotal := finite_weighted_residual_telescope N C R A hmean
  change (∑ i ∈ Finset.range N, C i) + R N ≤
    (N : ℝ) * A + q ^ N * R 0 at htotal
  simpa only [C, R, allHist, weight, Finset.sum_singleton, one_mul, q] using htotal

end ryo.Planar.TargetChoice.PublicHistory
end Unit283
section Unit284
-- ryo.TargetPublicHistoryRealization
/-! An existential family of next states can be chosen at each history
without selecting any public seed on the basis of the input. -/

namespace ryo.Planar.TargetChoice.PublicHistory

open scoped Classical BigOperators

universe u v

/-- Realize every branch of a public history from conditional one-step
families, then apply the finite weighted potential telescope. The chosen
transition family may depend on the current physical state. The public seed
and its probability law are fixed before that choice. -/
theorem exists_history_realization_and_bound
    (Seed : ℕ → Type u) [∀ i, Fintype (Seed i)]
    (X : ℕ → Type v)
    (p : ∀ i, Seed i → ℝ)
    (hp0 : ∀ i u, 0 ≤ p i u)
    (hp1 : ∀ i, ∑ u : Seed i, p i u = 1)
    (N : ℕ) (x₀ : X 0)
    (cost : ∀ i, X i → X (i + 1) → ℝ)
    (residual : ∀ i, X i → ℝ) (A : ℝ)
    (compatible : ∀ i, X i → Seed i → X (i + 1) → Prop)
    (hfamily : ∀ i (x : X i),
      ∃ F : Seed i → X (i + 1),
        (∀ u, compatible i x u (F u)) ∧
        ∀ hi : i < N,
          (∑ u : Seed i, p i u *
            (cost i x (F u) + (15 / 16 : ℝ) ^ (N - (i + 1)) *
              residual (i + 1) (F u))) ≤
            A + (15 / 16 : ℝ) ^ (N - i) * residual i x) :
    ∃ state : ∀ i, Hist Seed i → X i,
      state 0 PUnit.unit = x₀ ∧
      (∀ i (h : Hist Seed i) (u : Seed i),
        state (i + 1) (h, u) =
          (Classical.choose (hfamily i (state i h))) u) ∧
      (∀ i (h : Hist Seed i) (u : Seed i),
        compatible i (state i h) u (state (i + 1) (h, u))) ∧
      (∑ i ∈ Finset.range N,
        ∑ h ∈ allHist Seed (i + 1),
          weight Seed p (i + 1) h *
            cost i (state i h.1) (state (i + 1) h)) +
        (∑ h ∈ allHist Seed N,
          weight Seed p N h * residual N (state N h)) ≤
        (N : ℝ) * A + (15 / 16 : ℝ) ^ N * residual 0 x₀ := by
  classical
  let step : ∀ i, X i → Seed i → X (i + 1) := fun i x =>
    Classical.choose (hfamily i x)
  let state : ∀ i, Hist Seed i → X i :=
    fun i => Nat.rec (motive := fun i => Hist Seed i → X i)
      (fun _ => x₀)
      (fun i prev h => step i (prev h.1) h.2) i
  have hzero : state 0 PUnit.unit = x₀ := rfl
  have hnext (i : ℕ) (h : Hist Seed i) (u : Seed i) :
      state (i + 1) (h, u) = step i (state i h) u := rfl
  have hstep (i : ℕ) (hi : i < N) (h : Hist Seed i) :
      (∑ u : Seed i, p i u *
        (cost i (state i h) (state (i + 1) (h, u)) +
          (15 / 16 : ℝ) ^ (N - (i + 1)) *
            residual (i + 1) (state (i + 1) (h, u)))) ≤
      A + (15 / 16 : ℝ) ^ (N - i) * residual i (state i h) := by
    simp_rw [hnext i h]
    exact (Classical.choose_spec (hfamily i (state i h))).2 hi
  have hcompatible (i : ℕ) (h : Hist Seed i) (u : Seed i) :
      compatible i (state i h) u (state (i + 1) (h, u)) := by
    rw [hnext i h u]
    exact (Classical.choose_spec (hfamily i (state i h))).1 u
  have htotal := expected_cost_residual_telescope Seed p hp0 hp1 N
    (fun i h => cost i (state i h.1) (state (i + 1) h))
    (fun i h => residual i (state i h)) A hstep
  exact ⟨state, hzero, (by intro i h u; exact hnext i h u), hcompatible,
    by simpa only [hzero] using htotal⟩

end ryo.Planar.TargetChoice.PublicHistory
end Unit284
section Unit285
-- ryo.TargetPublicRoundSchedule
/-! Numerical parameters for every branch of one public round are chosen
from the current uniform degree bound, never from a graph or a seed history. -/

namespace ryo.Planar.TargetChoice

open scoped Classical BigOperators
open ryo.Planar.BagState

structure PublicRoundNumerics (ρ : ℝ) (D : ℕ) where
  τ : ℝ
  windowCount : ℕ
  radiusCount : ℕ
  positiveThreshold : 0 < τ
  positiveWindows : 0 < windowCount
  positiveRadii : 0 < radiusCount
  windowCost : (1 : ℝ) ≤ ρ * (windowCount : ℝ)
  radiusCost : ((3 * (D + 1) : ℕ) : ℝ) ≤ ρ * (radiusCount : ℝ)
  lightCost : 2 * τ * ((3 * 2 ^ (2 * (D + 1)) + D : ℕ) : ℝ) ≤ ρ

noncomputable def choosePublicRoundNumerics (ρ : ℝ) (hρ : 0 < ρ)
    (D : ℕ) : PublicRoundNumerics ρ D := by
  classical
  let w := exists_round_numerical_parameters ρ hρ D
  let τ := Classical.choose w
  let wN := Classical.choose_spec w
  let N := Classical.choose wN
  let wJ := Classical.choose_spec wN
  let J := Classical.choose wJ
  let hs := Classical.choose_spec wJ
  exact ⟨τ, N, J, hs.1, hs.2.1, hs.2.2.1, hs.2.2.2.1,
    hs.2.2.2.2.1, hs.2.2.2.2.2⟩

private def numericalWitness {n : ℕ} (ρ : ℝ) (hρ : 0 < ρ)
    (D base : ℕ) (p : PublicRoundNumerics ρ D) :=
  ryo4376.PublicRound (n := n)
    p.τ ρ p.positiveThreshold hρ D base
    p.positiveWindows p.positiveRadii p.windowCost p.radiusCost p.lightCost

noncomputable def publicWindowParameter {n : ℕ} (ρ : ℝ) (hρ : 0 < ρ)
    (D base : ℕ) (p : PublicRoundNumerics ρ D) :
    Fin p.windowCount → Fin p.radiusCount → ℕ :=
  (orderFreeRoundParameters p.τ ρ p.positiveThreshold hρ
    D base p.windowCount p.radiusCount).K

noncomputable def publicTargetParameter {n : ℕ} (ρ : ℝ) (hρ : 0 < ρ)
    (D base : ℕ) (p : PublicRoundNumerics ρ D) :
    Fin p.windowCount → Fin p.radiusCount → ℕ :=
  (orderFreeRoundParameters p.τ ρ p.positiveThreshold hρ
    D base p.windowCount p.radiusCount).t

noncomputable def publicMassParameter {n : ℕ} (ρ : ℝ) (hρ : 0 < ρ)
    (D base : ℕ) (p : PublicRoundNumerics ρ D) :
    Fin p.windowCount → Fin p.radiusCount → ℕ :=
  (orderFreeRoundParameters p.τ ρ p.positiveThreshold hρ
    D base p.windowCount p.radiusCount).kp

private noncomputable def chosenFamily {n : ℕ} (ρ : ℝ) (hρ : 0 < ρ)
    (D base : ℕ) (p : PublicRoundNumerics ρ D) :=
  numericalWitness (n := n) ρ hρ D base p

/-- One numerical update uses only the common bounds, the graph order,
and the requested cost fraction. It is independent of all public histories. -/
noncomputable def nextPublicBounds (n : ℕ) (ρ : ℝ) (hρ : 0 < ρ)
    (b : PublicBounds) : PublicBounds := by
  let p := choosePublicRoundNumerics ρ hρ b.degree
  let req := ryo.Planar.BagRoundParameterChoice.required
    p.τ p.positiveThreshold b.degree p.windowCount (5 ^ p.radiusCount)
  let k : Fin p.windowCount → ℕ := fun i =>
    ryo.Planar.GapWindowChoice.exponent b.exponent req i
  let K := publicWindowParameter (n := n) ρ hρ b.degree b.exponent p
  let t := publicTargetParameter (n := n) ρ hρ b.degree b.exponent p
  let kp := publicMassParameter (n := n) ρ hρ b.degree b.exponent p
  exact {
    degree := publicDegreeEnvelope b.degree k K t
    exponent := publicMassEnvelope kp
    diameter := nextJointSupportDiameter b.diameter p.radiusCount
  }

/-- The ambient bit count depends on graph order, but the numerical
envelope and all sixth-stage parameter choices do not. -/
theorem nextPublicBounds_order_free (n n' : ℕ) (ρ : ℝ) (hρ : 0 < ρ)
    (b : PublicBounds) :
    nextPublicBounds n ρ hρ b = nextPublicBounds n' ρ hρ b := rfl

/-- All rounds use a single order-dependent schedule, fixed before any
graph and all seed outcomes are inspected. -/
noncomputable def publicBounds (n : ℕ) (ρ : ℝ) (hρ : 0 < ρ) :
    ℕ → PublicBounds :=
  Nat.rec ⟨0, 0, 0⟩ (fun _ b => nextPublicBounds n ρ hρ b)

theorem publicBounds_order_free (n n' : ℕ) (ρ : ℝ) (hρ : 0 < ρ)
    (i : ℕ) : publicBounds n ρ hρ i = publicBounds n' ρ hρ i := by
  induction i with
  | zero => rfl
  | succ i ih =>
      change nextPublicBounds n ρ hρ (publicBounds n ρ hρ i) =
        nextPublicBounds n' ρ hρ (publicBounds n' ρ hρ i)
      rw [ih, nextPublicBounds_order_free]

@[reducible] noncomputable def publicSeedAt (n : ℕ) (ρ : ℝ) (hρ : 0 < ρ)
    (b : PublicBounds) : Type :=
  let p := choosePublicRoundNumerics ρ hρ b.degree
  let req := ryo.Planar.BagRoundParameterChoice.required
    p.τ p.positiveThreshold b.degree p.windowCount (5 ^ p.radiusCount)
  let k : Fin p.windowCount → ℕ := fun i =>
    ryo.Planar.GapWindowChoice.exponent b.exponent req i
  let T : Fin p.windowCount → ℕ := fun i => p.windowCount * (2 * k i + 1)
  JointSeed p.windowCount p.radiusCount
    (n * (n + 1) + Finset.univ.sup T + 1) T

noncomputable def publicSeed (n : ℕ) (ρ : ℝ) (hρ : 0 < ρ)
    (round : ℕ) : Type :=
  publicSeedAt n ρ hρ (publicBounds n ρ hρ round)

noncomputable instance publicSeedFintype (n : ℕ) (ρ : ℝ) (hρ : 0 < ρ) :
    ∀ i, Fintype (publicSeed n ρ hρ i) := fun i => by
  dsimp only [publicSeed, publicSeedAt]
  infer_instance

noncomputable def initialPublicPhysicalData {n : ℕ}
    (g : AtlasA.Graph n) : PublicPhysicalData g ⟨0, 0, 0⟩ := by
  classical
  let G := ryo.PlaneDrawingBridge.graph g
  have hpair (z : Fin n) (u v : ((initial G).support z : Set (Fin n))) :
      u = v := by
    apply Subtype.ext
    have hu : (u : Fin n) = z := by simpa [initial] using u.property
    have hv : (v : Fin n) = z := by simpa [initial] using v.property
    exact hu.trans hv.symm
  exact {
    round := initialRoundData g
    degree_eq := rfl
    exponent_eq := rfl
    self := SelfSupported.initial G
    diameter_bound := by
      intro z hz u v
      exact (hpair z u v).symm ▸ (by simp)
    walk_bound := by
      intro z hz u v
      have huv := hpair z u v
      subst v
      exact ⟨.nil, by simp⟩
  }

/-- The exact physical sixth-stage relation for a fixed public seed. -/
def publicOutputInvariant {n : ℕ} (ρ : ℝ) (hρ : 0 < ρ)
    (b : PublicBounds) (g : AtlasA.Graph n)
    (S : State (ryo.PlaneDrawingBridge.graph g))
    (u : publicSeedAt n ρ hρ b)
    (M : State (ryo.PlaneDrawingBridge.graph g)) : Prop :=
  let p := choosePublicRoundNumerics ρ hρ b.degree
  let req := ryo.Planar.BagRoundParameterChoice.required
    p.τ p.positiveThreshold b.degree p.windowCount (5 ^ p.radiusCount)
  let k : Fin p.windowCount → ℕ := fun i =>
    ryo.Planar.GapWindowChoice.exponent b.exponent req i
  let B : Fin p.windowCount → ℕ := fun i =>
    ryo.Planar.GapWindowChoice.upper b.exponent req i
  let T : Fin p.windowCount → ℕ := fun i => p.windowCount * (2 * k i + 1)
  jointSixthPhysicalInvariant g S p.τ ρ b.degree k B T
    (all_shifted_bins_subset_joint_ambient S T)
    (publicWindowParameter (n := n) ρ hρ b.degree b.exponent p)
    (publicTargetParameter (n := n) ρ hρ b.degree b.exponent p)
    (publicMassParameter (n := n) ρ hρ b.degree b.exponent p)
    u.1 u.2.1 u.2.2.1 u.2.2.2 M

/-- A single public numerical schedule supplies every physical outcome
of the next round, with the same bounds for all outcomes. -/
theorem exists_next_public_physical_data {n : ℕ}
    (ρ : ℝ) (hρ : 0 < ρ) (b : PublicBounds)
    (g : AtlasA.Graph n) (hg : AtlasA.simple g) (hp : AtlasA.plane g)
    (X : PublicPhysicalData g b) :
    ∃ F : publicSeedAt n ρ hρ b →
        PublicPhysicalData g (nextPublicBounds n ρ hρ b),
      (∀ u, publicOutputInvariant ρ hρ b g X.round.state u
        (F u).round.state) ∧
      ∀ θ : ℝ, 0 ≤ θ →
        (∑ u : publicSeedAt n ρ hρ b, jointSeedWeight u *
          (publicPhysicalCost X.round.state (F u).round.state +
            θ * residualCount (F u).round)) ≤
          6 * ρ * ∑ x ∈ X.round.state.active,
            (X.round.state.mass x : ℝ) +
            (15 / 16 : ℝ) * θ * residualCount X.round := by
  classical
  let p := choosePublicRoundNumerics ρ hρ b.degree
  let req := ryo.Planar.BagRoundParameterChoice.required
    p.τ p.positiveThreshold b.degree p.windowCount (5 ^ p.radiusCount)
  let k : Fin p.windowCount → ℕ := fun i =>
    ryo.Planar.GapWindowChoice.exponent b.exponent req i
  let B : Fin p.windowCount → ℕ := fun i =>
    ryo.Planar.GapWindowChoice.upper b.exponent req i
  let T : Fin p.windowCount → ℕ := fun i => p.windowCount * (2 * k i + 1)
  let m := n * (n + 1) + Finset.univ.sup T + 1
  let K := publicWindowParameter (n := n) ρ hρ b.degree b.exponent p
  let t := publicTargetParameter (n := n) ρ hρ b.degree b.exponent p
  let kp := publicMassParameter (n := n) ρ hρ b.degree b.exponent p
  obtain ⟨drawing, hdrawing⟩ :=
    ryo.PlaneDrawingBridge.straightLineDrawing_of_plane g hg hp
  have hplanar := SimpleGraph.isPlanarMap_geomCCWRotationScheme
    (ryo.PlaneDrawingBridge.graph g) drawing hdrawing
  have hD : ∀ x, X.round.state.supportConflict.degree x ≤ b.degree := by
    intro x
    simpa [X.degree_eq] using X.round.degree_le x
  have hcompare : ∀ x y, X.round.state.supportConflict.Adj x y →
      X.round.state.mass x ≤ X.round.state.mass y * 2 ^ b.exponent := by
    intro x y hxy
    simpa [X.exponent_eq] using X.round.conflict_mass_le x y hxy
  have hmark : ∀ x y, X.round.state.marked.Adj x y →
      X.round.state.mass x ≤ X.round.state.mass y * 2 ^ b.exponent := by
    intro x y hxy
    simpa [X.exponent_eq] using X.round.mark_mass_le x y hxy
  obtain ⟨R, hDegree, hMass, hInv, hSelf, hDiam, hWalk, hCost⟩ :=
    chosenFamily (n := n) ρ hρ b.degree b.exponent p
      g hg hp X.round.state hplanar hD hcompare hmark
      X.self b.diameter X.diameter_bound
  let F : publicSeedAt n ρ hρ b →
      PublicPhysicalData g (nextPublicBounds n ρ hρ b) := fun u => {
    round := R u
    degree_eq := by
      change (R u).degreeBound = publicDegreeEnvelope b.degree k K t
      exact hDegree u
    exponent_eq := by
      change (R u).massExponent = publicMassEnvelope kp
      exact hMass u
    self := hSelf u
    diameter_bound := by
      simpa only [nextPublicBounds, p] using hDiam u
    walk_bound := by
      simpa only [nextPublicBounds, p] using hWalk u
  }
  refine ⟨F, ?_, ?_⟩
  · intro u
    exact hInv u
  intro θ hθ
  have h := public_physical_count_step_of_invariant g X.round.state
    p.τ ρ b.degree k B T (all_shifted_bins_subset_joint_ambient X.round.state T)
    K t kp R hInv hCost θ hθ
  simpa only [F, publicSeedAt, residualCount] using h

/-- All histories of the actual physical construction obey the expected
edge, vertex, and residual bound under a single public schedule. This is
still not the local decoder or the official graph-testing endpoint. -/
theorem exists_public_physical_history_bound {n : ℕ}
    (g : AtlasA.Graph n) (hg : AtlasA.simple g) (hp : AtlasA.plane g)
    (ρ : ℝ) (hρ : 0 < ρ) (N : ℕ) :
    ∃ state : ∀ i,
        PublicHistory.Hist (publicSeed n ρ hρ) i →
          PublicPhysicalData g (publicBounds n ρ hρ i),
      state 0 PUnit.unit = initialPublicPhysicalData g ∧
      (∀ i (h : PublicHistory.Hist (publicSeed n ρ hρ) i)
        (u : publicSeed n ρ hρ i),
        publicOutputInvariant ρ hρ (publicBounds n ρ hρ i) g
          (state i h).round.state u (state (i + 1) (h, u)).round.state) ∧
      (∑ i ∈ Finset.range N,
        ∑ h ∈ PublicHistory.allHist (publicSeed n ρ hρ) (i + 1),
          PublicHistory.weight (publicSeed n ρ hρ)
            (fun j u => jointSeedWeight u) (i + 1) h *
            publicPhysicalCost (state i h.1).round.state
              (state (i + 1) h).round.state) +
        (∑ h ∈ PublicHistory.allHist (publicSeed n ρ hρ) N,
          PublicHistory.weight (publicSeed n ρ hρ)
            (fun j u => jointSeedWeight u) N h *
            residualCount (state N h).round) ≤
        (N : ℝ) * (6 * ρ * originalMass g) +
          (15 / 16 : ℝ) ^ N * residualCount (initialRoundData g) := by
  classical
  let Seed : ℕ → Type := publicSeed n ρ hρ
  let X : ℕ → Type := fun i => PublicPhysicalData g (publicBounds n ρ hρ i)
  letI : ∀ i, Fintype (Seed i) := fun i => by
    dsimp only [Seed, publicSeed, publicSeedAt]
    infer_instance
  let prob : ∀ i, Seed i → ℝ := fun i u => jointSeedWeight u
  let compatible : ∀ i, X i → Seed i → X (i + 1) → Prop :=
    fun i x u y => publicOutputInvariant ρ hρ (publicBounds n ρ hρ i)
      g x.round.state u y.round.state
  have hp0 : ∀ i u, 0 ≤ prob i u := by
    intro i u
    let b := publicBounds n ρ hρ i
    let p := choosePublicRoundNumerics ρ hρ b.degree
    let req := ryo.Planar.BagRoundParameterChoice.required
      p.τ p.positiveThreshold b.degree p.windowCount (5 ^ p.radiusCount)
    let k : Fin p.windowCount → ℕ := fun j =>
      ryo.Planar.GapWindowChoice.exponent b.exponent req j
    let T : Fin p.windowCount → ℕ := fun j => p.windowCount * (2 * k j + 1)
    have hT : ∀ j, 0 < T j := fun j => Nat.mul_pos p.positiveWindows (by omega)
    exact (jointSeedWeight_pos p.positiveWindows p.positiveRadii hT u).le
  have hp1 : ∀ i, ∑ u : Seed i, prob i u = 1 := by
    intro i
    let b := publicBounds n ρ hρ i
    let p := choosePublicRoundNumerics ρ hρ b.degree
    let req := ryo.Planar.BagRoundParameterChoice.required
      p.τ p.positiveThreshold b.degree p.windowCount (5 ^ p.radiusCount)
    let k : Fin p.windowCount → ℕ := fun j =>
      ryo.Planar.GapWindowChoice.exponent b.exponent req j
    let T : Fin p.windowCount → ℕ := fun j => p.windowCount * (2 * k j + 1)
    have hT : ∀ j, 0 < T j := fun j => Nat.mul_pos p.positiveWindows (by omega)
    exact jointSeedWeight_sum_one p.positiveWindows p.positiveRadii hT
  have hfamily (i : ℕ) (x : X i) :
      ∃ F : Seed i → X (i + 1),
        (∀ u, compatible i x u (F u)) ∧
        ∀ hi : i < N,
          (∑ u : Seed i, prob i u *
            (publicPhysicalCost x.round.state (F u).round.state +
              (15 / 16 : ℝ) ^ (N - (i + 1)) *
                residualCount (F u).round)) ≤
            6 * ρ * originalMass g +
              (15 / 16 : ℝ) ^ (N - i) * residualCount x.round := by
    let θ : ℝ := (15 / 16 : ℝ) ^ (N - (i + 1))
    obtain ⟨F, hInv, hF⟩ := exists_next_public_physical_data ρ hρ
      (publicBounds n ρ hρ i) g hg hp x
    refine ⟨F, hInv, ?_⟩
    intro hi
    have hs := hF θ (pow_nonneg (by norm_num : (0 : ℝ) ≤ 15 / 16) _)
    have hmass := x.round.state.total_active_mass_le_original
    have hpow : (15 / 16 : ℝ) * θ = (15 / 16 : ℝ) ^ (N - i) := by
      have heq : N - i = N - (i + 1) + 1 := by omega
      rw [heq, pow_succ]
      ring
    have hρnonneg : 0 ≤ 6 * ρ := by positivity
    have hbound := mul_le_mul_of_nonneg_left hmass hρnonneg
    change (∑ u : Seed i, prob i u *
      (publicPhysicalCost x.round.state (F u).round.state +
        θ * residualCount (F u).round)) ≤
      6 * ρ * originalMass g +
        (15 / 16 : ℝ) ^ (N - i) * residualCount x.round
    rw [← hpow]
    exact hs.trans (add_le_add_left hbound _)
  obtain ⟨state, hzero, _, hcompatible, htotal⟩ :=
    PublicHistory.exists_history_realization_and_bound Seed X prob hp0 hp1
      N (initialPublicPhysicalData g)
      (fun i x y => publicPhysicalCost x.round.state y.round.state)
      (fun i x => residualCount x.round)
      (6 * ρ * originalMass g) compatible hfamily
  exact ⟨state, hzero, hcompatible, htotal⟩

end ryo.Planar.TargetChoice
end Unit285
section Unit286
-- ryo.TargetPublicRoundLocalBridge
set_option maxHeartbeats 1200000

open Finset SimpleGraph
open scoped Classical BigOperators
namespace ryo.Planar.TargetChoice
open ryo.Planar.BagState

/-- A common public sixth-stage seed has the same rooted physical output
whenever the previous physical states agree on the one common outer radius.
This removes the separate pre-round view hypothesis from the sixth-stage
locality theorem. -/
theorem public_round_output_view_of_old_view
    {n N J m q L Lnew : ℕ}
    (g g' : AtlasA.Graph n)
    (S : State (ryo.PlaneDrawingBridge.graph g))
    (S' : State (ryo.PlaneDrawingBridge.graph g'))
    (σ τ : Equiv.Perm (Fin n)) (u : Fin n)
    (threshold ρ : ℝ) (D : ℕ) (k B T : Fin N → ℕ)
    (hU : ∀ (i : Fin N) (s : Fin (T i)),
      Finset.univ.image (fun z : Fin n =>
        (Nat.log2 (S.mass z) + s.val) / T i) ⊆ Finset.range m)
    (hU' : ∀ (i : Fin N) (s : Fin (T i)),
      Finset.univ.image (fun z : Fin n =>
        (Nat.log2 (S'.mass z) + s.val) / T i) ⊆ Finset.range m)
    (K t kp : (i : Fin N) → Fin J → ℕ)
    (i : Fin N) (s : Fin (T i)) (j : Fin J) (bits : Finset (Fin m))
    (M : State (ryo.PlaneDrawingBridge.graph g))
    (M' : State (ryo.PlaneDrawingBridge.graph g'))
    (hInv : jointSixthPhysicalInvariant g S threshold ρ D k B T hU
      K t kp i s j bits M)
    (hInv' : jointSixthPhysicalInvariant g' S' threshold ρ D k B T hU'
      K t kp i s j bits M')
    (hself : SelfSupported S) (hself' : SelfSupported S')
    (hdiam : ∀ z ∈ S.active,
      ∀ a b : (S.support z : Set (Fin n)),
        ∃ p : ((ryo.PlaneDrawingBridge.graph g).induce
          (S.support z : Set (Fin n))).Walk a b, p.length ≤ L)
    (hdiam' : ∀ z ∈ S'.active,
      ∀ a b : (S'.support z : Set (Fin n)),
        ∃ p : ((ryo.PlaneDrawingBridge.graph g').induce
          (S'.support z : Set (Fin n))).Walk a b, p.length ≤ L)
    (hdiamM : ∀ z ∈ M.active,
      ∀ a b : (M.support z : Set (Fin n)),
        ∃ p : ((ryo.PlaneDrawingBridge.graph g).induce
          (M.support z : Set (Fin n))).Walk a b, p.length ≤ Lnew)
    (hdiamM' : ∀ z ∈ M'.active,
      ∀ a b : (M'.support z : Set (Fin n)),
        ∃ p : ((ryo.PlaneDrawingBridge.graph g').induce
          (M'.support z : Set (Fin n))).Walk a b, p.length ≤ Lnew)
    (hwalk : ∀ d, d ≤ q + Lnew + (5*5^J+8)*(L+1) → ∀ w,
      ryo.StableTargets.within (ryo.PlaneDrawingBridge.graph g) d u w ↔
      ryo.StableTargets.within (ryo.PlaneDrawingBridge.graph g') d
        (σ u) (σ w))
    (VOld : PhysicalViewOn S S' σ τ
      (supportRootDomain S (q + Lnew + (5*5^J+8)*(L+1)) u))
    (hdomOld : ∀ x, τ x ∈ supportRootDomain S'
        (q + Lnew + (5*5^J+8)*(L+1)) (σ u) ↔
      x ∈ supportRootDomain S
        (q + Lnew + (5*5^J+8)*(L+1)) u) :
    ∃ υ : Equiv.Perm (Fin n),
      PhysicalViewOn M M' σ υ (supportRootDomain M q u) ∧
      (∀ x, υ x ∈ supportRootDomain M' q (σ u) ↔
        x ∈ supportRootDomain M q u) := by
  let R := q + Lnew + (5*5^J+8)*(L+1)
  let d2 := q + Lnew + (2*(5^j.val)+3)*(L+1) +
    (5^J+2*(5^j.val)+5)*(L+1)
  have hle : d2 ≤ R := sixth_round_outer_radius_le q L Lnew j.val J j.isLt
  have Vinner : PhysicalViewOn S S' σ τ (supportRootDomain S d2 u) := by
    let V := VOld
    exact ⟨fun x hx => V.active x (supportRootDomain_mono S u x hle hx),
      fun x hx => V.bag x (supportRootDomain_mono S u x hle hx),
      fun x hx => V.support x (supportRootDomain_mono S u x hle hx),
      fun x hx y hy => V.marked x
        (supportRootDomain_mono S u x hle hx)
        y (supportRootDomain_mono S u y hle hy),
      fun x hx y hy a ha b hb => V.surviving x
        (supportRootDomain_mono S u x hle hx)
        y (supportRootDomain_mono S u y hle hy) a ha b hb,
      fun x hx => V.mass x (supportRootDomain_mono S u x hle hx)⟩
  have hdomInner := VOld.inner_domain_transport_of_outer u hle hdomOld
    (hwalk d2 hle)
  have Vpre := Vinner.next_preRound_q_view u hdomInner (hwalk d2 hle)
    threshold (k i) (B i) (T i) s
  exact jointSixthPhysicalInvariant_local_q_view
    g g' S S' σ τ u threshold ρ D k B T hU hU' K t kp
    i s j bits M M' hInv hInv' hself hself' hdiam hdiam'
    hdiamM hdiamM' hwalk Vpre.1 Vpre.2

/-- Apply the rooted output comparison to the graph-independent numerical
schedule and physical states supplied by the public-history construction. -/
theorem public_scheduled_output_view
    {n q : ℕ} (g g' : AtlasA.Graph n)
    (ρ : ℝ) (hρ : 0 < ρ) (b : PublicBounds)
    (X : PublicPhysicalData g b) (X' : PublicPhysicalData g' b)
    (a : publicSeedAt n ρ hρ b)
    (Y : PublicPhysicalData g (nextPublicBounds n ρ hρ b))
    (Y' : PublicPhysicalData g' (nextPublicBounds n ρ hρ b))
    (hInv : publicOutputInvariant ρ hρ b g X.round.state a Y.round.state)
    (hInv' : publicOutputInvariant ρ hρ b g' X'.round.state a Y'.round.state)
    (σ τ : Equiv.Perm (Fin n)) (u : Fin n)
    (hwalk : ∀ d,
      d ≤ q + (nextPublicBounds n ρ hρ b).diameter +
        (5*5^(choosePublicRoundNumerics ρ hρ b.degree).radiusCount+8)*
          (b.diameter+1) → ∀ w,
      ryo.StableTargets.within (ryo.PlaneDrawingBridge.graph g) d u w ↔
      ryo.StableTargets.within (ryo.PlaneDrawingBridge.graph g') d
        (σ u) (σ w))
    (VOld : PhysicalViewOn X.round.state X'.round.state σ τ
      (supportRootDomain X.round.state
        (q + (nextPublicBounds n ρ hρ b).diameter +
          (5*5^(choosePublicRoundNumerics ρ hρ b.degree).radiusCount+8)*
            (b.diameter+1)) u))
    (hdomOld : ∀ x, τ x ∈ supportRootDomain X'.round.state
      (q + (nextPublicBounds n ρ hρ b).diameter +
        (5*5^(choosePublicRoundNumerics ρ hρ b.degree).radiusCount+8)*
          (b.diameter+1)) (σ u) ↔
      x ∈ supportRootDomain X.round.state
        (q + (nextPublicBounds n ρ hρ b).diameter +
          (5*5^(choosePublicRoundNumerics ρ hρ b.degree).radiusCount+8)*
            (b.diameter+1)) u) :
    ∃ υ : Equiv.Perm (Fin n),
      PhysicalViewOn Y.round.state Y'.round.state σ υ
        (supportRootDomain Y.round.state q u) ∧
      (∀ x, υ x ∈ supportRootDomain Y'.round.state q (σ u) ↔
        x ∈ supportRootDomain Y.round.state q u) := by
  let p := choosePublicRoundNumerics ρ hρ b.degree
  let req := ryo.Planar.BagRoundParameterChoice.required
    p.τ p.positiveThreshold b.degree p.windowCount (5 ^ p.radiusCount)
  let k : Fin p.windowCount → ℕ := fun i =>
    ryo.Planar.GapWindowChoice.exponent b.exponent req i
  let B : Fin p.windowCount → ℕ := fun i =>
    ryo.Planar.GapWindowChoice.upper b.exponent req i
  let T : Fin p.windowCount → ℕ := fun i => p.windowCount * (2 * k i + 1)
  let m := n * (n + 1) + Finset.univ.sup T + 1
  let K := publicWindowParameter (n := n) ρ hρ b.degree b.exponent p
  let t := publicTargetParameter (n := n) ρ hρ b.degree b.exponent p
  let kp := publicMassParameter (n := n) ρ hρ b.degree b.exponent p
  exact public_round_output_view_of_old_view g g'
    X.round.state X'.round.state σ τ u p.τ ρ b.degree k B T
    (all_shifted_bins_subset_joint_ambient X.round.state T)
    (all_shifted_bins_subset_joint_ambient X'.round.state T)
    K t kp a.1 a.2.1 a.2.2.1 a.2.2.2 Y.round.state Y'.round.state
    hInv hInv' X.self X'.self X.walk_bound X'.walk_bound
    Y.walk_bound Y'.walk_bound hwalk VOld hdomOld

end ryo.Planar.TargetChoice
end Unit286
section Unit287
-- ryo.TargetPublicInitialView
open Finset SimpleGraph
open scoped Classical
namespace ryo.Planar.TargetChoice
open ryo.Planar.BagState

private theorem official_adj_iff_public {n : ℕ} (g : AtlasA.Graph n)
    (hg : AtlasA.simple g) (x y : Fin n) :
    (ryo.PlaneDrawingBridge.graph g).Adj x y ↔ g x y = true := by
  rw [ryo.PlaneDrawingBridge.graph, SimpleGraph.fromRel_adj]
  constructor
  · rintro ⟨_, h | h⟩
    · exact h
    · simpa [hg.2 x y] using h
  · intro h
    refine ⟨?_, Or.inl h⟩
    intro hxy
    subst y
    simp [hg.1 x] at h

/-- Use one witness for the official nearRoot relation to obtain both the
initial physical view and all smaller-radius walk comparisons. -/
theorem initial_view_and_all_inner_walk_of_official_witness
    {n r : ℕ} (g g' : AtlasA.Graph n)
    (hg : AtlasA.simple g) (hg' : AtlasA.simple g')
    (u v : Fin n) (σ : Equiv.Perm (Fin n))
    (hroot : σ u = v)
    (hball : ∀ x, TCS500.Full.D.inBall g (r+1) u x ↔
      TCS500.Full.D.inBall g' (r+1) v (σ x))
    (hadj : ∀ x y, TCS500.Full.D.inBall g (r+1) u x →
      TCS500.Full.D.inBall g (r+1) u y →
      g x y = g' (σ x) (σ y)) :
    PhysicalViewOn (initial (ryo.PlaneDrawingBridge.graph g))
      (initial (ryo.PlaneDrawingBridge.graph g')) σ σ
      (supportRootDomain
        (initial (ryo.PlaneDrawingBridge.graph g)) r u) ∧
    (∀ x, σ x ∈ supportRootDomain
        (initial (ryo.PlaneDrawingBridge.graph g')) r (σ u) ↔
      x ∈ supportRootDomain
        (initial (ryo.PlaneDrawingBridge.graph g)) r u) ∧
    (∀ d, d ≤ r → ∀ w,
      ryo.StableTargets.within (ryo.PlaneDrawingBridge.graph g) d u w ↔
      ryo.StableTargets.within (ryo.PlaneDrawingBridge.graph g') d
        (σ u) (σ w)) := by
  classical
  let G := ryo.PlaneDrawingBridge.graph g
  let G' := ryo.PlaneDrawingBridge.graph g'
  have hball' (w : Fin n) :
      ryo.StableTargets.within G (r+1) u w ↔
      ryo.StableTargets.within G' (r+1) (σ u) (σ w) := by
    rw [hroot]
    exact (official_inBall_iff_simple_within g hg (r+1) u w).symm.trans
      ((hball w).trans (official_inBall_iff_simple_within g' hg' (r+1) v (σ w)))
  have hadj' (x y : Fin n)
      (hx : ryo.StableTargets.within G (r+1) u x)
      (hy : ryo.StableTargets.within G (r+1) u y) :
      G'.Adj (σ x) (σ y) ↔ G.Adj x y := by
    have hx' := (official_inBall_iff_simple_within g hg (r+1) u x).2 hx
    have hy' := (official_inBall_iff_simple_within g hg (r+1) u y).2 hy
    rw [official_adj_iff_public g' hg', official_adj_iff_public g hg]
    simpa only [hadj x y hx' hy']
  have hlocal := local_edges_of_nearRoot_ball G G' σ u hball' hadj'
  have hwalk (d : ℕ) (hd : d ≤ r) (w : Fin n) :
      ryo.StableTargets.within G d u w ↔
      ryo.StableTargets.within G' d (σ u) (σ w) := by
    apply within_equiv_of_local_edges G G' σ u w
    intro x y hx
    apply hlocal.1 x y
    exact hx.elim
      (fun h => Or.inl (ryo.StableTargets.within_mono h hd))
      (fun h => Or.inr (ryo.StableTargets.within_mono h hd))
  have V := initial_physical_view_of_nearRoot_witness g g' hg hg'
    u v σ hroot hball hadj
  have hW : (Finset.univ.filter fun w => TCS500.Full.D.inBall g r u w) =
      supportRootDomain (initial G) r u := by
    ext w
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [official_inBall_iff_simple_within g hg,
      mem_supportRootDomain_iff]
    simp [initial, G]
  rw [hW] at V
  have hdom := V.singleton_supportRootDomain_transport
    (by intro x; rfl) (by intro x; rfl) u
    (by intro x; simp [mem_supportRootDomain_iff, initial, G])
    (hwalk r le_rfl)
  exact ⟨V, hdom, hwalk⟩

end ryo.Planar.TargetChoice
end Unit287
section Unit289
-- ryo.TargetPublicHistoryLocalView
set_option maxHeartbeats 1200000

open Finset SimpleGraph
open scoped Classical BigOperators
namespace ryo.Planar.TargetChoice
open ryo.Planar.BagState

noncomputable def publicOuterRadius (n : ℕ) (ρ : ℝ) (hρ : 0 < ρ)
    (i q : ℕ) : ℕ :=
  q + (nextPublicBounds n ρ hρ (publicBounds n ρ hρ i)).diameter +
    (5*5^(choosePublicRoundNumerics ρ hρ
      (publicBounds n ρ hρ i).degree).radiusCount+8)*
      ((publicBounds n ρ hρ i).diameter+1)

noncomputable def publicFutureRadius (n : ℕ) (ρ : ℝ) (hρ : 0 < ρ)
    (i : ℕ) : (k q : ℕ) → ℕ
  | 0, q => q
  | k + 1, q => publicOuterRadius n ρ hρ i
      (publicFutureRadius n ρ hρ (i+1) k q)

noncomputable def publicBackwardRadius (n : ℕ) (ρ : ℝ) (hρ : 0 < ρ)
    (N q i : ℕ) : ℕ :=
  publicFutureRadius n ρ hρ i (N-i) q

theorem publicOuterRadius_order_free (n n' : ℕ) (ρ : ℝ) (hρ : 0 < ρ)
    (i q : ℕ) :
    publicOuterRadius n ρ hρ i q = publicOuterRadius n' ρ hρ i q := by
  unfold publicOuterRadius
  rw [publicBounds_order_free n n' ρ hρ i,
    nextPublicBounds_order_free n n' ρ hρ]

theorem publicFutureRadius_order_free (n n' : ℕ) (ρ : ℝ) (hρ : 0 < ρ)
    (i k q : ℕ) :
    publicFutureRadius n ρ hρ i k q = publicFutureRadius n' ρ hρ i k q := by
  induction k generalizing i with
  | zero => rfl
  | succ k ih =>
      simp only [publicFutureRadius]
      rw [ih (i+1), publicOuterRadius_order_free]

theorem publicBackwardRadius_order_free (n n' : ℕ) (ρ : ℝ) (hρ : 0 < ρ)
    (N q i : ℕ) :
    publicBackwardRadius n ρ hρ N q i =
      publicBackwardRadius n' ρ hρ N q i := by
  unfold publicBackwardRadius
  exact publicFutureRadius_order_free n n' ρ hρ i (N-i) q

noncomputable def publicUniformRadius (ρ : ℝ) (hρ : 0 < ρ)
    (N q : ℕ) : ℕ :=
  publicBackwardRadius 0 ρ hρ N q 0 + 1

theorem publicUniformRadius_eq (n : ℕ) (ρ : ℝ) (hρ : 0 < ρ)
    (N q : ℕ) :
    publicUniformRadius ρ hρ N q =
      publicBackwardRadius n ρ hρ N q 0 + 1 := by
  rw [publicUniformRadius, publicBackwardRadius_order_free 0 n]

theorem publicBackwardRadius_terminal (n : ℕ) (ρ : ℝ) (hρ : 0 < ρ)
    (N q : ℕ) : publicBackwardRadius n ρ hρ N q N = q := by
  simp [publicBackwardRadius, publicFutureRadius]

theorem publicBackwardRadius_step (n : ℕ) (ρ : ℝ) (hρ : 0 < ρ)
    (N q i : ℕ) (hi : i < N) :
    publicBackwardRadius n ρ hρ N q i =
      publicOuterRadius n ρ hρ i
        (publicBackwardRadius n ρ hρ N q (i+1)) := by
  unfold publicBackwardRadius
  rw [show N-i = N-(i+1)+1 by omega, publicFutureRadius]

theorem publicBackwardRadius_le_initial (n : ℕ) (ρ : ℝ) (hρ : 0 < ρ)
    (N q i : ℕ) (hi : i ≤ N) :
    publicBackwardRadius n ρ hρ N q i ≤
      publicBackwardRadius n ρ hρ N q 0 := by
  induction i with
  | zero => exact le_rfl
  | succ i ih =>
      have hs := publicBackwardRadius_step n ρ hρ N q i (by omega)
      have hle : publicBackwardRadius n ρ hρ N q (i+1) ≤
          publicBackwardRadius n ρ hρ N q i := by
        rw [hs]
        unfold publicOuterRadius
        omega
      exact hle.trans (ih (by omega))

/-- Transport the physical rooted view through every actual public history.
The radii are supplied as a common backward schedule, whose construction is
separate from this induction. -/
theorem public_history_local_views_of_radius_schedule
    {n N : ℕ} (g g' : AtlasA.Graph n)
    (hg : AtlasA.simple g) (hg' : AtlasA.simple g')
    (ρ : ℝ) (hρ : 0 < ρ)
    (P : ∀ i, PublicHistory.Hist (publicSeed n ρ hρ) i →
      PublicPhysicalData g (publicBounds n ρ hρ i))
    (P' : ∀ i, PublicHistory.Hist (publicSeed n ρ hρ) i →
      PublicPhysicalData g' (publicBounds n ρ hρ i))
    (hzero : P 0 PUnit.unit = initialPublicPhysicalData g)
    (hzero' : P' 0 PUnit.unit = initialPublicPhysicalData g')
    (hInv : ∀ i (h : PublicHistory.Hist (publicSeed n ρ hρ) i)
      (a : publicSeed n ρ hρ i),
      publicOutputInvariant ρ hρ (publicBounds n ρ hρ i) g
        (P i h).round.state a (P (i+1) (h,a)).round.state)
    (hInv' : ∀ i (h : PublicHistory.Hist (publicSeed n ρ hρ) i)
      (a : publicSeed n ρ hρ i),
      publicOutputInvariant ρ hρ (publicBounds n ρ hρ i) g'
        (P' i h).round.state a (P' (i+1) (h,a)).round.state)
    (R : ℕ → ℕ)
    (hR : ∀ i, i < N →
      R i = R (i+1) +
        (nextPublicBounds n ρ hρ (publicBounds n ρ hρ i)).diameter +
        (5*5^(choosePublicRoundNumerics ρ hρ
          (publicBounds n ρ hρ i).degree).radiusCount+8)*
          ((publicBounds n ρ hρ i).diameter+1))
    (hbound : ∀ i, i ≤ N → R i ≤ R 0)
    (u v : Fin n)
    (hne : TCS500.Full.D.nearRoot g g' (R 0 + 1) u v) :
    ∃ σ : Equiv.Perm (Fin n), σ u = v ∧
      (∀ r ≤ R 0, ∀ x, ryo.StableTargets.within (ryo.PlaneDrawingBridge.graph g) r u x ↔
        ryo.StableTargets.within (ryo.PlaneDrawingBridge.graph g') r (σ u) (σ x)) ∧
      ∀ i, i ≤ N →
        ∀ h : PublicHistory.Hist (publicSeed n ρ hρ) i,
          ∃ τ : Equiv.Perm (Fin n),
            PhysicalViewOn (P i h).round.state (P' i h).round.state σ τ
              (supportRootDomain (P i h).round.state (R i) u) ∧
            (∀ x, τ x ∈ supportRootDomain (P' i h).round.state
                (R i) (σ u) ↔
              x ∈ supportRootDomain (P i h).round.state (R i) u) := by
  obtain ⟨σ, hroot, hball, hadj⟩ := hne
  obtain ⟨Vzero, hdomZero, hwalk⟩ :=
    initial_view_and_all_inner_walk_of_official_witness
      g g' hg hg' u v σ hroot hball hadj
  refine ⟨σ, hroot, hwalk, ?_⟩
  intro i
  induction i with
  | zero =>
      intro hi h
      cases h
      refine ⟨σ, ?_, ?_⟩
      · simpa only [hzero, hzero', initialPublicPhysicalData,
          initialRoundData] using Vzero
      · simpa only [hzero, hzero', initialPublicPhysicalData,
          initialRoundData] using hdomZero
  | succ i ih =>
      intro hi h
      obtain ⟨h, a⟩ := h
      obtain ⟨τ, V, hdom⟩ := ih (by omega) h
      have hstep := hR i (by omega)
      have hwalkOuter (d : ℕ)
          (hd : d ≤ R (i+1) +
            (nextPublicBounds n ρ hρ (publicBounds n ρ hρ i)).diameter +
            (5*5^(choosePublicRoundNumerics ρ hρ
              (publicBounds n ρ hρ i).degree).radiusCount+8)*
              ((publicBounds n ρ hρ i).diameter+1)) (w : Fin n) :
          ryo.StableTargets.within
            (ryo.PlaneDrawingBridge.graph g) d u w ↔
          ryo.StableTargets.within
            (ryo.PlaneDrawingBridge.graph g') d (σ u) (σ w) :=
        hwalk d (by calc
          d ≤ R i := by simpa only [hstep] using hd
          _ ≤ R 0 := hbound i (by omega)) w
      have VOld : PhysicalViewOn (P i h).round.state (P' i h).round.state
          σ τ (supportRootDomain (P i h).round.state
            (R (i+1) +
              (nextPublicBounds n ρ hρ (publicBounds n ρ hρ i)).diameter +
              (5*5^(choosePublicRoundNumerics ρ hρ
                (publicBounds n ρ hρ i).degree).radiusCount+8)*
                ((publicBounds n ρ hρ i).diameter+1)) u) := by
        simpa only [hstep] using V
      have hdomOld : ∀ x, τ x ∈ supportRootDomain (P' i h).round.state
          (R (i+1) +
            (nextPublicBounds n ρ hρ (publicBounds n ρ hρ i)).diameter +
            (5*5^(choosePublicRoundNumerics ρ hρ
              (publicBounds n ρ hρ i).degree).radiusCount+8)*
              ((publicBounds n ρ hρ i).diameter+1)) (σ u) ↔
          x ∈ supportRootDomain (P i h).round.state
          (R (i+1) +
            (nextPublicBounds n ρ hρ (publicBounds n ρ hρ i)).diameter +
            (5*5^(choosePublicRoundNumerics ρ hρ
              (publicBounds n ρ hρ i).degree).radiusCount+8)*
              ((publicBounds n ρ hρ i).diameter+1)) u := by
        simpa only [hstep] using hdom
      exact public_scheduled_output_view g g' ρ hρ
        (publicBounds n ρ hρ i) (P i h) (P' i h) a
        (P (i+1) (h,a)) (P' (i+1) (h,a))
        (hInv i h a) (hInv' i h a) σ τ u
        hwalkOuter VOld hdomOld

/-- The actual joint public-history cost from the physical construction. -/
def publicHistoryCost {n : ℕ} (g : AtlasA.Graph n)
    (ρ : ℝ) (hρ : 0 < ρ) (N : ℕ)
    (P : ∀ i, PublicHistory.Hist (publicSeed n ρ hρ) i →
      PublicPhysicalData g (publicBounds n ρ hρ i)) : Prop :=
  (∑ i ∈ Finset.range N,
    ∑ h ∈ PublicHistory.allHist (publicSeed n ρ hρ) (i + 1),
      PublicHistory.weight (publicSeed n ρ hρ)
        (fun j u => jointSeedWeight u) (i + 1) h *
      publicPhysicalCost (P i h.1).round.state (P (i + 1) h).round.state) +
    (∑ h ∈ PublicHistory.allHist (publicSeed n ρ hρ) N,
      PublicHistory.weight (publicSeed n ρ hρ)
        (fun j u => jointSeedWeight u) N h *
      residualCount (P N h).round) ≤
    (N : ℝ) * (6 * ρ * originalMass g) +
      (15 / 16 : ℝ) ^ N * residualCount (initialRoundData g)

end ryo.Planar.TargetChoice
end Unit289
section Unit290
-- ryo.TargetPublicCanonicalHistory
/-! Choose one physical history for each input graph before comparing roots
or another graph. This is the graphwise quantifier order needed by a shared
random rule. -/

open scoped Classical
namespace ryo.Planar.TargetChoice

noncomputable def canonicalPublicHistory
    {n : ℕ} (g : AtlasA.Graph n)
    (hg : AtlasA.simple g) (hp : AtlasA.plane g)
    (ρ : ℝ) (hρ : 0 < ρ) (N : ℕ) :
    ∀ i, PublicHistory.Hist (publicSeed n ρ hρ) i →
      PublicPhysicalData g (publicBounds n ρ hρ i) :=
  Classical.choose (exists_public_physical_history_bound g hg hp ρ hρ N)

theorem canonicalPublicHistory_initial
    {n : ℕ} (g : AtlasA.Graph n)
    (hg : AtlasA.simple g) (hp : AtlasA.plane g)
    (ρ : ℝ) (hρ : 0 < ρ) (N : ℕ) :
    canonicalPublicHistory g hg hp ρ hρ N 0 PUnit.unit =
      initialPublicPhysicalData g := by
  exact (Classical.choose_spec
    (exists_public_physical_history_bound g hg hp ρ hρ N)).1

theorem canonicalPublicHistory_invariant
    {n : ℕ} (g : AtlasA.Graph n)
    (hg : AtlasA.simple g) (hp : AtlasA.plane g)
    (ρ : ℝ) (hρ : 0 < ρ) (N : ℕ)
    (i : ℕ) (h : PublicHistory.Hist (publicSeed n ρ hρ) i)
    (a : publicSeed n ρ hρ i) :
    publicOutputInvariant ρ hρ (publicBounds n ρ hρ i) g
      (canonicalPublicHistory g hg hp ρ hρ N i h).round.state a
      (canonicalPublicHistory g hg hp ρ hρ N (i+1) (h,a)).round.state := by
  exact (Classical.choose_spec
    (exists_public_physical_history_bound g hg hp ρ hρ N)).2.1 i h a

theorem canonicalPublicHistory_cost
    {n : ℕ} (g : AtlasA.Graph n)
    (hg : AtlasA.simple g) (hp : AtlasA.plane g)
    (ρ : ℝ) (hρ : 0 < ρ) (N : ℕ) :
    publicHistoryCost g ρ hρ N
      (canonicalPublicHistory g hg hp ρ hρ N) := by
  exact (Classical.choose_spec
    (exists_public_physical_history_bound g hg hp ρ hρ N)).2.2

end ryo.Planar.TargetChoice
end Unit290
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

end ryo.Planar.TargetPrivateCandidateSlots
end Unit295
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

theorem vertexMass_transport_local
    {V W : Type*} [Fintype V] [DecidableEq V]
    [Fintype W] [DecidableEq W]
    (f : V ≃ W) (μ : V → ℝ) (μ' : W → ℝ) (P : Finset V)
    (hμ : ∀ v ∈ P, μ' (f v) = μ v) :
    vertexMass μ P = vertexMass μ' (P.image f) := by
  unfold vertexMass
  rw [Finset.sum_image]
  · exact Finset.sum_congr rfl (fun v hv => (hμ v hv).symm)
  · exact fun _ _ _ _ h => f.injective h

end ryo.Planar.TargetPrivateBoundaryTransport
end Unit301
section Unit302
-- ryo.TargetPrivateRootBoundary
/-! Boundary-cost transport from an exact physical root view. -/
namespace ryo.Planar.TargetChoice

open scoped Classical
open ryo.Planar.BagState
open ryo.Planar.BoundedConflict
open ryo.Planar.TargetPrivateBoundaryTransport
open ryo.Planar.TargetPrivateCandidateLocality

/-- A quotient-graph ball around an inspected active bag remains inside an
order-independent larger original-support root domain. -/
theorem quotient_ball_subset_supportRootDomain
    {n : ℕ} {G : SimpleGraph (Fin n)} (S : State G)
    (L q R : ℕ) (root x : Fin n)
    (hdiam : ∀ z ∈ S.active,
      ∀ a b : (S.support z : Set (Fin n)),
        ∃ p : (G.induce (S.support z : Set (Fin n))).Walk a b,
          p.length ≤ L)
    (hself : ∀ z ∈ S.active, z ∈ S.support z)
    (hx : x ∈ supportRootDomain S q root) :
    iterNbr (quotient S.H S.active S.bag) R {x} ⊆
      supportRootDomain S (q + (R+1)*(L+1)) root := by
  let J := quotient S.H S.active S.bag
  let A := S.auxiliary ⊔ J
  have hstart := (mem_supportRootDomain_iff S q root x).mp hx
  have hreach : ∀ r (y : Fin n), y ∈ iterNbr J r {x} →
      ryo.StableTargets.within A r x y ∧ y ∈ S.active := by
    intro r
    induction r with
    | zero =>
      intro y hy
      have hyx : y = x := by simpa [iterNbr] using hy
      subst y
      exact ⟨ryo.StableTargets.within_refl A x, hstart.1⟩
    | succ r ih =>
      intro y hy
      change y ∈ closedNbr J (iterNbr J r {x}) at hy
      rcases Finset.mem_union.mp hy with hy | hy
      · obtain ⟨hnear, hactive⟩ := ih y hy
        exact ⟨ryo.StableTargets.within_mono hnear (Nat.le_succ r),
          hactive⟩
      · obtain ⟨z, hz, hzy⟩ := Finset.mem_biUnion.mp hy
        obtain ⟨hnear, _⟩ := ih z hz
        have hAdj : J.Adj z y := (Finset.mem_filter.mp hzy).2
        have hA : A.Adj z y := Or.inr hAdj
        have hactive : y ∈ S.active := by
          change z ≠ y ∧ z ∈ S.active ∧ y ∈ S.active ∧
            (∃ a ∈ S.bag z, ∃ b ∈ S.bag y, S.H.Adj a b) at hAdj
          exact hAdj.2.2.1
        exact ⟨ryo.StableTargets.within_add hnear
          (ryo.StableTargets.within_adj hA), hactive⟩
  intro y hy
  obtain ⟨hwithin, hyactive⟩ := hreach R y hy
  apply (mem_supportRootDomain_iff S _ root y).mpr
  refine ⟨hyactive, y, hself y hyactive, ?_⟩
  exact augmented_support_within_original_ball S L q R hdiam
    root x y hstart.1 hwithin hstart.2 y (hself y hyactive)

end ryo.Planar.TargetChoice
end Unit302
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

theorem physicalView_restrict
    {n : ℕ} {G G' : SimpleGraph (Fin n)}
    {S : State G} {S' : State G'}
    {σ τ : Equiv.Perm (Fin n)}
    {W W' : Finset (Fin n)}
    (V : PhysicalViewOn S S' σ τ W) (hWW' : W' ⊆ W) :
    PhysicalViewOn S S' σ τ W' :=
  { active := fun a ha => V.active a (hWW' ha)
    bag := fun a ha => V.bag a (hWW' ha)
    support := fun a ha => V.support a (hWW' ha)
    marked := fun a ha b hb => V.marked a (hWW' ha) b (hWW' hb)
    surviving := fun a ha b hb x hx y hy =>
      V.surviving a (hWW' ha) b (hWW' hb) x hx y hy
    mass := fun a ha => V.mass a (hWW' ha) }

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

theorem restricted_quotient_adj_local
    {n : ℕ} {G G' : SimpleGraph (Fin n)}
    {S : State G} {S' : State G'}
    {σ τ : Equiv.Perm (Fin n)} {W : Finset (Fin n)}
    (V : PhysicalViewOn S S' σ τ W)
    (U U' : Finset (Fin n))
    (hU : U ⊆ S.active) (hU' : U' ⊆ S'.active)
    (hUeq : ∀ a ∈ W, τ a ∈ U' ↔ a ∈ U)
    {a z : Fin n} (ha : a ∈ W) (hz : z ∈ W) :
    (quotient S'.H U' S'.bag).Adj (τ a) (τ z) ↔
      (quotient S.H U S.bag).Adj a z := by
  rw [quotient_restrict_adj_iff S U hU,
    quotient_restrict_adj_iff S' U' hU']
  exact and_congr (V.quotient_adj ha hz) (and_congr (hUeq a ha) (hUeq z hz))

theorem restrictedMass_local
    {n : ℕ} {G G' : SimpleGraph (Fin n)}
    {S : State G} {S' : State G'}
    {σ τ : Equiv.Perm (Fin n)} {W : Finset (Fin n)}
    (V : PhysicalViewOn S S' σ τ W)
    (U U' : Finset (Fin n))
    (hUeq : ∀ a ∈ W, τ a ∈ U' ↔ a ∈ U)
    (a : Fin n) (ha : a ∈ W) :
    restrictedMass S' U' (τ a) = restrictedMass S U a := by
  simp only [restrictedMass]
  by_cases h : a ∈ U
  · have h' := (hUeq a ha).2 h
    simp [h, h', V.mass a ha]
  · have h' : τ a ∉ U' := fun ht => h ((hUeq a ha).1 ht)
    simp [h, h']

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

end ryo.Planar.TargetPrivateResidualStep
end Unit312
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
section EdgeCount
open TCS500.Full.D
open scoped Classical

namespace ryo.Planar
noncomputable section

variable {n : ℕ}

/-- Count one copy of each pair, in the order used by `differentEdges`. -/
def pairs (P : Fin n → Fin n → Prop) : Finset (Fin n × Fin n) :=
  Finset.univ.filter fun p => p.1 < p.2 ∧ P p.1 p.2

theorem mem_pairs (P : Fin n → Fin n → Prop) (p : Fin n × Fin n) :
    p ∈ pairs P ↔ p.1 < p.2 ∧ P p.1 p.2 := by
  simp only [pairs, Finset.mem_filter, Finset.mem_univ, true_and]

theorem diff_eq (G H : UG n) :
    differentEdges G H = (pairs fun i j => G i j ≠ H i j).card := by
  unfold differentEdges countTrue
  apply congrArg Finset.card
  apply Finset.ext
  intro p
  simp only [pairs, Finset.mem_filter]
end
end ryo.Planar
end EdgeCount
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

private theorem deleted_edge_unmarked
    {n : ℕ} {G : SimpleGraph (Fin n)}
    (S : State G) (e : Sym2 (Fin n))
    (he : e ∈ S.H.edgeFinset \ (finalMarkedCut S).H.edgeFinset) :
    S.UnmarkedCrossEdge e.out.1 e.out.2 := by
  let K : Set (Sym2 (Fin n)) :=
    {z | z ∈ (quotient S.H S.active S.bag).edgeSet ∧
      z ∉ S.marked.edgeSet}
  have heH : e ∈ S.H.edgeSet := by
    exact SimpleGraph.mem_edgeFinset.mp (Finset.mem_sdiff.mp he).1
  have hnotnew : e ∉ (S.H.deleteEdges (cutLinksEdges S K)).edgeSet := by
    have hgraph : (finalMarkedCut S).H =
        S.H.deleteEdges (cutLinksEdges S K) := rfl
    have h := (Finset.mem_sdiff.mp he).2
    rw [hgraph] at h
    simpa only [SimpleGraph.mem_edgeFinset] using h
  have hecut : e ∈ cutLinksEdges S K := by
    simp only [SimpleGraph.edgeSet_deleteEdges, Set.mem_sdiff] at hnotnew
    by_contra h
    exact hnotnew ⟨heH,h⟩
  obtain ⟨a,b,habK,ha,hb,u,hu,v,hv,heq⟩ := hecut
  have hab : (quotient S.H S.active S.bag).Adj a b :=
    (SimpleGraph.mem_edgeSet _).mp habK.1
  have hnmark : ¬ S.marked.Adj a b := by
    intro h
    exact habK.2 ((SimpleGraph.mem_edgeSet _).mpr h)
  have huv : S.H.Adj u v := by
    apply (SimpleGraph.mem_edgeSet _).mp
    rw [← heq]
    exact heH
  have hsym : s(e.out.1,e.out.2) = s(u,v) := by
    exact e.out_eq.trans heq
  rcases Sym2.eq_iff.mp hsym with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
  · subst u
    subst v
    exact ⟨huv,a,b,ha,hb,hab.1,hu,hv,hnmark⟩
  · subst u
    subst v
    exact ⟨huv.symm,b,a,hb,ha,hab.1.symm,hv,hu,
      fun h => hnmark h.symm⟩

/-- The final cleanup charges each removed undirected edge to one
ordered residual witness. -/
theorem finalMarkedCut_edge_loss_le_residual
    {n : ℕ} {G : SimpleGraph (Fin n)} (S : State G) :
    (((S.H.edgeFinset \
      (finalMarkedCut S).H.edgeFinset).card : ℕ) : ℝ) ≤
      ∑ e : Fin n × Fin n,
        if S.UnmarkedCrossEdge e.1 e.2 then (1 : ℝ) else 0 := by
  classical
  let E := S.H.edgeFinset \
    (finalMarkedCut S).H.edgeFinset
  let F : Finset (Fin n × Fin n) :=
    Finset.univ.filter (fun z => S.UnmarkedCrossEdge z.1 z.2)
  have hmaps : Set.MapsTo (fun e : Sym2 (Fin n) => e.out) (E : Set (Sym2 (Fin n)))
      (F : Set (Fin n × Fin n)) := by
    intro e he
    simp only [Finset.mem_coe, F, Finset.mem_filter,
      Finset.mem_univ, true_and]
    exact deleted_edge_unmarked S e he
  have hinj : (E : Set (Sym2 (Fin n))).InjOn (fun e => e.out) := by
    intro e he f hf h
    calc
      e = s(e.out.1, e.out.2) := e.out_eq.symm
      _ = s(f.out.1, f.out.2) := congrArg (fun z => s(z.1,z.2)) h
      _ = f := f.out_eq
  have hcard : E.card ≤ F.card :=
    Finset.card_le_card_of_injOn (fun e : Sym2 (Fin n) => e.out) hmaps hinj
  have hsum : (F.card : ℝ) =
      ∑ e : Fin n × Fin n,
        if S.UnmarkedCrossEdge e.1 e.2 then (1 : ℝ) else 0 := by
    simp only [F, Finset.sum_boole]
  exact (Nat.cast_le.mpr hcard).trans_eq hsum

theorem finalMarkedCut_edge_loss_le_residualCount
    {n : ℕ} {g : AtlasA.Graph n} (R : RoundData g) :
    (((R.state.H.edgeFinset \
      (finalMarkedCut R.state).H.edgeFinset).card : ℕ) : ℝ) ≤
      residualCount R :=
  finalMarkedCut_edge_loss_le_residual R.state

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

theorem finalHeavyCut_light_cost_le
    {n : ℕ}
    (g : AtlasA.Graph n) (hg : AtlasA.simple g) (hp : AtlasA.plane g)
    (R : RoundData g) (τ : ℝ) (hτ : 0 ≤ τ) :
    (((finalMarkedCut R.state).H.edgeFinset \
      (finalHeavyCut R.state τ).H.edgeFinset).card : ℝ) ≤
      2 * τ * ((3 * 2 ^ (2 * (R.degreeBound + 1)) + R.degreeBound : ℕ) : ℝ) *
        ∑ x ∈ R.state.active, (R.state.mass x : ℝ) := by
  have hdeg : ∀ x, (finalMarkedCut R.state).supportConflict.degree x ≤
      R.degreeBound := by
    intro x
    have hgraph : (finalMarkedCut R.state).supportConflict =
        R.state.supportConflict := by ext a b; rfl
    rw [hgraph]
    exact R.degree_le x
  have h := (finalMarkedCut R.state).official_light_cut_cost_le_of_conflict_degree
    g hg hp R.degreeBound hdeg τ hτ
  have hactive : (finalMarkedCut R.state).active = R.state.active := rfl
  rw [hactive] at h
  have hfin : (finalHeavyCut R.state τ).H.edgeFinset =
      ((finalMarkedCut R.state).cutLinks
        ((finalMarkedCut R.state).lightPairs τ)).H.edgeFinset := by
    ext e
    simp only [SimpleGraph.mem_edgeFinset]
    rfl
  rw [hfin]
  simpa only [finalMarkedCut_mass] using h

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

/-- The complete terminal cleanup is charged to the already budgeted
residual plus one final light-link charge. -/
theorem finalHeavyCut_cleanup_cost_le
    {n : ℕ} (g : AtlasA.Graph n)
    (hg : AtlasA.simple g) (hp : AtlasA.plane g)
    (R : RoundData g) (τ : ℝ) (hτ : 0 ≤ τ) :
    (((R.state.H.edgeFinset \
      (finalHeavyCut R.state τ).H.edgeFinset).card : ℕ) : ℝ) ≤
      residualCount R +
        2 * τ *
          ((3 * 2 ^ (2 * (R.degreeBound + 1)) + R.degreeBound : ℕ) : ℝ) *
          originalMass g := by
  have htri := card_sdiff_triangle
    R.state.H.edgeFinset (finalMarkedCut R.state).H.edgeFinset
    (finalHeavyCut R.state τ).H.edgeFinset
  have htriR :
      (((R.state.H.edgeFinset \
        (finalHeavyCut R.state τ).H.edgeFinset).card : ℕ) : ℝ) ≤
      (((R.state.H.edgeFinset \
        (finalMarkedCut R.state).H.edgeFinset).card : ℕ) : ℝ) +
      (((finalMarkedCut R.state).H.edgeFinset \
        (finalHeavyCut R.state τ).H.edgeFinset).card : ℕ) := by
    exact_mod_cast htri
  have hres := finalMarkedCut_edge_loss_le_residualCount R
  have hlight := finalHeavyCut_light_cost_le g hg hp R τ hτ
  have hm := R.state.total_active_mass_le_original
  have hfactor : 0 ≤ 2 * τ *
      ((3 * 2 ^ (2 * (R.degreeBound + 1)) + R.degreeBound : ℕ) : ℝ) := by
    positivity
  have hmass :
      2 * τ *
        ((3 * 2 ^ (2 * (R.degreeBound + 1)) + R.degreeBound : ℕ) : ℝ) *
        (∑ x ∈ R.state.active, (R.state.mass x : ℝ)) ≤
      2 * τ *
        ((3 * 2 ^ (2 * (R.degreeBound + 1)) + R.degreeBound : ℕ) : ℝ) *
        originalMass g := by
    exact mul_le_mul_of_nonneg_left (by simpa [originalMass] using hm) hfactor
  linarith

end ryo.Planar.TargetFinalMarkedCut
end Unit320
section Unit321
-- ryo.TargetFinalPublicHistory
/-! The terminal light-link cleanup uses the same public numerical
envelope for every graph and every public history. -/
namespace ryo.Planar.TargetChoice

open scoped Classical
open Finset
open ryo.Planar.TargetFinalMarkedCut

theorem canonical_finalHeavyCut_degree_uniform
    {n : ℕ} (g : AtlasA.Graph n)
    (hg : AtlasA.simple g) (hp : AtlasA.plane g)
    (ρ : ℝ) (hρ : 0 < ρ) (N : ℕ)
    (τ : ℝ) (hτ : 0 < τ)
    (h : PublicHistory.Hist (publicSeed n ρ hρ) N)
    (x : Fin n) :
    (finalHeavyCut
      (canonicalPublicHistory g hg hp ρ hρ N N h).round.state τ).marked.degree x ≤
      ⌈((2 ^ (publicBounds n ρ hρ N).exponent : ℕ) : ℝ) / τ⌉₊ := by
  let P := canonicalPublicHistory g hg hp ρ hρ N N h
  have hd := finalHeavyCut_marked_degree_uniform P.round τ hτ x
  rw [P.exponent_eq] at hd
  exact hd

/-- The same degree constant works across all input orders because the
public schedule's exponent is order independent. -/
theorem canonical_finalHeavyCut_degree_all_orders
    {n : ℕ} (g : AtlasA.Graph n)
    (hg : AtlasA.simple g) (hp : AtlasA.plane g)
    (ρ : ℝ) (hρ : 0 < ρ) (N : ℕ)
    (τ : ℝ) (hτ : 0 < τ)
    (h : PublicHistory.Hist (publicSeed n ρ hρ) N)
    (x : Fin n) :
    (finalHeavyCut
      (canonicalPublicHistory g hg hp ρ hρ N N h).round.state τ).marked.degree x ≤
      ⌈((2 ^ (publicBounds 0 ρ hρ N).exponent : ℕ) : ℝ) / τ⌉₊ := by
  have hbound := canonical_finalHeavyCut_degree_uniform
    g hg hp ρ hρ N τ hτ h x
  have hexp : (publicBounds n ρ hρ N).exponent =
      (publicBounds 0 ρ hρ N).exponent :=
    congrArg PublicBounds.exponent (publicBounds_order_free n 0 ρ hρ N)
  rw [hexp] at hbound
  exact hbound

/-- The final cleanup cost is averaged over the same public history law.
The residual term was already budgeted by `publicHistoryCost`. -/
theorem canonical_finalHeavyCut_expected_cost
    {n : ℕ} (g : AtlasA.Graph n)
    (hg : AtlasA.simple g) (hp : AtlasA.plane g)
    (ρ : ℝ) (hρ : 0 < ρ) (N : ℕ)
    (τ : ℝ) (hτ : 0 ≤ τ) :
    let P := canonicalPublicHistory g hg hp ρ hρ N
    let W := fun h : PublicHistory.Hist (publicSeed n ρ hρ) N =>
      PublicHistory.weight (publicSeed n ρ hρ)
        (fun j u => jointSeedWeight u) N h
    (∑ h ∈ PublicHistory.allHist (publicSeed n ρ hρ) N,
      W h *
        ((((P N h).round.state.H.edgeFinset \
          (finalHeavyCut (P N h).round.state τ).H.edgeFinset).card : ℕ) : ℝ)) ≤
      (∑ h ∈ PublicHistory.allHist (publicSeed n ρ hρ) N,
        W h * residualCount (P N h).round) +
      2 * τ *
        ((3 * 2 ^ (2 * ((publicBounds n ρ hρ N).degree + 1)) +
          (publicBounds n ρ hρ N).degree : ℕ) : ℝ) * originalMass g := by
  classical
  let Seed : ℕ → Type := publicSeed n ρ hρ
  let P := canonicalPublicHistory g hg hp ρ hρ N
  let W := fun h : PublicHistory.Hist Seed N =>
    PublicHistory.weight Seed (fun j u => jointSeedWeight u) N h
  let C : ℝ := 2 * τ *
    ((3 * 2 ^ (2 * ((publicBounds n ρ hρ N).degree + 1)) +
      (publicBounds n ρ hρ N).degree : ℕ) : ℝ) * originalMass g
  have hp0 : ∀ i (u : Seed i), 0 ≤ jointSeedWeight u := by
    intro i u
    let b := publicBounds n ρ hρ i
    let p := choosePublicRoundNumerics ρ hρ b.degree
    let req := ryo.Planar.BagRoundParameterChoice.required
      p.τ p.positiveThreshold b.degree p.windowCount (5 ^ p.radiusCount)
    let k : Fin p.windowCount → ℕ := fun j =>
      ryo.Planar.GapWindowChoice.exponent b.exponent req j
    let T : Fin p.windowCount → ℕ := fun j => p.windowCount * (2 * k j + 1)
    have hT : ∀ j, 0 < T j := fun j => Nat.mul_pos p.positiveWindows (by omega)
    exact (jointSeedWeight_pos p.positiveWindows p.positiveRadii hT u).le
  have hp1 : ∀ i, ∑ u : Seed i, jointSeedWeight u = 1 := by
    intro i
    let b := publicBounds n ρ hρ i
    let p := choosePublicRoundNumerics ρ hρ b.degree
    let req := ryo.Planar.BagRoundParameterChoice.required
      p.τ p.positiveThreshold b.degree p.windowCount (5 ^ p.radiusCount)
    let k : Fin p.windowCount → ℕ := fun j =>
      ryo.Planar.GapWindowChoice.exponent b.exponent req j
    let T : Fin p.windowCount → ℕ := fun j => p.windowCount * (2 * k j + 1)
    have hT : ∀ j, 0 < T j := fun j => Nat.mul_pos p.positiveWindows (by omega)
    exact jointSeedWeight_sum_one p.positiveWindows p.positiveRadii hT
  have hW0 (h : PublicHistory.Hist Seed N) : 0 ≤ W h :=
    PublicHistory.weight_nonneg Seed (fun j u => jointSeedWeight u) hp0 N h
  have hW1 : (∑ h ∈ PublicHistory.allHist Seed N, W h) = 1 :=
    PublicHistory.weight_sum_one Seed (fun j u => jointSeedWeight u) hp1 N
  have hpoint (h : PublicHistory.Hist Seed N) :
      ((((P N h).round.state.H.edgeFinset \
        (finalHeavyCut (P N h).round.state τ).H.edgeFinset).card : ℕ) : ℝ) ≤
      residualCount (P N h).round + C := by
    have hc := finalHeavyCut_cleanup_cost_le g hg hp (P N h).round τ hτ
    have hdeg : (P N h).round.degreeBound = (publicBounds n ρ hρ N).degree :=
      (P N h).degree_eq
    rw [hdeg] at hc
    exact hc
  dsimp only
  calc
    (∑ h ∈ PublicHistory.allHist Seed N,
      W h *
        ((((P N h).round.state.H.edgeFinset \
          (finalHeavyCut (P N h).round.state τ).H.edgeFinset).card : ℕ) : ℝ)) ≤
      ∑ h ∈ PublicHistory.allHist Seed N,
        W h * (residualCount (P N h).round + C) := by
      apply Finset.sum_le_sum
      intro h _
      exact mul_le_mul_of_nonneg_left (hpoint h) (hW0 h)
    _ = (∑ h ∈ PublicHistory.allHist Seed N,
          W h * residualCount (P N h).round) + C := by
      simp only [mul_add, Finset.sum_add_distrib]
      rw [← Finset.sum_mul, hW1, one_mul]

/-- The public per-round expected cost plus the entire terminal cleanup
has the same geometric residual budget and one final light-link charge. -/
theorem canonical_public_with_final_cleanup_bound
    {n : ℕ} (g : AtlasA.Graph n)
    (hg : AtlasA.simple g) (hp : AtlasA.plane g)
    (ρ : ℝ) (hρ : 0 < ρ) (N : ℕ)
    (τ : ℝ) (hτ : 0 ≤ τ) :
    let P := canonicalPublicHistory g hg hp ρ hρ N
    let W := fun (i : ℕ) (h : PublicHistory.Hist (publicSeed n ρ hρ) i) =>
      PublicHistory.weight (publicSeed n ρ hρ)
        (fun j u => jointSeedWeight u) i h
    (∑ i ∈ Finset.range N,
      ∑ h ∈ PublicHistory.allHist (publicSeed n ρ hρ) (i + 1),
        W (i + 1) h *
          publicPhysicalCost (P i h.1).round.state (P (i + 1) h).round.state) +
      (∑ h ∈ PublicHistory.allHist (publicSeed n ρ hρ) N,
        W N h *
          ((((P N h).round.state.H.edgeFinset \
            (finalHeavyCut (P N h).round.state τ).H.edgeFinset).card : ℕ) : ℝ)) ≤
      (N : ℝ) * (6 * ρ * originalMass g) +
        (15 / 16 : ℝ) ^ N * residualCount (initialRoundData g) +
        2 * τ *
          ((3 * 2 ^ (2 * ((publicBounds n ρ hρ N).degree + 1)) +
            (publicBounds n ρ hρ N).degree : ℕ) : ℝ) * originalMass g := by
  have hcost := canonicalPublicHistory_cost g hg hp ρ hρ N
  have hclean := canonical_finalHeavyCut_expected_cost
    g hg hp ρ hρ N τ hτ
  dsimp only [publicHistoryCost] at hcost
  dsimp only at hclean ⊢
  linarith

end ryo.Planar.TargetChoice
end Unit321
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

end ryo.Planar.TargetPrivateRemovedCharge
end Unit351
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

noncomputable def roundEdges (ε : ℝ) (d k : ℕ) (U : Finset (Active X))
    (label : Active X → VertexLabel d k) :=
  let J := (activeQuotient X).induce (↑U : Set (Active X))
  let S := selectedFamily (activeQuotient X) (mass X) ε d k U label
  Finset.univ.biUnion fun e : J.edgeFinset =>
    if ∃ P ∈ S, (e.val.out.1 ∈ P) ≠ (e.val.out.2 ∈ P)
    then pair X e.val.out.1.val e.val.out.2.val else ∅

noncomputable def accumulated (ε : ℝ) (d k : ℕ) :
    (r : ℕ) → History (Active X → VertexLabel d k) r → Finset (Sym2 (Fin n))
  | 0, _ => ∅
  | r + 1, h => accumulated ε d k r h.1 ∪ roundEdges X ε d k
      (residual (activeQuotient X) (mass X) ε d k r h.1) h.2

noncomputable def cleanup (U : Finset (Active X)) :=
  Finset.univ.biUnion fun z : Active X × Active X =>
    if z.1 ∈ U ∧ z.2 ∈ U ∧ (activeQuotient X).Adj z.1 z.2
    then pair X z.1 z.2 else ∅

noncomputable def deleted (ε : ℝ) (d k r : ℕ)
    (h : History (Active X → VertexLabel d k) r) :=
  accumulated X ε d k r h ∪ cleanup X (residual (activeQuotient X) (mass X) ε d k r h)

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

theorem event_subtype
    {n d : ℕ} {G : SimpleGraph (Fin n)}
    (S : State G) (U : Finset (Fin n)) (hU : U ⊆ S.active)
    (b : ℝ) (k : ℕ)
    (label : Fin n → VertexLabel d k)
    (v w : (↑U : Set (Fin n))) :
    event (quotient S.H U S.bag) (restrictedMass S U) b d k label v.val (fun P => w.val ∉ P) ↔
    event ((quotient S.H S.active S.bag).induce (↑U : Set (Fin n)))
      (fun x => (S.mass x.val : ℝ)) b d k (fun x => label x.val) v (fun P => w ∉ P) := by
  constructor
  · rintro ⟨P,hP,hvP,hwP,hsel⟩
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
    refine ⟨liftSet U P,hP', (mem_liftSet U P v).mpr hvP, mt (mem_liftSet U P w).mp hwP, ?_⟩
    exact (strictSelected_restricted_iff S U P hU hPsub b k label
      hPdata.1 hP).mp hsel
  · rintro ⟨Q,hQ,hvQ,hwQ,hsel⟩
    let P := Q.image Subtype.val
    have hPsub : P ⊆ U := by
      intro x hx
      obtain ⟨y,_,rfl⟩ := Finset.mem_image.mp hx
      exact y.2
    have hP := (eligible_subtype_image_iff S U hU Q b k).mp hQ
    have hvP : v.1 ∈ P := Finset.mem_image.mpr ⟨v,hvQ,rfl⟩
    have hPne : P.Nonempty := by
      exact ⟨v.1,hvP⟩
    refine ⟨P,hP,hvP,mt (inj_mem _ Subtype.val_injective Q w).mp hwQ,?_⟩
    have hiff := strictSelected_restricted_iff S U P hU hPsub b k
      label hPne hP
    apply hiff.mpr
    simpa only [P, liftSet_image U Q] using hsel

theorem selected_event (J : SimpleGraph V) (m : V → ℝ) (b : ℝ) (d k : ℕ)
    (U : Finset V) (l : V → VertexLabel d k) (x y : (↑U : Set V)) :
    (∃ P ∈ selectedFamily J m b d k U l, x ∈ P ∧ y ∉ P) ↔
    event (J.induce (↑U : Set V)) (m ∘ Subtype.val) b d k
      (l ∘ Subtype.val) x (fun P => y ∉ P) := by
  unfold selectedFamily
  simp only [Finset.mem_filter]
  constructor
  · rintro ⟨P, ⟨hp, ⟨_, hs⟩⟩, hx, hy⟩
    exact ⟨P, hp, hx, hy, hs⟩
  · rintro ⟨P, hp, hx, hy, hs⟩
    exact ⟨P, ⟨hp, ⟨⟨x,hx⟩, hs⟩⟩, hx, hy⟩

omit [Fintype W] in
theorem separation_image (J : SimpleGraph W) (m : W → ℝ) (f : V → W)
    (hf : Function.Injective f) (b : ℝ) (d k : ℕ) (l : W → VertexLabel d k)
    (U : Finset V) (x y : (↑U : Set V)) :
    (∃ P ∈ selectedFamily (J.comap f) (m ∘ f) b d k U (l ∘ f), x ∈ P ∧ y ∉ P) ↔
    event (J.induce (↑(U.image f) : Set W)) (m ∘ Subtype.val) b d k (l ∘ Subtype.val)
      ⟨f x.val, Finset.mem_image_of_mem _ x.property⟩
      (fun P => (⟨f y.val, Finset.mem_image_of_mem _ y.property⟩ : (↑(U.image f) : Set W)) ∉ P) := by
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
  refine (selected_event (J.comap f) (m ∘ f) b d k U (l ∘ f) x y).trans ?_
  exact event_iso ((J.comap f).induce (↑U : Set V)) (J.induce (↑(U.image f) : Set W))
    e ((m ∘ f) ∘ Subtype.val) (m ∘ Subtype.val) b d k ((l ∘ f) ∘ Subtype.val)
    (l ∘ Subtype.val) (fun _ _ => Iff.rfl) (fun _ => rfl) (fun _ => rfl)
    x (fun P => y ∉ P) (fun P => e y ∉ P)
    (fun P => (not_congr (inj_mem _ e.injective P y)).symm)

theorem active_separation {n : ℕ} {G : SimpleGraph (Fin n)} (S : State G)
    (b : ℝ) (d k : ℕ) (l : Fin n → VertexLabel d k) (U : Finset (Active S))
    (x y : (↑U : Set (Active S))) :
    let A := U.image Subtype.val
    (∃ P ∈ selectedFamily (activeQuotient S) (mass S) b d k U (fun a => l a.val),
      x ∈ P ∧ y ∉ P) ↔
    event (quotient S.H A S.bag) (restrictedMass S A) b d k l x.val.val
      (fun P => y.val.val ∉ P) := by
  intro A
  have hA : A ⊆ S.active := by
    intro a ha
    obtain ⟨z, _, rfl⟩ := Finset.mem_image.mp ha
    exact z.property
  exact (separation_image (quotient S.H S.active S.bag) (fun a => (S.mass a : ℝ))
    Subtype.val Subtype.val_injective b d k l U x y).trans
    (event_subtype S A hA b k l ⟨x.val.val, Finset.mem_image_of_mem _ x.property⟩
      ⟨y.val.val, Finset.mem_image_of_mem _ y.property⟩).symm

def separates {n : ℕ} {G : SimpleGraph (Fin n)} (S : State G) (b : ℝ) (d k : ℕ)
    (labels : ℕ → Fin n → VertexLabel d k) (t : ℕ) (v w : Fin n) : Prop :=
  let A := restrictedRounds S S.active b k labels t
  event (quotient S.H A S.bag) (restrictedMass S A) b d k (labels t) v (fun P => w ∉ P)

variable {n : ℕ} {G : SimpleGraph (Fin n)}

theorem split_iff (S : State G) (b : ℝ) (d k : ℕ)
    (l : ℕ → Fin n → VertexLabel d k) (t : ℕ) (v w : Fin n) :
    splitAtRound S b d k l t v w ↔ v ∈ restrictedRounds S S.active b k l t ∧
      w ∈ restrictedRounds S S.active b k l t ∧ separates S b d k l t v w := by
  let U := live S b d k l t
  have hu : U.image Subtype.val = restrictedRounds S S.active b k l t :=
    active_residual_image S b d k l t
  dsimp only [separates]
  rw [← hu]
  constructor
  · rintro ⟨x,y,rfl,rfl,h⟩
    exact ⟨Finset.mem_image_of_mem _ x.property, Finset.mem_image_of_mem _ y.property,
      (active_separation S b d k (l t) U x y).mp h⟩
  · rintro ⟨hv,hw,h⟩
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hv
    obtain ⟨c,hc,rfl⟩ := Finset.mem_image.mp hw
    exact ⟨⟨a,ha⟩,⟨c,hc⟩,rfl,rfl,(active_separation S b d k (l t) U ⟨a,ha⟩ ⟨c,hc⟩).mpr h⟩

end ryo.Planar.TargetActiveResidual433
end Unit356
section Unit357
-- ryo.TargetQuotientWindow433
namespace ryo.Planar.TargetQuotientWindow433
open scoped Classical
open SimpleGraph TargetPrivateCandidateTransport TargetPrivateBoundaryTransport
open TargetActiveResidual433 TargetPrivateLabelEquiv BoundedPartition
open ryo.StableTargets TargetHistogram

variable {V : Type*} [Fintype V] [DecidableEq V] {G J F H : SimpleGraph V}
    {x : V} {k d r : ℕ} {m m' : V → ℝ} {b : ℝ} {e : Equiv.Perm V}

theorem lift_walk (h : F ≤ G) {u v : V} (hw : within F r u v) : within G r u v := by
  obtain ⟨p,hp⟩ := hw
  exact ⟨p.map (Hom.ofLE h),by simpa using hp⟩

theorem eligible_diam (P : Finset V) (hp : P ∈ eligibleSets F (edgeBoundary F m) (vertexMass m) b k)
    {u v : V} (hu : u ∈ P) (hv : v ∈ P) : within F k u v := by
  simp only [eligibleSets,Finset.mem_filter,Finset.mem_univ,true_and] at hp
  obtain ⟨_,hsize,hconn,_⟩ := hp
  obtain ⟨p,h⟩ := hconn.exists_isPath ⟨u,hu⟩ ⟨v,hv⟩
  have hc : Fintype.card (P : Set V) = P.card := by simp
  have ha := h.length_lt
  rw [hc] at ha
  exact ⟨p.map (Embedding.induce (P : Set V)).toHom,(Walk.length_map _ p).le.trans (ha.le.trans hsize)⟩

structure Window (G J F H : SimpleGraph V) (m m' : V → ℝ) (e : Equiv.Perm V) (x : V) (r : ℕ) : Prop where
  sub : F ≤ G
  sub' : H ≤ J
  walk : ∀ i ≤ r, ∀ y, within G i x y ↔ within J i (e x) (e y)
  adj : ∀ a z, within G r x a → within G r x z → (F.Adj a z ↔ H.Adj (e a) (e z))
  mass : ∀ a, within G r x a → m' (e a) = m a

theorem Window.reverse (W : Window G J F H m m' e x r) :
    Window J G H F m' m e.symm (e x) r where
  sub := W.sub'
  sub' := W.sub
  walk := fun i hi y => by simpa using (W.walk i hi (e.symm y)).symm
  adj := fun a z ha hz => by
    simpa using (W.adj (e.symm a) (e.symm z)
      ((W.walk _ le_rfl _).mpr (by simpa using ha))
      ((W.walk _ le_rfl _).mpr (by simpa using hz))).symm
  mass := fun a ha => by
    simpa using (W.mass (e.symm a) ((W.walk _ le_rfl _).mpr (by simpa using ha))).symm

theorem Window.test (W : Window G J F H m m' e x (r+1))
    (P : Finset V) (hn : ∀ a ∈ P, within G r x a) :
    P ∈ eligibleSets F (edgeBoundary F m) (vertexMass m) b k ↔
      P.image e ∈ eligibleSets H (edgeBoundary H m') (vertexMass m') b k := by
  have inside (a : V) (ha : a ∈ P) := within_mono (hn a ha) (Nat.le_succ r)
  have nbr (a z : V) (ha : a ∈ P) (h : F.Adj a z ∨ H.Adj (e a) (e z)) :
      within G (r+1) x z := by
    rcases h with h|h
    · exact within_add (hn a ha) (within_adj (W.sub h))
    · exact (W.walk _ le_rfl _).mpr (within_add ((W.walk r (Nat.le_succ r) a).mp (hn a ha))
        (within_adj (W.sub' h)))
  have inc (a z : V) (hp : a ∈ P ∨ z ∈ P) (h : F.Adj a z ∨ H.Adj (e a) (e z)) :
      within G (r+1) x a ∧ within G (r+1) x z := by
    rcases hp with ha|hz
    · exact ⟨inside a ha,nbr a z ha h⟩
    · exact ⟨nbr z a hz (h.imp Adj.symm Adj.symm),inside z hz⟩
  apply eligible_candidate_image_iff
  · exact fun a ha z hz => W.adj a z (inside a ha) (inside z hz)
  · apply edgeBoundary_transport_local
    · intro a z hp
      by_cases h : F.Adj a z ∨ H.Adj (e a) (e z)
      · exact W.adj a z (inc a z hp h).1 (inc a z hp h).2
      · exact iff_of_false (mt Or.inl h) (mt Or.inr h)
    · intro a z h he
      have hp : a ∈ P ∨ z ∈ P := by by_contra! hh; exact he (by simp [hh])
      have hz := inc a z hp (Or.inl h)
      exact ⟨(W.mass a hz.1).symm,(W.mass z hz.2).symm⟩
  · exact vertexMass_transport_local e m m' P (fun a ha => W.mass a (inside a ha))

theorem Window.forward (W : Window G J F H m m' e x (r+k+k+1))
    (l l' : V → VertexLabel d k) (hl : ∀ z, within G (r+k+k+1) x z → l' (e z) = l z)
    (v : V) (hv : within G r x v) (R R' : Finset V → Prop)
    (hr : ∀ P, R P → R' (P.image e)) :
    event F m b d k l v R → event H m' b d k l' (e v) R' := by
  rintro ⟨P,hP,hvP,hR,hsel⟩
  have near (a : V) (ha : a ∈ P) : within G (r+k) x a :=
    within_add hv (lift_walk W.sub (eligible_diam P hP hvP ha))
  have hP' := (W.test (b := b) (k := k) P
    (fun a ha => within_mono (near a ha) (Nat.le_add_right _ _))).mp hP
  refine ⟨P.image e,hP',Finset.mem_image_of_mem _ hvP,hr P hR,?_⟩
  have reach (Q : Finset V) (hq : (P ∩ Q).Nonempty)
      (hh : Q ∈ eligibleSets F (edgeBoundary F m) (vertexMass m) b k ∨
        Q.image e ∈ eligibleSets H (edgeBoundary H m') (vertexMass m') b k) :
      ∀ z ∈ Q, within G (r+k+k) x z := by
    obtain ⟨a,ha⟩ := hq
    obtain ⟨haP,haQ⟩ := Finset.mem_inter.mp ha
    intro z hz
    rcases hh with hh|hh
    · exact within_add (near a haP) (lift_walk W.sub (eligible_diam Q hh haQ hz))
    · exact (W.walk _ (Nat.le_succ _) z).mpr
        (within_add ((W.walk (r+k) (by omega) a).mp (near a haP))
          (lift_walk W.sub' (eligible_diam _ hh (Finset.mem_image_of_mem _ haQ)
            (Finset.mem_image_of_mem _ hz))))
  refine (strictSelected_relabel_local e _ _ l l' P ⟨v,hvP⟩ hP ?_ ?_).mp hsel
  · intro Q hq
    exact ⟨fun hh => (W.test Q (reach Q hq (Or.inl hh))).mp hh,
      fun hh => (W.test Q (reach Q hq (Or.inr hh))).mpr hh⟩
  · exact fun Q hq hh z hz => hl z (within_mono (reach Q hq (Or.inl hh) z hz) (Nat.le_succ _))

theorem Window.events (W : Window G J F H m m' e x (r+k+k+1))
    (l l' : V → VertexLabel d k) (hl : ∀ z, within G (r+k+k+1) x z → l' (e z) = l z)
    (v : V) (hv : within G r x v) (R R' : Finset V → Prop)
    (hr : ∀ P, R P ↔ R' (P.image e)) :
    event F m b d k l v R ↔ event H m' b d k l' (e v) R' := by
  refine ⟨W.forward l l' hl v hv _ _ (fun P => (hr P).mp),?_⟩
  have rev := W.reverse.forward (b := b) l' l
    (fun z hz => by simpa using (hl (e.symm z) ((W.walk _ le_rfl _).mpr (by simpa using hz))).symm)
    (e v) ((W.walk r (by omega) _).mp hv) R' R (fun P h => (hr _).mpr (by
      simpa [Finset.image_image] using h))
  simpa using rev

end ryo.Planar.TargetQuotientWindow433
end Unit357
section Unit358
-- ryo.TargetQuotientRounds433
namespace ryo.Planar.TargetQuotientRounds433
open scoped Classical
open SimpleGraph TargetPrivateCandidateTransport TargetPrivateBoundaryTransport
open TargetActiveResidual433 TargetPrivateLabelEquiv BoundedPartition
open ryo.StableTargets TargetHistogram TargetChoice TargetQuotientWindow433
open BagState TargetPrivateRestrictedView

variable {n k d R t : ℕ} {G J : SimpleGraph (Fin n)} {S : State G} {T : State J}
  {σ e : Equiv.Perm (Fin n)} {x : Fin n} {l l' : ℕ → Fin n → VertexLabel d k}

structure View (S : State G) (T : State J) (σ e : Equiv.Perm (Fin n)) (x : Fin n)
    (R t : ℕ) (l l' : ℕ → Fin n → VertexLabel d k) : Prop where
  physical : PhysicalViewOn S T σ e (disk (base S) R x)
  walk : ∀ i ≤ R, ∀ z, within (base S) i x z ↔ within (base T) i (e x) (e z)
  labels : ∀ j < t, ∀ z, within (base S) R x z → l' j (e z) = l j z

theorem View.window (V : View S T σ e x R t l l') {q : ℕ} (hq : q ≤ R)
    (U U' : Finset (Fin n)) (hU : U ⊆ S.active) (hU' : U' ⊆ T.active)
    (he : ∀ z, within (base S) q x z → (e z ∈ U' ↔ z ∈ U)) :
    Window (base S) (base T) (quotient S.H U S.bag) (quotient T.H U' T.bag)
      (restrictedMass S U) (restrictedMass T U') e x q := by
  have view := physicalView_restrict (W' := disk (base S) q x) V.physical
    (fun _ hz => disk_mem.mpr (within_mono (disk_mem.mp hz) hq))
  have hu : ∀ a ∈ disk (base S) q x, e a ∈ U' ↔ a ∈ U :=
    fun a ha => he a (disk_mem.mp ha)
  exact ⟨quotient_mono_active S U hU, quotient_mono_active T U' hU',
    fun i hi => V.walk i (hi.trans hq),
    fun a z ha hz => (restricted_quotient_adj_local view U U' hU hU' hu
      (disk_mem.mpr ha) (disk_mem.mpr hz)).symm,
    fun a ha => restrictedMass_local view U U' hu a (disk_mem.mpr ha)⟩

theorem carrier (F : SimpleGraph (Fin n)) (m : Fin n → ℝ) (b : ℝ)
    (l : Fin n → VertexLabel d k) (v : Fin n) :
    selectedCarrier F m b k l v ↔ event F m b d k l v (fun _ => True) := by
  constructor
  · rintro ⟨P,hp,hv,hs⟩
    exact ⟨P,hp,hv,trivial,hs⟩
  · rintro ⟨P,hp,hv,_,hs⟩
    exact ⟨P,hp,hv,hs⟩

theorem View.rounds (V : View S T σ e x R t l l') (b : ℝ) (i q : ℕ) (hi : i ≤ t)
    (hq : q + i*(k+k+1) ≤ R) :
    ∀ z, within (base S) q x z →
      (e z ∈ restrictedRounds T T.active b k l' i ↔ z ∈ restrictedRounds S S.active b k l i) := by
  induction i generalizing q with
  | zero =>
    intro z hz
    exact V.physical.active z (disk_mem.mpr (within_mono hz (by omega)))
  | succ i ih =>
    rw [Nat.succ_mul] at hq
    have hr : q+k+k+1 ≤ R := by omega
    have H := ih (q+k+k+1) (by omega) (by omega)
    have W := V.window hr _ _ (restrictedRounds_subset_initial S S.active b k l i)
      (restrictedRounds_subset_initial T T.active b k l' i) H
    intro z hz
    have he := W.events (b := b) (l i) (l' i)
      (fun y hy => V.labels i hi y (within_mono hy hr)) z hz
      (fun _ => True) (fun _ => True) (fun _ => Iff.rfl)
    simp only [restrictedRounds,restrictedNextActive,Finset.mem_filter,carrier]
    exact and_congr (H z (within_mono hz (by omega))) (not_congr he.symm)

theorem View.split (V : View S T σ e x R t l l') (b : ℝ) (i q : ℕ) (hi : i < t)
    (hq : q + t*(k+k+1) ≤ R) (a z : Fin n)
    (ha : within (base S) q x a) (hz : within (base S) q x z) :
    splitAtRound S b d k l i a z ↔ splitAtRound T b d k l' i (e a) (e z) := by
  have hm := Nat.mul_le_mul_right (k+k+1) hi
  rw [Nat.succ_mul] at hm
  have hr : q+k+k+1 ≤ R := by omega
  have H := V.rounds b i (q+k+k+1) hi.le (by omega)
  have W := V.window hr _ _ (restrictedRounds_subset_initial S S.active b k l i)
    (restrictedRounds_subset_initial T T.active b k l' i) H
  rw [split_iff,split_iff]
  exact and_congr (H a (within_mono ha (by omega))).symm
    (and_congr (H z (within_mono hz (by omega))).symm
      (W.events (l i) (l' i) (fun y hy => V.labels i hi y (within_mono hy hr)) a ha
        (fun P => z ∉ P) (fun P => e z ∉ P) (fun P => not_congr (inj_mem e e.injective P z).symm)))

end ryo.Planar.TargetQuotientRounds433
end Unit358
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

theorem mono {D E : Finset (Sym2 (Fin n))} (h : D ⊆ E) {x y : Active X}
    (he : survives X E x y) : survives X D x y := by
  obtain ⟨ha, e, hm, hn⟩ := he
  exact ⟨ha, e, hm, fun hd => hn (h hd)⟩

theorem removed_closed (ε : ℝ) (d k r : ℕ) (h : History (Active X → VertexLabel d k) r) :
    let U := residual (activeQuotient X) (mass X) ε d k r h
    ∀ x : Active X, x ∉ U → ∃ B : Finset (Active X), x ∈ B ∧ B.card ≤ k ∧
      (∀ y ∈ B, y ∉ U) ∧
      ∀ y ∈ B, ∀ z, survives X (accumulated X ε d k r h) y z → z ∈ B := by
  induction r with
  | zero => simp [TargetPrivateIteration.residual]
  | succ r ih =>
    let U := residual (activeQuotient X) (mass X) ε d k r h.1
    let V := nextResidual (activeQuotient X) (mass X) ε d k U h.2
    have sub : V ⊆ U := by
      unfold V
      rw [nextResidual_eq_complement_selected]
      intro x hx
      obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hx
      exact a.property
    have back {y z} (hz : survives X (accumulated X ε d k (r+1) h) y z) :
        survives X (accumulated X ε d k r h.1) y z := by
      rw [accumulated] at hz
      exact mono X Finset.subset_union_left hz
    intro _ x hx
    change x ∉ V at hx
    by_cases hu : x ∈ U
    · have rem := Finset.mem_sdiff.mpr (show x ∈ U ∧ x ∉ V from ⟨hu, hx⟩)
      unfold V at rem
      rw [← selected_removed_eq] at rem
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp rem
      obtain ⟨P, hp, hap⟩ := Finset.mem_biUnion.mp ha
      have hsize : P.card ≤ k := by
        have he := hp
        simp only [selectedFamily, BoundedPartition.eligibleSets, Finset.mem_filter] at he
        exact he.1.2.2.1
      refine ⟨P.image Subtype.val, Finset.mem_image_of_mem _ hap,
        Finset.card_image_le.trans hsize, ?_, ?_⟩
      · intro y hy
        obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hy
        have hw' : w.val ∈ U \ V := by
          unfold V
          rw [← selected_removed_eq]
          exact Finset.mem_image.mpr ⟨w, Finset.mem_biUnion.mpr ⟨P, hp, hw⟩, rfl⟩
        exact (Finset.mem_sdiff.mp hw').2
      · intro y hy z hz
        obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hy
        have hzu : z ∈ U := by
          by_contra hn
          obtain ⟨B, hB, _, ho, hc⟩ := ih h.1 z hn
          exact ho _ (hc _ hB _ (symm X (back hz))) w.property
        rw [accumulated] at hz
        exact Finset.mem_image.mpr ⟨⟨z, hzu⟩, same_piece X ε d k U h.2 w ⟨z,hzu⟩
          (mono X Finset.subset_union_right hz) hp hw, rfl⟩
    · obtain ⟨B, hB, hs, ho, hc⟩ := ih h.1 x hu
      exact ⟨B, hB, hs, fun y hy hv => ho y hy (sub hv),
        fun y hy z hz => hc y hy z (back hz)⟩

theorem closed_part (ε : ℝ) (d k r : ℕ) (hk : 0 < k)
    (h : History (Active X → VertexLabel d k) r) (x : Active X) :
    ∃ B : Finset (Active X), x ∈ B ∧ B.card ≤ k ∧
      ∀ y ∈ B, ∀ z, survives X (deleted X ε d k r h) y z → z ∈ B := by
  let U := TargetPrivateIteration.residual (activeQuotient X) (mass X) ε d k r h
  have back {y z} (hz : survives X (deleted X ε d k r h) y z) :
      survives X (accumulated X ε d k r h) y z :=
    mono X Finset.subset_union_left hz
  by_cases hx : x ∈ U
  · refine ⟨{x}, by simp, by rw [Finset.card_singleton]; exact hk, ?_⟩
    intro y hy z hz
    obtain rfl := Finset.mem_singleton.mp hy
    by_cases hu : z ∈ U
    · obtain ⟨ha, e, he, hn⟩ := hz
      exfalso
      apply hn
      apply Finset.mem_union_right
      apply Finset.mem_biUnion.mpr
      refine ⟨(y,z), Finset.mem_univ _, ?_⟩
      exact if_pos (show y ∈ U ∧ z ∈ U ∧ (activeQuotient X).Adj y z from ⟨hx, hu, ha⟩) ▸ he
    · obtain ⟨B, hB, _, ho, hc⟩ := removed_closed X ε d k r h z hu
      exact False.elim (ho _ (hc _ hB _ (symm X (back hz))) hx)
  · obtain ⟨B, hB, hs, _, hc⟩ := removed_closed X ε d k r h x hx
    exact ⟨B, hB, hs, fun y hy z hz => hc y hy z (back hz)⟩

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

theorem reach_forward {F F' : SimpleGraph (Fin n)} {σ : Equiv.Perm (Fin n)}
    {u : Fin n} (step : ∀ x y, F.Reachable u x → F.Reachable u y →
      F.Adj x y → F'.Adj (σ x) (σ y)) {x : Fin n} (hx : F.Reachable u x) :
    F'.Reachable (σ u) (σ x) := by
  suffices ∀ a c, F.Walk a c → F.Reachable u a → F'.Reachable (σ u) (σ a) →
      F'.Reachable (σ u) (σ c) from this u x hx.some Reachable.rfl Reachable.rfl
  intro a c p
  induction p with
  | nil => exact fun _ h => h
  | @cons x y z h _ ih =>
    intro ha ha'
    have hy := ha.trans h.reachable
    exact ih hy (ha'.trans (step x y ha hy h).reachable)

end ryo.Planar.TargetPrivateEdge433
end Unit360
section Unit361
-- ryo.TargetQuotientPart433
namespace ryo.Planar.TargetQuotientPart433
open scoped Classical
open SimpleGraph TargetActiveResidual433 TargetPrivateLabelEquiv
open ryo.StableTargets TargetHistogram TargetChoice TargetQuotientWindow433
open BagState TargetPrivateRestrictedView TargetQuotientRounds433 TargetPrivateEdge433
open TargetPrivateClosed433 TargetFinalSelectedPieces TargetPhysicalDeletion433

variable {n k d R t : ℕ} {G J : SimpleGraph (Fin n)} {S : State G} {T : State J}
  {σ e : Equiv.Perm (Fin n)} {x : Fin n} {l l' : ℕ → Fin n → VertexLabel d k}

theorem kept_sub (S : State G) (b : ℝ) (l : ℕ → Fin n → VertexLabel d k) (t : ℕ) :
    kept S b l t ≤ base S := fun _ _ h => h.1

theorem kept_survives (b : ℝ) {a z : Active S}
    (h : (kept S b l t).Adj a.val z.val) :
    TargetPrivateClosed433.survives S (deleted S b d k t (bagHistory S d k l t)) a z := by
  obtain ⟨u,hu,v,hv,he⟩ := h.1.2.2.2
  exact ⟨h.1,s(u,v),Finset.mem_filter.mpr ⟨mem_edgeFinset.mpr he,u,hu,v,hv,rfl⟩,
    fun hd => h.2 ((deleted_iff S (a := a) (c := z) hu hv he b d k l t).mp hd)⟩

theorem part_size (S : State G) (b : ℝ) (l : ℕ → Fin n → VertexLabel d k)
    (t : ℕ) (hk : 0 < k) (x : Fin n) : (region (kept S b l t) x).card ≤ k := by
  by_cases hx : x ∈ S.active
  · obtain ⟨B,hxB,hB,hcl⟩ := closed_part S b d k t hk (bagHistory S d k l t) ⟨x,hx⟩
    refine le_trans (Finset.card_le_card ?_) (Finset.card_image_le.trans hB :
      (B.image Subtype.val).card ≤ k)
    refine close_region _ _ _ (Finset.mem_image_of_mem _ hxB) ?_
    intro y hy z he
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hy
    let c : Active S := ⟨z,he.1.2.2.1⟩
    exact Finset.mem_image_of_mem _ (hcl a ha c (kept_survives (a := a) (z := c) (l := l) (t := t) b he))
  · have hs : region (kept S b l t) x ⊆ {x} := by
      apply close_region _ _ _ (Finset.mem_singleton_self _)
      intro y hy z he
      exact (hx ((Finset.mem_singleton.mp hy) ▸ he.1.2.1)).elim
    exact (Finset.card_le_card hs).trans (by rw [Finset.card_singleton]; omega)

theorem kept_local (V : View S T σ e x R t l l') (b : ℝ) (q : ℕ) (hq : q + t*(k+k+1) ≤ R)
    (a z : Fin n) (ha : within (base S) q x a) (hz : within (base S) q x z) :
    (kept S b l t).Adj a z ↔ (kept T b l' t).Adj (e a) (e z) := by
  have H := V.rounds b t q le_rfl hq
  have hq' : q ≤ R := by omega
  exact and_congr (V.physical.quotient_adj (disk_mem.mpr (within_mono ha hq'))
    (disk_mem.mpr (within_mono hz hq'))).symm (not_congr (or_congr
      (exists_congr (fun i => and_congr_right fun hi => or_congr
        (V.split b i q hi hq a z ha hz) (V.split b i q hi hq z a hz ha)))
      (and_congr (not_congr e.injective.eq_iff.symm)
        (and_congr (H a ha).symm (H z hz).symm))))

end ryo.Planar.TargetQuotientPart433
end Unit361
section Unit363
-- ryo.TargetUniversalLayout
open TCS500.Full.D
open scoped Classical
namespace ryo.Planar
noncomputable section

def vertexComponentEquiv
    {V : Type*} [Fintype V] [DecidableEq V] (H : SimpleGraph V) :
    V ≃ Σ C : H.ConnectedComponent, {v : V // v ∈ C.supp} where
  toFun := fun v => ⟨H.connectedComponentMk v,
    ⟨v, (SimpleGraph.ConnectedComponent.mem_supp_iff _ _).mpr rfl⟩⟩
  invFun := fun z => z.2.1
  left_inv := fun v => rfl
  right_inv := by
    rintro ⟨C, ⟨v, hv⟩⟩
    have hC : H.connectedComponentMk v = C :=
      (SimpleGraph.ConnectedComponent.mem_supp_iff C v).mp hv
    cases hC
    rfl

def groupSlots {C : Type*} [Fintype C] [DecidableEq C]
    {a : ℕ} (D : Dictionary a) (ty : C → Fin a) :
    (Σ c : C, Fin (D.size (ty c))) ≃
      Slots D (fun i => Fintype.card {c : C // ty c = i}) where
  toFun z := ⟨ty z.1, ⟨(Fintype.equivFin {c : C // ty c = ty z.1}) ⟨z.1,rfl⟩, z.2⟩⟩
  invFun x := by
    let c : {c : C // ty c = x.1} := (Fintype.equivFin _).symm x.2.1
    exact ⟨c.1, (Equiv.cast (congrArg (fun i => Fin (D.size i)) c.property)).symm x.2.2⟩
  left_inv := by
    rintro ⟨c,v⟩
    simp [Equiv.cast]
  right_inv := by
    rintro ⟨i,j,v⟩
    dsimp
    generalize hq : (Fintype.equivFin {c : C // ty c = i}).symm j = q
    obtain ⟨c,hc⟩ := q
    subst i
    simp [Equiv.cast] at *
    calc
      (Fintype.equivFin _) ⟨c, rfl⟩ =
          (Fintype.equivFin _) ((Fintype.equivFin _).symm j) :=
            congrArg (Fintype.equivFin _) hq.symm
      _ = j := (Fintype.equivFin _).apply_symm_apply j

def componentSlotsEquiv {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) {a : ℕ} (D : Dictionary a)
    (ty : H.ConnectedComponent → Fin a)
    (enc : ∀ C : H.ConnectedComponent, {v : V // v ∈ C.supp} ≃ Fin (D.size (ty C))) :
    V ≃ Slots D (fun i => Fintype.card {C : H.ConnectedComponent // ty C = i}) :=
  ((vertexComponentEquiv H).trans (Equiv.sigmaCongrRight enc)).trans (groupSlots D ty)

example {C : Type*} [Fintype C] [DecidableEq C] {a : ℕ}
    (D : Dictionary a) (ty : C → Fin a) (c : C) (v : Fin (D.size (ty c))) :
    ((groupSlots D ty) ⟨c, v⟩).1 = ty c := rfl

example {C : Type*} [Fintype C] [DecidableEq C] {a : ℕ}
    (D : Dictionary a) (ty : C → Fin a) (c : C) (v : Fin (D.size (ty c))) :
    (((groupSlots D ty) ⟨c, v⟩).2.2).val = v.val := by
  rfl

theorem groupSlots_same_copy {C : Type*} [Fintype C] [DecidableEq C]
    {a : ℕ} (D : Dictionary a) (ty : C → Fin a)
    (c d : C) (u : Fin (D.size (ty c))) (v : Fin (D.size (ty d)))
    (ht : ((groupSlots D ty) ⟨c,u⟩).1 = ((groupSlots D ty) ⟨d,v⟩).1)
    (hc : (((groupSlots D ty) ⟨c,u⟩).2.1).val =
      (((groupSlots D ty) ⟨d,v⟩).2.1).val) : c = d := by
  let m : Fin a → ℕ := fun i => Fintype.card {c : C // ty c = i}
  let source : Slots D m → C := fun x =>
    ((Fintype.equivFin {c : C // ty c = x.1}).symm x.2.1).1
  have hs (e : C) (w : Fin (D.size (ty e))) :
      source ((groupSlots D ty) ⟨e,w⟩) = e := by
    simp [source, groupSlots]
  let x := (groupSlots D ty) ⟨c,u⟩
  let y := (groupSlots D ty) ⟨d,v⟩
  have hxy : (⟨x.1,x.2.1⟩ : Σ i, Fin (m i)) = ⟨y.1,y.2.1⟩ := by
    apply Sigma.ext_iff.mpr
    exact ⟨ht, (Fin.heq_ext_iff (congrArg m ht)).2 hc⟩
  have hsource : source x = source y := congrArg
    (fun z : Σ i, Fin (m i) => ((Fintype.equivFin {e : C // ty e = z.1}).symm z.2).1)
    hxy
  exact (hs c u).symm.trans (hsource.trans (hs d v))

theorem componentSlots_type {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) {a : ℕ} (D : Dictionary a)
    (ty : H.ConnectedComponent → Fin a)
    (enc : ∀ C : H.ConnectedComponent, {v : V // v ∈ C.supp} ≃ Fin (D.size (ty C)))
    (u : V) : ((componentSlotsEquiv H D ty enc) u).1 = ty (H.connectedComponentMk u) := by
  rfl

theorem componentSlots_same_copy {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) {a : ℕ} (D : Dictionary a)
    (ty : H.ConnectedComponent → Fin a)
    (enc : ∀ C : H.ConnectedComponent, {v : V // v ∈ C.supp} ≃ Fin (D.size (ty C)))
    (u v : V)
    (ht : ((componentSlotsEquiv H D ty enc) u).1 =
      ((componentSlotsEquiv H D ty enc) v).1)
    (hc : (((componentSlotsEquiv H D ty enc) u).2.1).val =
      (((componentSlotsEquiv H D ty enc) v).2.1).val) :
    H.connectedComponentMk u = H.connectedComponentMk v := by
  exact groupSlots_same_copy D ty _ _ _ _ ht hc

def layoutOfComponentIsos {n a : ℕ} (G F : UG n)
    (hSimple : AtlasA.simple F)
    (hSub : ∀ u v, F u v = true → G u v = true)
    (D : Dictionary a)
    (ty : (ryo.PlaneDrawingBridge.graph F).ConnectedComponent → Fin a)
    (enc : ∀ C : (ryo.PlaneDrawingBridge.graph F).ConnectedComponent,
      {v : Fin n // v ∈ C.supp} ≃ Fin (D.size (ty C)))
    (hAdj : ∀ (u v : Fin n),
      (ryo.PlaneDrawingBridge.graph F).connectedComponentMk u =
        (ryo.PlaneDrawingBridge.graph F).connectedComponentMk v →
      F u v = D.edge
        (ty ((ryo.PlaneDrawingBridge.graph F).connectedComponentMk u))
        ((enc ((ryo.PlaneDrawingBridge.graph F).connectedComponentMk u))
          ⟨u, (SimpleGraph.ConnectedComponent.mem_supp_iff _ _).mpr rfl⟩).val
        ((enc ((ryo.PlaneDrawingBridge.graph F).connectedComponentMk v))
          ⟨v, (SimpleGraph.ConnectedComponent.mem_supp_iff _ _).mpr rfl⟩).val) :
    Layout G D := by
  let H := ryo.PlaneDrawingBridge.graph F
  let loc := componentSlotsEquiv H D ty enc
  have hFadj (u v : Fin n) : H.Adj u v ↔ F u v = true := by
    change (ryo.PlaneDrawingBridge.graph F).Adj u v ↔ F u v = true
    rw [ryo.PlaneDrawingBridge.graph, SimpleGraph.fromRel_adj]
    constructor
    · rintro ⟨_, h | h⟩
      · exact h
      · simpa [hSimple.2 u v] using h
    · intro h
      refine ⟨?_, Or.inl h⟩
      intro huv
      subst v
      simp [hSimple.1 u] at h
  have hRule (u v : Fin n) : F u v = link D (loc u) (loc v) := by
    by_cases hc : H.connectedComponentMk u = H.connectedComponentMk v
    · let C := H.connectedComponentMk u
      have ht : (loc u).1 = (loc v).1 := by
        exact (componentSlots_type H D ty enc u).trans
          ((congrArg ty hc).trans (componentSlots_type H D ty enc v).symm)
      have hcopy : ((loc u).2.1).val = ((loc v).2.1).val := by
        let rank (E : H.ConnectedComponent) : ℕ :=
          ((Fintype.equivFin {Q : H.ConnectedComponent // ty Q = ty E}) ⟨E,rfl⟩).val
        have hrank (w : Fin n) : ((loc w).2.1).val = rank (H.connectedComponentMk w) := by
          rfl
        exact (hrank u).trans ((congrArg rank hc).trans (hrank v).symm)
      have he := hAdj u v hc
      change F u v = (if (loc u).1 = (loc v).1 ∧
        ((loc u).2.1).val = ((loc v).2.1).val then
        D.edge (loc u).1 ((loc u).2.2).val ((loc v).2.2).val else false)
      rw [if_pos ⟨ht,hcopy⟩]
      simpa [loc, C, componentSlotsEquiv, vertexComponentEquiv,
        Equiv.sigmaCongrRight, groupSlots] using he
    · have hfalse : F u v = false := by
        cases hval : F u v
        · rfl
        · exfalso
          exact hc (SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj
            ((hFadj u v).2 hval))
      have haddr : ¬ ((loc u).1 = (loc v).1 ∧
          ((loc u).2.1).val = ((loc v).2.1).val) := by
        rintro ⟨ht, hx⟩
        exact hc (componentSlots_same_copy H D ty enc u v ht hx)
      simpa [link, haddr] using hfalse
  exact { copies := fun i => Fintype.card {C : H.ConnectedComponent // ty C = i}
          loc := loc
          graph := F
          simple := hSimple
          sub := hSub
          rule := hRule }

abbrev BoundedGraphTypes (n : ℕ) :=
  Σ m : Fin (n + 1), SimpleGraph (Fin m.val)

def universalDictionary (n : ℕ) : Dictionary (Fintype.card (BoundedGraphTypes n)) where
  size := fun i => ((Fintype.equivFin (BoundedGraphTypes n)).symm i).1.val
  edge := fun i u v =>
    let t := (Fintype.equivFin (BoundedGraphTypes n)).symm i
    if hu : u < t.1.val then
      if hv : v < t.1.val then decide (t.2.Adj ⟨u,hu⟩ ⟨v,hv⟩)
      else false
    else false

def componentEncoding {n : ℕ} (H : SimpleGraph (Fin n)) (C : H.ConnectedComponent) :
    {v : Fin n // v ∈ C.supp} ≃ Fin (Fintype.card {v : Fin n // v ∈ C.supp}) :=
  Fintype.equivFin _

def labelledComponent {n : ℕ} (H : SimpleGraph (Fin n))
    (C : H.ConnectedComponent) : BoundedGraphTypes n :=
  let m : Fin (n + 1) := ⟨Fintype.card {v : Fin n // v ∈ C.supp},
    Nat.lt_succ_of_le (by simpa using Fintype.card_subtype_le (fun v : Fin n => v ∈ C.supp))⟩
  ⟨m, H.comap (fun i : Fin m.val => ((componentEncoding H C).symm i).val)⟩

def componentType {n : ℕ} (H : SimpleGraph (Fin n))
    (C : H.ConnectedComponent) : Fin (Fintype.card (BoundedGraphTypes n)) :=
  (Fintype.equivFin (BoundedGraphTypes n)) (labelledComponent H C)

theorem universalDictionary_edge_of_code (n : ℕ)
    (t : BoundedGraphTypes n) (u v : Fin t.1.val) :
    (universalDictionary n).edge ((Fintype.equivFin (BoundedGraphTypes n)) t)
      u.val v.val = decide (t.2.Adj u v) := by
  have hcode := (Fintype.equivFin (BoundedGraphTypes n)).symm_apply_apply t
  unfold universalDictionary
  dsimp
  rw [hcode]
  simp

theorem universalDictionary_size_component {n : ℕ} (H : SimpleGraph (Fin n))
    (C : H.ConnectedComponent) :
    (universalDictionary n).size (componentType H C) =
      Fintype.card {v : Fin n // v ∈ C.supp} := by
  simp [universalDictionary, componentType, labelledComponent]

def universalComponentEncoding {n : ℕ} (H : SimpleGraph (Fin n))
    (C : H.ConnectedComponent) :
    {v : Fin n // v ∈ C.supp} ≃
      Fin ((universalDictionary n).size (componentType H C)) :=
  (componentEncoding H C).trans
    (Equiv.cast (congrArg Fin (universalDictionary_size_component H C).symm))

theorem castFinVal {m n : ℕ} (h : m = n) (i : Fin m) :
    ((Equiv.cast (congrArg Fin h)) i).val = i.val := by
  cases h
  rfl

theorem universalDictionary_edge_component {n : ℕ} (H : SimpleGraph (Fin n))
    (C : H.ConnectedComponent) (u v : {w : Fin n // w ∈ C.supp}) :
    (universalDictionary n).edge (componentType H C)
      ((universalComponentEncoding H C) u).val
      ((universalComponentEncoding H C) v).val =
        decide (H.Adj u.val v.val) := by
  have hval (w : {w : Fin n // w ∈ C.supp}) :
      ((universalComponentEncoding H C) w).val = ((componentEncoding H C) w).val := by
    exact castFinVal (universalDictionary_size_component H C).symm _
  rw [hval u, hval v]
  change (universalDictionary n).edge
    ((Fintype.equivFin (BoundedGraphTypes n)) (labelledComponent H C))
    ((componentEncoding H C) u).val ((componentEncoding H C) v).val =
      decide (H.Adj u.val v.val)
  rw [universalDictionary_edge_of_code n (labelledComponent H C)
    ((componentEncoding H C) u) ((componentEncoding H C) v)]
  simp [labelledComponent, SimpleGraph.comap_adj, componentEncoding]

end
end ryo.Planar
end Unit363
section Unit364
-- ryo.TargetCanonicalComponent433
namespace ryo.Planar.TargetCanonicalComponent433
open scoped Classical
open SimpleGraph TargetPrivateEdge433 TargetPrivateLabelEquiv TargetChoice
open TargetPrivateClosed433 TargetPrivateComponent433 ryo.StableTargets
noncomputable section

variable {n : ℕ} {g g' : AtlasA.Graph n} {B : PublicBounds}
abbrev Code (n : ℕ) := Fin (Fintype.card (BoundedGraphTypes n))

def represents (H : SimpleGraph (Fin n)) (C : H.ConnectedComponent) (i : Code n) : Prop :=
  ∃ e : C.supp ≃ Fin ((universalDictionary n).size i), ∀ x y : C.supp,
    (universalDictionary n).edge i (e x).val (e y).val = decide (H.Adj x.val y.val)

theorem exists_code (H : SimpleGraph (Fin n)) (C : H.ConnectedComponent) :
    ∃ i, represents H C i :=
  ⟨componentType H C, universalComponentEncoding H C, universalDictionary_edge_component H C⟩

def code (H : SimpleGraph (Fin n)) (C : H.ConnectedComponent) : Code n :=
  Classical.choose (exists_code H C)

def enc (H : SimpleGraph (Fin n)) (C : H.ConnectedComponent) :
    C.supp ≃ Fin ((universalDictionary n).size (code H C)) :=
  Classical.choose (Classical.choose_spec (exists_code H C))

theorem enc_adj (H : SimpleGraph (Fin n)) (C : H.ConnectedComponent) (x y : C.supp) :
    (universalDictionary n).edge (code H C) (enc H C x).val (enc H C y).val =
      decide (H.Adj x.val y.val) :=
  Classical.choose_spec (Classical.choose_spec (exists_code H C)) x y

theorem transport {H J : SimpleGraph (Fin n)} {C : H.ConnectedComponent}
    {D : J.ConnectedComponent} (e : C.supp ≃ D.supp)
    (he : ∀ x y, H.Adj x.val y.val ↔ J.Adj (e x).val (e y).val)
    {i : Code n} (hi : represents J D i) : represents H C i := by
  obtain ⟨f,hf⟩ := hi
  refine ⟨e.trans f, fun x y => ?_⟩
  simpa only [Equiv.trans_apply, he x y] using hf (e x) (e y)

theorem code_eq {H J : SimpleGraph (Fin n)} {C : H.ConnectedComponent}
    {D : J.ConnectedComponent} (e : C.supp ≃ D.supp)
    (he : ∀ x y, H.Adj x.val y.val ↔ J.Adj (e x).val (e y).val) :
    code H C = code J D := by
  have hp : represents H C = represents J D := by
    funext i
    apply propext
    exact ⟨transport e.symm (by intro x y; simpa using (he (e.symm x) (e.symm y)).symm),
      transport e he⟩
  unfold code
  exact congrArg (fun p : {p : Code n → Prop // ∃ i, p i} => Classical.choose p.property)
    (Subtype.ext hp : (⟨represents H C,exists_code H C⟩ : {p : Code n → Prop // ∃ i, p i}) =
      ⟨represents J D,exists_code J D⟩)

def tag (H : SimpleGraph (Fin n)) (u : Fin n) := code H (H.connectedComponentMk u)

theorem tag_eq {H J : SimpleGraph (Fin n)} (σ : Equiv.Perm (Fin n)) (u : Fin n)
    (hr : ∀ x, H.Reachable u x ↔ J.Reachable (σ u) (σ x))
    (ha : ∀ x y, H.Reachable u x → H.Reachable u y → (H.Adj x y ↔ J.Adj (σ x) (σ y))) :
    tag H u = tag J (σ u) := by
  have mem (F : SimpleGraph (Fin n)) (v x : Fin n) :
      x ∈ (F.connectedComponentMk v).supp ↔ F.Reachable v x := by
    rw [ConnectedComponent.mem_supp_iff,eq_comm]
    exact ⟨ConnectedComponent.exact,ConnectedComponent.sound⟩
  apply code_eq (Equiv.subtypeEquiv σ (fun x =>
    (mem H u x).trans ((hr x).trans (mem J (σ u) (σ x)).symm)))
  exact fun x y => ha _ _ ((mem H u _).mp x.property) ((mem H u _).mp y.property)

open ryo.PlaneDrawingBridge

theorem adj_true (hg : AtlasA.simple g) (u v : Fin n) : (graph g).Adj u v ↔ g u v = true := by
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

def matrix (H : SimpleGraph (Fin n)) : AtlasA.Graph n := fun u v => decide (H.Adj u v)

theorem matrix_simple (H : SimpleGraph (Fin n)) : AtlasA.simple (matrix H) := by
  exact ⟨fun u => by simp [matrix],fun u v => by simp only [matrix,adj_comm (G := H) (v := u)]⟩

theorem graph_matrix (H : SimpleGraph (Fin n)) : graph (matrix H) = H := by
  ext u v
  rw [adj_true (matrix_simple H)]
  simp [matrix]

def layout (hg : AtlasA.simple g) (H : SimpleGraph (Fin n)) (hs : H ≤ graph g) :
    Layout g (universalDictionary n) := by
  let F := matrix H
  let J := graph F
  have hf : ∀ u v, F u v = true → g u v = true := fun u v h =>
    (adj_true hg u v).mp (hs (of_decide_eq_true h))
  apply layoutOfComponentIsos g F (matrix_simple H) hf (universalDictionary n) (code J) (enc J)
  intro u v hc
  have hv : v ∈ (J.connectedComponentMk u).supp := (ConnectedComponent.mem_supp_iff _ _).mpr hc.symm
  have e := enc_adj J (J.connectedComponentMk u)
    ⟨u,(ConnectedComponent.mem_supp_iff _ _).mpr rfl⟩ ⟨v,hv⟩
  have same {C D : J.ConnectedComponent} (h : C = D) (x : Fin n)
      (hx : x ∈ C.supp) (hy : x ∈ D.supp) :
      (enc J C ⟨x,hx⟩).val = (enc J D ⟨x,hy⟩).val := by cases h; rfl
  rw [same hc v hv ((ConnectedComponent.mem_supp_iff _ _).mpr rfl)] at e
  rw [e]
  change F u v = decide ((graph F).Adj u v)
  simp [adj_true (matrix_simple H),F]

theorem layout_tag (hg : AtlasA.simple g) (H : SimpleGraph (Fin n)) (hs : H ≤ graph g) (u : Fin n) :
    ((layout hg H hs).loc u).1 = tag H u := by
  change tag (graph (matrix H)) u = _
  rw [graph_matrix]

end
end ryo.Planar.TargetCanonicalComponent433
end Unit364
section Unit366
-- ryo.TargetPrivateRead433
namespace ryo.Planar.TargetQuotientPart433
open scoped Classical
open SimpleGraph TargetActiveResidual433 TargetPrivateLabelEquiv
open ryo.StableTargets TargetHistogram TargetChoice TargetQuotientWindow433
open BagState TargetPrivateRestrictedView TargetQuotientRounds433 TargetPrivateEdge433
open TargetPrivateLaw433

variable {n k d R t : ℕ} {G J : SimpleGraph (Fin n)} {S : State G} {T : State J}
  {σ e : Equiv.Perm (Fin n)} {x : Fin n} {l l' : ℕ → Fin n → VertexLabel d k}

theorem short {F : SimpleGraph (Fin n)} {a z : Fin n} (h : F.Reachable a z)
    (hc : (region F a).card ≤ k) : within F k a z := by
  have he := (disk_dichotomy F a k).resolve_right
    (not_lt.mpr ((Finset.card_le_card (disk_sub F k a)).trans hc))
  exact disk_mem.mp (he ▸ (region_mem.mpr h) : z ∈ disk F k a)

theorem part_transport (V : View S T σ e x R t l l') (b : ℝ) (hk : 0 < k)
    (q : ℕ) (hq : q+k + t*(k+k+1) ≤ R)
    (a : Fin n) (ha : within (base S) q x a) :
    (region (kept S b l t) a).image e = region (kept T b l' t) (e a) := by
  let F := kept S b l t
  let H := kept T b l' t
  have fwd (z : Fin n) (hz : F.Reachable a z) : within (base S) (q+k) x z :=
    within_add ha (lift_walk (kept_sub S b l t) (short hz (part_size S b l t hk a)))
  have rev (z : Fin n) (hz : H.Reachable (e a) z) : within (base S) (q+k) x (e.symm z) := by
    apply (V.walk _ (by omega) _).mpr
    rw [Equiv.apply_symm_apply]
    exact within_add ((V.walk _ (by omega) _).mp ha)
      (lift_walk (kept_sub T b l' t) (short hz (part_size T b l' t hk _)))
  ext z
  constructor
  · intro hz
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hz
    exact region_mem.mpr (reach_forward (F := F) (F' := H) (σ := e) (u := a)
      (fun v w hv hw => (kept_local V b _ hq v w (fwd _ hv) (fwd _ hw)).mp) (region_mem.mp hu))
  · intro hz
    have h := reach_forward (F := H) (F' := F) (σ := e.symm) (u := e a)
      (fun v w hv hw => by simpa using
        (kept_local V b _ hq _ _ (rev _ hv) (rev _ hw)).mpr) (region_mem.mp hz)
    exact Finset.mem_image.mpr ⟨e.symm z,region_mem.mpr (by simpa using h),e.apply_symm_apply z⟩

theorem part_self (S : State G) (b : ℝ) (d k t : ℕ) (ω : Sample n d k t) (x : Fin n) :
    x ∈ part S b d k t ω x := region_mem.mpr Reachable.rfl

def readRadius (k t : ℕ) := k + k + t*(k+k+1)

theorem part_near (S : State G) (b : ℝ) (d k t : ℕ) (hk : 0 < k)
    (ω : Sample n d k t) (x : Fin n) : part S b d k t ω x ⊆ disk (base S) (readRadius k t) x := by
  intro z hz
  exact disk_mem.mpr (within_mono (lift_walk (kept_sub S b (stream ω) t)
    (short (region_mem.mp hz) (part_size S b (stream ω) t hk x))) (by unfold readRadius; omega))

theorem private_read (S : State G) (b : ℝ) (d k t : ℕ) (hk : 0 < k)
    (x : Fin n) (ω η : Sample n d k t)
    (h : ∀ z ∈ disk (base S) (readRadius k t) x, ω z = η z) :
    ∀ z ∈ part S b d k t ω x, part S b d k t ω z = part S b d k t η z := by
  let idp := Equiv.refl (Fin n)
  have view : View S S idp idp x (readRadius k t) t (stream ω) (stream η) := by
    refine ⟨⟨fun _ _ => Iff.rfl,?_,?_,fun _ _ _ _ => Iff.rfl,
      fun _ _ _ _ _ _ _ _ => Iff.rfl,fun _ _ => rfl⟩,fun _ _ _ => Iff.rfl,?_⟩
    · intro a _; simp [idp]
    · intro a _; simp [idp]
    · intro j hj z hz
      simp [idp,stream,hj,h z (disk_mem.mpr hz)]
  intro z hz
  have hnear := lift_walk (kept_sub S b (stream ω) t)
    (short (region_mem.mp hz) (part_size S b (stream ω) t hk x))
  simpa [idp,part] using part_transport view b hk k le_rfl z hnear

end ryo.Planar.TargetQuotientPart433
end Unit366
section Unit367
-- ryo.TargetBagObservation433
namespace ryo.Planar.TargetBagObservation433
open scoped Classical
open SimpleGraph BagState TargetHistogram TargetQuotientPart433 TargetQuotientRounds433
open TargetPrivateLabelEquiv TargetPrivateLaw433 TargetCanonicalComponent433
open TargetCommonClass433 ryo.TargetCapacity ryo.StableTargets
noncomputable section
variable {A : Type*} [Fintype A] {n : ℕ} {G : SimpleGraph (Fin n)}

def inside (S : State G) (B : Finset (Fin n)) := (S.active ∩ B).biUnion S.bag

def block (S : State G) (B : Finset (Fin n)) : SimpleGraph (Fin n) where
  Adj u v := S.H.Adj u v ∧ u ∈ inside S B ∧ v ∈ inside S B
  symm := ⟨fun _ _ h => ⟨h.1.symm,h.2.2,h.2.1⟩⟩
  loopless := ⟨fun _ h => h.1.ne rfl⟩

def weight (S : State G) (x : Fin n) : ℝ :=
  if x ∈ S.active then (S.bag x).card else 0

def read (S : State G) (x : Fin n) (B : Finset (Fin n)) (i : Code n) : ℝ :=
  if x ∈ S.active then ∑ u ∈ S.bag x, if tag (block S B) u = i then (1 : ℝ) else 0 else 0

theorem read_mass (S : State G) (x : Fin n) (B : Finset (Fin n)) :
    ∑ i, read S x B i = weight S x := by
  by_cases h : x ∈ S.active
  · simp only [read,weight,if_pos h]
    rw [Finset.sum_comm]
    simp
  · simp [read,weight,h]

variable {F : A → SimpleGraph (Fin n)} (P : ∀ a, State (F a))

abbrev Label (d k t : ℕ) := Fin t → VertexLabel d k

def family (b : ℝ) (d k t K : ℕ) : Family A (Fin n) (Label d k t) (Code n) where
  graph a := base (P a)
  ball a := disk (base (P a)) (readRadius k t)
  part a := part (P a) b d k t
  self a := part_self (P a) b d k t
  mass a := weight (P a)
  read a := read (P a)
  K := K

def bound (d k t : ℕ) := ballCapacity d (readRadius k t)

def fluct {V L I : Type*} [Fintype V] [Fintype L] [Inhabited L] [Fintype I]
    (D : Family A V L I) (a : A) {J : ℕ} (π : Fin J → Seed A V L) :=
  ∑ j : Fin J, deviation (uniform _) (fun ω i =>
    ∑ v, observeAt D (level D j.val) a (π j) v ω i)

local instance instLabel (d k t : ℕ) : Inhabited (Label d k t) := ⟨fun _ => blank d k⟩

set_option maxHeartbeats 400000 in
theorem bag_deviation (a : A) (b : ℝ) (d k t J M : ℕ) (hk : 0 < k)
    (hd : ∀ x, (base (P a)).degree x ≤ d)
    (ε : ℝ) (he : 0 ≤ ε)
    (hM : ((Fintype.card (Label d k t) : ℝ)^bound d k t)^2 *
      ↑(bound d k t * bound d k t) ≤ ε^2 * M)
    (π : Fin J → Seed A (Fin n) (Label d k t)) :
    let D := family P b d k t (M * bound d k t * bound d k t)
    fluct D a π ≤
      (J * ε + 2) * ∑ v, weight (P a) v := by
  intro D
  unfold fluct
  refine family_deviation D a J (bound d k t) M ε he hM rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ π
  · exact withinBall_card_le (base (P a)) d hd (readRadius k t)
  · intro v z h
    exact disk_mem.mpr (within_symm (disk_mem.mp h))
  · exact part_near (P a) b d k t hk
  · exact private_read (P a) b d k t hk
  · intro c v
    change 0 ≤ weight (P c) v
    unfold weight
    split <;> positivity
  · intro v B i
    change 0 ≤ read (P a) v B i
    unfold read
    split
    · apply Finset.sum_nonneg
      intros
      split <;> norm_num
    · exact le_rfl

  · exact fun x B => (read_mass (P a) x B).le

end
end ryo.Planar.TargetBagObservation433
end Unit367
section Unit368
-- ryo.TargetRegionGraph433
namespace ryo.Planar.TargetBagObservation433
open scoped Classical
open SimpleGraph BagState TargetHistogram TargetCanonicalComponent433 TargetPrivateEdge433
noncomputable section

variable {n : ℕ} {G : SimpleGraph (Fin n)} (S : State G) (Q : SimpleGraph (Fin n))

def output : SimpleGraph (Fin n) where
  Adj u v := S.H.Adj u v ∧ ∃ x ∈ S.active, u ∈ S.bag x ∧
      ∃ y ∈ S.active, v ∈ S.bag y ∧ Q.Reachable x y
  symm := ⟨by
    rintro u v ⟨h,x,hx,hu,y,hy,hv,r⟩
    exact ⟨h.symm,y,hy,hv,x,hx,hu,r.symm⟩⟩
  loopless := ⟨fun _ h => h.1.ne rfl⟩

theorem output_sub : output S Q ≤ G := fun _ _ h => S.surviving h.1

theorem inside_iff (x u : Fin n) :
    u ∈ inside S (region Q x) ↔ ∃ y ∈ S.active, Q.Reachable x y ∧ u ∈ S.bag y := by
  simp only [inside, Finset.mem_biUnion, Finset.mem_inter,region_mem,and_assoc]

theorem restrict_adj {x u v : Fin n} (hu : u ∈ inside S (region Q x)) :
    (output S Q).Adj u v ↔ (block S (region Q x)).Adj u v := by
  constructor
  · rintro ⟨h,a,ha,ua,b,hb,vb,r⟩
    obtain ⟨z,hz,rz,uz⟩ := (inside_iff S Q x u).mp hu
    have he : z = a := by
      by_contra hn
      exact Finset.disjoint_left.mp (S.disjoint z hz a ha hn) uz ua
    subst z
    exact ⟨h,hu,(inside_iff S Q x v).mpr ⟨b,hb,rz.trans r,vb⟩⟩
  · intro h
    obtain ⟨a,ha,ra,ua⟩ := (inside_iff S Q x u).mp hu
    obtain ⟨b,hb,rb,vb⟩ := (inside_iff S Q x v).mp h.2.2
    exact ⟨h.1,a,ha,ua,b,hb,vb,ra.symm.trans rb⟩

theorem block_tag {x u : Fin n} (hx : x ∈ S.active) (hu : u ∈ S.bag x) :
    tag (output S Q) u = tag (block S (region Q x)) u := by
  have hi := (inside_iff S Q x u).mpr ⟨x,hx,Reachable.rfl,hu⟩
  have hh := close_region (output S Q) u _ hi (fun _ ha _ h => ((restrict_adj S Q ha).mp h).2.2)
  have hf (a b : Fin n) (ha : (output S Q).Reachable u a) :
      (output S Q).Adj a b ↔ (block S (region Q x)).Adj a b :=
    restrict_adj S Q (hh (region_mem.mpr ha))
  apply tag_eq (Equiv.refl _)
  · intro v
    constructor
    · exact fun h => reach_forward (σ := Equiv.refl _) (fun a b ha _ => (hf a b ha).mp) h
    · exact fun h => reach_forward (F := block S (region Q x)) (σ := Equiv.refl _)
        (fun _ _ _ _ e => (restrict_adj S Q e.2.1).mpr e) h
  · exact fun a b ha _ => hf a b ha

theorem isolated_tag {u : Fin n} (hu : u ∉ S.active.biUnion S.bag) :
    tag (output S Q) u = tag ⊥ u := by
  have hno (v : Fin n) (h : (output S Q).Adj u v) : False :=
    hu (S.edge_covered _ _ h.1).1
  have single {H : SimpleGraph (Fin n)} (hn : ∀ v, H.Adj u v → False)
      (v : Fin n) : H.Reachable u v ↔ v = u := by
    constructor
    · intro hv
      exact Finset.mem_singleton.mp (close_region H u {u} (by simp)
        (by intro a ha b e; rw [Finset.mem_singleton.mp ha] at e; exact (hn b e).elim)
        (region_mem.mpr hv))
    · rintro rfl
      exact Reachable.rfl
  apply tag_eq (Equiv.refl _)
  · intro v
    exact (single hno v).trans (single (H := ⊥) (fun _ h => h) v).symm
  · intro a b ha hb
    rw [(single hno a).mp ha,(single hno b).mp hb]
    simp

theorem sum_bags (f : Fin n → ℝ) :
    (∑ x, if x ∈ S.active then ∑ u ∈ S.bag x, f u else 0) =
      ∑ u ∈ S.active.biUnion S.bag, f u := by
  have hp : (↑S.active : Set (Fin n)).PairwiseDisjoint S.bag :=
    fun x hx y hy h => S.disjoint x hx y hy h
  rw [Finset.sum_biUnion hp, ← Finset.sum_filter]
  simp

theorem weight_le : (∑ x, weight S x) ≤ n := by
  have h := sum_bags S (fun _ => 1)
  simp only [Finset.sum_const,nsmul_eq_mul,mul_one] at h
  unfold weight
  rw [h]
  exact_mod_cast (Finset.card_le_univ _).trans (Fintype.card_fin n).le

end
end ryo.Planar.TargetBagObservation433
end Unit368
section Unit369
-- ryo.TargetDecoder433
namespace ryo.Planar.TargetDecoder433
open scoped Classical
open SimpleGraph BagState TargetChoice TargetFinalMarkedCut TargetPrivateComponent433
open TargetPrivateLaw433 TargetCanonicalComponent433
noncomputable section

variable {n : ℕ} {g g' : AtlasA.Graph n} {B : PublicBounds}

theorem cleanup {G J : SimpleGraph (Fin n)} {S : State G} {T : State J}
    {σ ρ : Equiv.Perm (Fin n)} {W : Finset (Fin n)}
    (view : PhysicalViewOn S T σ ρ W) (ha : ∀ x ∈ W, x ∈ S.active) (τ : ℝ) :
    PhysicalViewOn (finalHeavyCut S τ) (finalHeavyCut T τ) σ ρ W := by
  have mark : PhysicalViewOn (finalMarkedCut S) (finalMarkedCut T) σ ρ W := by
    unfold finalMarkedCut
    apply view.cutLinks ha
    intro x hx y hy
    exact and_congr (view.quotient_adj hx hy) (not_congr (view.marked x hx y hy))
  exact mark.cutLightLinks ha τ

end
end ryo.Planar.TargetDecoder433
end Unit369
section Unit370
-- ryo.TargetPrediction433
namespace ryo.Planar.TargetPrediction433
open scoped Classical
open SimpleGraph TargetChoice TargetPrivateComponent433 TargetPrivateEdge433
open TargetPrivateLaw433 TargetCanonicalComponent433 TargetDecoder433
noncomputable section

variable {n : ℕ} {g : AtlasA.Graph n} {B : PublicBounds}

theorem hist_slots {a : ℕ} {D : Dictionary a} (L : Layout g D) (i : Fin a) :
    L.hist i = ∑ u, if (L.loc u).1 = i then (1 : ℝ) else 0 := by
  calc
    _ = ∑ x : Slots D L.copies, if x.1 = i then (1 : ℝ) else 0 := by
      unfold Slots
      rw [Fintype.sum_sigma]
      rw [Finset.sum_eq_single i]
      · simp [Layout.hist]
      · intro j _ hj
        simp [hj]
      · simp
    _ = _ := (Fintype.sum_equiv L.loc _ _ (fun _ => rfl)).symm

end
end ryo.Planar.TargetPrediction433
end Unit370
section Unit371
-- ryo.TargetRegionHistogram433
namespace ryo.Planar.TargetBagObservation433
open scoped Classical
open ryo.PlaneDrawingBridge SimpleGraph BagState TargetHistogram TargetCanonicalComponent433 TargetPrediction433
open FiniteDependencyVariance
noncomputable section
variable {n : ℕ} {g : AtlasA.Graph n} (hg : AtlasA.simple g) (S : State (graph g))

def outside (i : Code n) :=
  ∑ u ∈ (S.active.biUnion S.bag)ᶜ, if tag ⊥ u = i then (1 : ℝ) else 0

def result (Q : SimpleGraph (Fin n)) := layout hg (output S Q) (output_sub S Q)

theorem result_hist (Q : SimpleGraph (Fin n)) (i : Code n) :
    (result hg S Q).hist i = (∑ x, read S x (region Q x) i) + outside S i := by
  unfold result
  rw [hist_slots]
  simp only [layout_tag]
  rw [← Finset.sum_add_sum_compl (S.active.biUnion S.bag)]
  congr 1
  · rw [← sum_bags]
    apply Finset.sum_congr rfl
    intro x _
    unfold read
    by_cases hx : x ∈ S.active
    · rw [if_pos hx,if_pos hx]
      exact Finset.sum_congr rfl fun u hu => by rw [block_tag S Q hx hu]
    · simp [hx]
  · apply Finset.sum_congr rfl
    intro u hu
    rw [isolated_tag S Q (Finset.mem_compl.mp hu)]

theorem result_deviation {Ω : Type*} [Fintype Ω] (w : Ω → ℝ) (hw : ∑ ω, w ω = 1)
    (Q : Ω → SimpleGraph (Fin n)) :
    deviation w (fun ω => (result hg S (Q ω)).hist) =
      deviation w (fun ω i => ∑ x, read S x (region (Q ω) x) i) := by
  unfold deviation
  apply congrArg (expect w)
  funext ω
  apply Finset.sum_congr rfl
  intro i _
  simp only [result_hist,expect,mul_add,Finset.sum_add_distrib,← Finset.sum_mul,hw,one_mul,
    add_sub_add_right_eq_sub]

end
end ryo.Planar.TargetBagObservation433
end Unit371
section Unit372
-- ryo.TargetLayoutDeviation433
namespace ryo.Planar.TargetBagObservation433
open scoped Classical
open SimpleGraph BagState TargetHistogram TargetCanonicalComponent433 ryo.PlaneDrawingBridge
open TargetCommonClass433 TargetPrivateLaw433
noncomputable section

variable {A : Type*} [Fintype A]

theorem fluct_eq {V L I : Type*} [Fintype V] [Fintype L] [Inhabited L] [Fintype I]
    [f : Fintype (V → L)] (D : Family A V L I) (a : A) {J : ℕ} (π : Fin J → Seed A V L) :
    fluct D a π = ∑ j : Fin J, deviation (uniform _) (fun ω i =>
      ∑ v, observeAt D (level D j.val) a (π j) v ω i) := by
  have he : f = (by clear f; infer_instance : Fintype (V → L)) := Subsingleton.elim _ _
  subst f
  rfl

variable {n : ℕ} {g : A → AtlasA.Graph n} (P : ∀ a, State (graph (g a)))

local instance instL (d k t : ℕ) : Inhabited (Label d k t) := ⟨fun _ => blank d k⟩

variable {d k t : ℕ}

def partition (D : Family A (Fin n) (Label d k t) (Code n))
    (a : A) (j : ℕ) (π : Seed A (Fin n) (Label d k t)) (ω : Sample n d k t) :=
  refined (D.graph a) (color D (level D j) a π) D.K (D.part a ω)

theorem layout_deviation (a : A) (hg : AtlasA.simple (g a)) (b : ℝ) (d k t J M : ℕ)
    (hk : 0 < k) (hd : ∀ x, (TargetQuotientRounds433.base (P a)).degree x ≤ d)
    (ε : ℝ) (he : 0 ≤ ε)
    (hM : ((Fintype.card (Label d k t) : ℝ)^bound d k t)^2 *
      ↑(bound d k t * bound d k t) ≤ ε^2 * M)
    (π : Fin J → Seed A (Fin n) (Label d k t)) :
    let D := family P b d k t (M * bound d k t * bound d k t)
    (∑ j : Fin J, deviation (uniform _) (fun ω =>
      (result hg (P a) (partition D a j.val (π j) ω)).hist)) ≤ (J * ε + 2) * n := by
  intro D
  have h := bag_deviation P a b d k t J M hk hd ε he hM π
  dsimp only at h
  rw [fluct_eq] at h
  refine le_trans ?_ (h.trans (mul_le_mul_of_nonneg_left (weight_le (P a)) (by positivity)))
  apply le_of_eq
  apply Finset.sum_congr rfl
  intro j _
  exact result_deviation hg (P a) (uniform _) (uniform_one (Sample n d k t))
    (partition D a j.val (π j))

end
end ryo.Planar.TargetBagObservation433
end Unit372
section Unit373
-- ryo.TargetTwoDisks433
namespace ryo.Planar.TargetTwoDisks433
open scoped Classical
open SimpleGraph BagState TargetHistogram TargetQuotientPart433 TargetQuotientRounds433
open TargetPrivateLaw433 TargetChoice TargetQuotientWindow433 ryo.StableTargets
open TargetPrivateRestrictedView

variable {n r s R : ℕ} {G J : SimpleGraph (Fin n)} {S : State G} {T : State J}
  {σ e : Equiv.Perm (Fin n)} {x y : Fin n} {W : Finset (Fin n)}

structure Both (S : State G) (T : State J) (e : Equiv.Perm (Fin n)) (W : Finset (Fin n))
    (x : Fin n) (r : ℕ) : Prop where
  left : ∀ z, within (base S) r x z → z ∈ W
  right : ∀ z, within (base T) r (e x) (e z) → z ∈ W

theorem Both.root (B : Both S T e W x R) : x ∈ W :=
  B.left _ (within_mono (within_refl _ _) (Nat.zero_le R))

theorem Both.reduce (B : Both S T e W x R) (h : r ≤ R) : Both S T e W x r :=
  ⟨fun _ hz => B.left _ (within_mono hz h), fun _ hz => B.right _ (within_mono hz h)⟩

theorem forward {F H : SimpleGraph (Fin n)} (e : Equiv.Perm (Fin n))
    (step : ∀ a b, within F r x a → within F r x b → F.Adj a b → H.Adj (e a) (e b))
    (h : within F r x y) : within H r (e x) (e y) := by
  have go {a z} (p : F.Walk a z) (i : ℕ) (ha : within F i x a) (hi : i+p.length ≤ r) :
      ∃ q : H.Walk (e a) (e z), q.length = p.length := by
    induction p generalizing i with
    | nil => exact ⟨.nil,rfl⟩
    | @cons a b z hab p ih =>
      rw [Walk.length_cons] at hi
      have hb := within_add ha (within_adj hab)
      obtain ⟨q,hq⟩ := ih (i+1) hb (by omega)
      exact ⟨.cons (step a b (within_mono ha (by omega)) (within_mono hb (by omega)) hab) q,
        by simp [hq]⟩
  obtain ⟨p,hp⟩ := h
  obtain ⟨q,hq⟩ := go p 0 (within_refl _ _) (by omega)
  exact ⟨q,hq.le.trans hp⟩

theorem Both.walk (B : Both S T e W x R)
    {F H : SimpleGraph (Fin n)} (hF : F ≤ base S) (hH : H ≤ base T)
    (ha : ∀ a ∈ W, ∀ b ∈ W, H.Adj (e a) (e b) ↔ F.Adj a b)
    (hr : r ≤ R) (z : Fin n) : within F r x z ↔ within H r (e x) (e z) := by
  have hl (a) (h : within F r x a) := B.left _ (within_mono (lift_walk hF h) hr)
  have ht (a) (h : within H r (e x) a) : e.symm a ∈ W :=
    B.right _ (by simpa using within_mono (lift_walk hH h) hr)
  constructor
  · exact forward e (fun a b u v => (ha a (hl _ u) b (hl _ v)).mpr)
  · intro h
    simpa using forward (H := F) e.symm
      (fun a b u v => by simpa using (ha _ (ht _ u) _ (ht _ v)).mp) h

theorem Both.base_walk (B : Both S T e W x R) (V : PhysicalViewOn S T σ e W)
    (hr : r ≤ R) (z : Fin n) :
    within (base S) r x z ↔ within (base T) r (e x) (e z) :=
  B.walk le_rfl le_rfl (fun _ ha _ hb => V.quotient_adj ha hb) hr z

theorem Both.shift (B : Both S T e W x R) (V : PhysicalViewOn S T σ e W)
    (h : within (base S) r x y) (hr : r+s ≤ R) : Both S T e W y s :=
  ⟨fun _ hz => B.left _ (within_mono (within_add h hz) hr),
   fun _ hz => B.right _ (within_mono (within_add ((B.base_walk V (by omega) _).mp h) hz) hr)⟩

end ryo.Planar.TargetTwoDisks433
end Unit373
section Unit374
-- ryo.TargetLocalBallot433
namespace ryo.Planar.TargetTwoDisks433
open scoped Classical
open SimpleGraph BagState TargetHistogram TargetQuotientPart433 TargetQuotientRounds433
open TargetPrivateLaw433 TargetChoice TargetQuotientWindow433 ryo.StableTargets
open TargetPrivateRestrictedView TargetBagObservation433 TargetCommonClass433
noncomputable section

variable {n r s R d k t : ℕ} {G J : SimpleGraph (Fin n)} {S : State G} {T : State J}
  {σ e : Equiv.Perm (Fin n)} {x y : Fin n} {W : Finset (Fin n)}

def rename (e : Equiv.Perm (Fin n)) (d k t : ℕ) : Equiv.Perm (Sample n d k t) :=
  Equiv.arrowCongr e (Equiv.refl _)

theorem Both.part_eq (B : Both S T e W x R) (V : PhysicalViewOn S T σ e W)
    (b : ℝ) (hk : 0 < k) (h : readRadius k t ≤ R) (ω : Sample n d k t) :
    (part S b d k t ω x).image e = part T b d k t (rename e d k t ω) (e x) := by
  have hv : View S T σ e x R t (stream ω) (stream (rename e d k t ω)) := by
    refine ⟨physicalView_restrict V (fun z hz => B.left _ (disk_mem.mp hz)),
      fun _ hi => B.base_walk V hi,?_⟩
    intro j hj z _
    simp [stream,hj,rename]
  apply part_transport hv b hk 0 _ x (within_refl _ _)
  unfold readRadius at h
  omega

theorem image_local {V U : Type*} [DecidableEq V] [DecidableEq U] (e : Equiv.Perm V) (f g : V → U)
    (P Q : Finset V) (he : P.image e = Q) (hf : ∀ z ∈ P, f z = g (e z)) :
    P.image f = Q.image g := by
  rw [← he, Finset.image_image]
  exact Finset.image_congr hf

theorem ballot_local {V L U : Type*} [Fintype V] [Fintype L] [Inhabited L] [Fintype U]
    (p q : (V → L) → V → Finset V) (hp : ∀ ω z, z ∈ p ω z) (hq : ∀ ω z, z ∈ q ω z)
    (f g : V → U) (π : Ticket (V → L) U) (x y : V) (E : Equiv.Perm (V → L))
    (h : ∀ ω, (p ω x).image f = (q (E ω) y).image g) :
    actualWin p hp f π x = actualWin q hq g π y :=
  draw_eq _ _ E (fun ω => observe_eq p (fun a v => ⟨v,hp a v⟩) f
    q (fun a v => ⟨v,hq a v⟩) g ω (E ω) x y (h ω)) π

theorem image_disk {F H : SimpleGraph (Fin n)} (e : Equiv.Perm (Fin n))
    (h : ∀ z, within F r x z ↔ within H r (e x) (e z)) :
    (disk F r x).image e = disk H r (e x) := by
  ext z
  obtain ⟨u,rfl⟩ := e.surjective z
  simp [Finset.mem_image,h]

variable {A : Type*} [Fintype A] {F : A → SimpleGraph (Fin n)} (P : ∀ a, State (F a))
  {a c : A}

local instance instL (d k t : ℕ) : Inhabited (Label d k t) := ⟨fun _ => blank d k⟩

theorem color_eq (B : Both (P a) (P c) e W x R)
    (V : PhysicalViewOn (P a) (P c) σ e W)
    (b : ℝ) (d k t K : ℕ) (hk : 0 < k) (g : A → Fin n → Class A (Fin n))
    (π : Seed A (Fin n) (Label d k t))
    (h : readRadius k t + readRadius k t ≤ R)
    (hg : ∀ z, within (base (P a)) (readRadius k t + readRadius k t) x z →
      g a z = g c (e z)) :
    color (family P b d k t K) g a π x = color (family P b d k t K) g c π (e x) := by
  unfold color
  apply ballot_local _ _ _ _ _ _ _ _ _ (rename e d k t)
  intro ω
  refine @image_local _ _ _ (fun _ _ => Classical.propDecidable _) e _ _ _ _ (B.part_eq V b hk (by omega) ω) ?_
  intro y hy
  have hw := disk_mem.mp (part_near (P a) b d k t hk ω x hy)
  have C := B.shift V hw (s := readRadius k t) h
  unfold palette
  refine @image_local _ _ _ ?_ e (g a) (g c) _ _ (image_disk e (C.base_walk V le_rfl)) ?_
  intro z hz
  exact hg z (within_add hw (disk_mem.mp hz))

end
end ryo.Planar.TargetTwoDisks433
end Unit374
section Unit375
-- ryo.TargetZoneTransport433
namespace ryo.Planar.TargetTwoDisks433
open scoped Classical
open SimpleGraph BagState TargetHistogram TargetQuotientPart433 TargetQuotientRounds433
open TargetPrivateLaw433 TargetChoice TargetQuotientWindow433 ryo.StableTargets
open TargetPrivateRestrictedView TargetBagObservation433 TargetCommonClass433
noncomputable section

variable {n r s R d k t K : ℕ} {G J : SimpleGraph (Fin n)} {S : State G} {T : State J}
  {σ e : Equiv.Perm (Fin n)} {x y : Fin n} {W : Finset (Fin n)} {U : Type*}

theorem Both.inner (B : Both S T e W x R) (V : PhysicalViewOn S T σ e W)
    (h : r ≤ R) : Both S T e (disk (base S) r x) x r :=
  ⟨fun _ hz => disk_mem.mpr hz,fun _ hz => disk_mem.mpr ((B.base_walk V h _).mpr hz)⟩

theorem Both.small (B : Both S T e W x R) (V : PhysicalViewOn S T σ e W)
    (w w' : Fin n → U) (h : K ≤ R)
    (hw : ∀ z, within (base S) K x z → w z = w' (e z)) :
    (region (monochrome (base T) w') (e x)).card ≤ K ↔
    (region (monochrome (base S) w) x).card ≤ K := by
  have hm : monochrome (base S) w ≤ base S := fun _ _ a => a.1
  have hn : monochrome (base T) w' ≤ base T := fun _ _ a => a.1
  have hd := image_disk e ((B.inner V h).walk hm hn (by
    intro a ha b hb
    have he := V.quotient_adj ((B.reduce h).left a (disk_mem.mp ha))
      ((B.reduce h).left b (disk_mem.mp hb))
    exact and_congr he (by rw [hw a (disk_mem.mp ha), hw b (disk_mem.mp hb)])) le_rfl)
  rw [small_region,small_region,← hd,Finset.card_image_of_injective _ e.injective]

theorem zone_size (S : State G) (w : Fin n → U) (K : ℕ) (b : ℝ) (hk : 0 < k)
    (ω : Sample n d k t) (z : Fin n) :
    (region (refined (base S) w K (part S b d k t ω)) z).card ≤ K+k := by
  rcases le_or_gt (region (monochrome (base S) w) z).card K with h|h
  · rw [refined_small _ _ _ _ _ h]
    omega
  · exact (Finset.card_le_card (refined_sub _ _ _ _ (part_self S b d k t ω) z h)).trans
      ((part_size S b (stream ω) t hk z).trans (Nat.le_add_left _ _))

theorem zone_disk (S : State G) (w : Fin n → U) (K : ℕ) (b : ℝ) (hk : 0 < k)
    (ω : Sample n d k t) (z : Fin n) :
    disk (refined (base S) w K (part S b d k t ω)) (K+k) z =
      region (refined (base S) w K (part S b d k t ω)) z :=
  Eq.symm <| (disk_dichotomy _ _ _).resolve_right
    (not_lt.mpr ((Finset.card_le_card (disk_sub _ _ _)).trans (zone_size S w K b hk ω z)))

theorem Both.zone (B : Both S T e W x R) (V : PhysicalViewOn S T σ e W)
    (w w' : Fin n → U) (K : ℕ) (b : ℝ) (hk : 0 < k) (ω : Sample n d k t)
    (h : K+k+K+readRadius k t ≤ R)
    (hw : ∀ z, within (base S) (K+k+K) x z → w z = w' (e z)) :
    (region (refined (base S) w K (part S b d k t ω)) x).image e =
      region (refined (base T) w' K (part T b d k t (rename e d k t ω))) (e x) := by
  rw [← zone_disk S w K b hk ω, ← zone_disk T w' K b hk (rename e d k t ω)]
  have hsub (M : SimpleGraph (Fin n)) (c : Fin n → U) (p : Fin n → Finset (Fin n)) :
      refined M c K p ≤ M := fun a z ha => ((refined_adj M c K p a z).mp ha).1
  apply image_disk e
  apply (B.inner V (r := K+k) (by omega)).walk (hsub _ _ _) (hsub _ _ _) _ le_rfl
  intro a ha z hz
  have ha' := disk_mem.mp ha
  have hz' := disk_mem.mp hz
  have H := B.shift V ha' (s := K+readRadius k t) (by omega)
  have Z := B.shift V hz' (s := K+readRadius k t) (by omega)
  have sm := H.small V w w' (K := K) (by omega) (fun u hu => hw _ (within_add ha' hu))
  have he := V.quotient_adj H.root Z.root
  rw [refined_adj,refined_adj]
  refine and_congr he (and_congr ?_ (or_congr sm ?_))
  · rw [hw a (within_mono ha' (by omega)),hw z (within_mono hz' (by omega))]
  · rw [← H.part_eq V b hk (by omega) ω,← Z.part_eq V b hk (by omega) ω]
    exact (Finset.image_injective e.injective).eq_iff

end
end ryo.Planar.TargetTwoDisks433
end Unit375
section Unit376
-- ryo.TargetBlockTransport433
namespace ryo.Planar.TargetTwoDisks433
open scoped Classical
open SimpleGraph BagState TargetHistogram TargetQuotientPart433 TargetQuotientRounds433
open TargetPrivateLaw433 TargetChoice TargetQuotientWindow433 ryo.StableTargets
open TargetPrivateRestrictedView TargetBagObservation433 TargetCommonClass433
open TargetCanonicalComponent433 TargetPrivateEdge433
noncomputable section

variable {n : ℕ} {G J : SimpleGraph (Fin n)} {S : State G} {T : State J}
  {σ e : Equiv.Perm (Fin n)} {x : Fin n} {W B C : Finset (Fin n)}

theorem inside_map (V : PhysicalViewOn S T σ e W) (hB : B ⊆ W) (he : B.image e = C)
    (u : Fin n) : u ∈ TargetBagObservation433.inside S B ↔ σ u ∈ TargetBagObservation433.inside T C := by
  subst C
  simp only [TargetBagObservation433.inside,Finset.mem_biUnion,Finset.mem_inter]
  constructor
  · rintro ⟨a,⟨ha,hab⟩,hu⟩
    refine ⟨e a,⟨(V.active a (hB hab)).mpr ha,Finset.mem_image_of_mem _ hab⟩,?_⟩
    rw [V.bag a (hB hab)]
    exact Finset.mem_image_of_mem _ hu
  · rintro ⟨z,⟨hz,hzb⟩,hu⟩
    obtain ⟨a,hab,rfl⟩ := Finset.mem_image.mp hzb
    rw [V.bag a (hB hab)] at hu
    exact ⟨a,⟨(V.active a (hB hab)).mp hz,hab⟩,by simpa [Finset.mem_image] using hu⟩

theorem block_map (V : PhysicalViewOn S T σ e W) (hB : B ⊆ W) (he : B.image e = C)
    (u v : Fin n) : (block S B).Adj u v ↔ (block T C).Adj (σ u) (σ v) := by
  change S.H.Adj u v ∧ u ∈ TargetBagObservation433.inside S B ∧ v ∈ TargetBagObservation433.inside S B ↔
    T.H.Adj (σ u) (σ v) ∧ σ u ∈ TargetBagObservation433.inside T C ∧ σ v ∈ TargetBagObservation433.inside T C
  rw [← inside_map V hB he,← inside_map V hB he]
  by_cases h : u ∈ TargetBagObservation433.inside S B ∧ v ∈ TargetBagObservation433.inside S B
  · obtain ⟨a,ha,hu⟩ := Finset.mem_biUnion.mp h.1
    obtain ⟨z,hz,hv⟩ := Finset.mem_biUnion.mp h.2
    rw [V.surviving a (hB (Finset.mem_inter.mp ha).2) z (hB (Finset.mem_inter.mp hz).2) u hu v hv]
  · simp only [h,and_false]

theorem tag_map (V : PhysicalViewOn S T σ e W) (hB : B ⊆ W) (he : B.image e = C)
    (u : Fin n) : tag (block S B) u = tag (block T C) (σ u) := by
  have H := block_map V hB he
  apply tag_eq σ
  · intro v
    constructor
    · exact fun h => reach_forward (σ := σ) (fun a z _ _ => (H a z).mp) h
    · intro h
      simpa using reach_forward (F' := block S B) (σ := σ.symm)
        (fun a z _ _ => by simpa using (H (σ.symm a) (σ.symm z)).mpr) h
  · exact fun a z _ _ => H a z

theorem read_map (V : PhysicalViewOn S T σ e W) (hB : B ⊆ W) (he : B.image e = C)
    (hx : x ∈ W) : read S x B = read T (e x) C := by
  funext i
  unfold TargetBagObservation433.read
  simp only [V.active x hx,V.bag x hx,Finset.sum_image σ.injective.injOn,
    tag_map V hB he]

end
end ryo.Planar.TargetTwoDisks433
end Unit376
section Unit377
-- ryo.TargetLevelTransport433
namespace ryo.Planar.TargetTwoDisks433
open scoped Classical
open SimpleGraph BagState TargetHistogram TargetQuotientPart433 TargetQuotientRounds433
open TargetPrivateLaw433 TargetChoice TargetQuotientWindow433 ryo.StableTargets
open TargetPrivateRestrictedView TargetBagObservation433 TargetCommonClass433
noncomputable section

def budget (k t K j : ℕ) := j * (K+k+K+readRadius k t+readRadius k t)

variable {A : Type*} [Fintype A] {n : ℕ} {F : A → SimpleGraph (Fin n)} (P : ∀ a, State (F a))
  {a c : A} {σ e : Equiv.Perm (Fin n)} {x : Fin n} {W : Finset (Fin n)}
  (V : PhysicalViewOn (P a) (P c) σ e W) (b : ℝ) (d k t K : ℕ) (hk : 0 < k)

attribute [local instance] instL

include V hk

theorem zone_step (j : ℕ)
    (ih : ∀ y, Both (P a) (P c) e W y (budget k t K j) →
      level (family P b d k t K) j a y = level (family P b d k t K) j c (e y))
    (B : Both (P a) (P c) e W x (budget k t K (j+1)))
    (π : Seed A (Fin n) (Label d k t)) (ω : Sample n d k t) :
    let D := family P b d k t K
    let Z := region (partition D a j π ω) x
    Z ⊆ W ∧ Z.image e = region (partition D c j π (rename e d k t ω)) (e x) := by
  intro D Z
  have hb : budget k t K (j+1) = budget k t K j + (K+k+K+readRadius k t+readRadius k t) :=
    Nat.succ_mul _ _
  constructor
  · intro z hz
    have h := zone_size (P a) (color D (level D j) a π) K b hk ω x
    have hsub : partition D a j π ω ≤ base (P a) :=
      fun _ _ he => ((refined_adj _ _ _ _ _ _).mp he).1
    exact B.left z (within_mono (lift_walk hsub (short (region_mem.mp hz) h)) (by omega))
  · apply B.zone V (color D (level D j) a π) (color D (level D j) c π) K b hk ω (by omega)
    intro y hy
    have C := B.shift V hy (s := readRadius k t + readRadius k t) (by omega)
    apply color_eq P C V b d k t K hk _ π le_rfl
    intro z hz
    exact ih z (B.shift V (within_add hy hz) (by omega))

theorem level_local (j : ℕ) (B : Both (P a) (P c) e W x (budget k t K j)) :
    level (family P b d k t K) j a x = level (family P b d k t K) j c (e x) := by
  induction j generalizing x with
  | zero =>
    apply (initial _ _ _ _ _).mpr
    change TargetBagObservation433.weight (P a) x = TargetBagObservation433.weight (P c) (e x)
    simp only [TargetBagObservation433.weight,V.active x B.root,V.bag x B.root,
      Finset.card_image_of_injective _ σ.injective]
  | succ j ih =>
    apply (next_level _ _ _ _ _ _).mpr
    refine ⟨ih (B.reduce (Nat.mul_le_mul_right _ (Nat.le_succ _))),?_⟩
    intro π
    have h (ω : Sample n d k t) := zone_step P V b d k t K hk j (fun _ h => ih h) B π ω
    let D := family P b d k t K
    have hread (ω : Sample n d k t) : observeAt D (level D j) a π x ω =
        observeAt D (level D j) c π (e x) (rename e d k t ω) :=
      read_map V (h ω).1 (h ω).2 B.root
    ext z
    constructor
    · rintro ⟨ω,rfl⟩
      exact ⟨_,(hread ω).symm⟩
    · rintro ⟨η,rfl⟩
      obtain ⟨ω,rfl⟩ := (rename e d k t).surjective η
      exact ⟨_,hread ω⟩

end
end ryo.Planar.TargetTwoDisks433
end Unit377
section Unit378
-- ryo.TargetRootZone433
namespace ryo.Planar.TargetTwoDisks433
open scoped Classical
open SimpleGraph BagState TargetHistogram TargetQuotientPart433 TargetQuotientRounds433
open TargetPrivateLaw433 TargetChoice TargetQuotientWindow433 ryo.StableTargets
open TargetBagObservation433 TargetCommonClass433 TargetCanonicalComponent433
open ryo.PlaneDrawingBridge BoundedConflict
noncomputable section

variable {n : ℕ} {g : AtlasA.Graph n} {B : PublicBounds}
  {σ e : Equiv.Perm (Fin n)} {x u : Fin n}

def rootRadius (B : PublicBounds) (r : ℕ) := 0 + (r+1)*(B.diameter+1)

theorem in_domain {G : SimpleGraph (Fin n)} (S : State G) (q : ℕ)
    (hx : x ∈ S.active) (hu : u ∈ S.bag x) : x ∈ supportRootDomain S q u :=
  (mem_supportRootDomain_iff _ _ _ _).mpr
    ⟨hx,u,S.contained x hx hu,within_mono (within_refl _ _) (Nat.zero_le _)⟩

theorem domain_ball (P : PublicPhysicalData g B) (τ : ℝ) (r : ℕ)
    (hx : x ∈ (TargetPrivateComponent433.terminal P τ).active)
    (hu : u ∈ (TargetPrivateComponent433.terminal P τ).bag x)
    (z : Fin n) (hz : within (base (TargetPrivateComponent433.terminal P τ)) r x z) :
    z ∈ supportRootDomain (TargetPrivateComponent433.terminal P τ) (rootRadius B r) u := by
  let S := TargetPrivateComponent433.terminal P τ
  apply quotient_ball_subset_supportRootDomain S B.diameter 0 r u x P.walk_bound P.self
    (in_domain S 0 hx hu)
  obtain ⟨p,hp⟩ := hz
  exact iterNbr_mono_steps (base S) {x} (show 0+p.length ≤ r by omega)
    (walk_end_mem_iterNbr _ p 0 {x} (by simp [iterNbr]))

variable {A : Type*} [Fintype A] {graphs : A → AtlasA.Graph n}
  (P : ∀ a, PublicPhysicalData (graphs a) B) {a c : A}

abbrev states (τ : ℝ) (a : A) := TargetPrivateComponent433.terminal (P a) τ

attribute [local instance] instL

theorem root_tag (τ b : ℝ) (d k t K J : ℕ) (hk : 0 < k) (j : Fin J)
    (π : Seed A (Fin n) (Label d k t)) (ω : Sample n d k t)
    (V : PhysicalViewOn (states P τ a) (states P τ c) σ e
      (supportRootDomain (states P τ a) (rootRadius B (budget k t K J)) u))
    (hd : ∀ z, e z ∈ supportRootDomain (states P τ c) (rootRadius B (budget k t K J)) (σ u) ↔
      z ∈ supportRootDomain (states P τ a) (rootRadius B (budget k t K J)) u) :
    let D := family (states P τ) b d k t K
    tag (output (states P τ a) (partition D a j.val π ω)) u =
    tag (output (states P τ c) (partition D c j.val π (rename e d k t ω))) (σ u) := by
  intro D
  let S := states P τ a
  let T := states P τ c
  let W := supportRootDomain S (rootRadius B (budget k t K J)) u
  by_cases h : u ∈ S.active.biUnion S.bag
  · obtain ⟨y,hy,hu⟩ := Finset.mem_biUnion.mp h
    have hw : y ∈ W := in_domain S _ hy hu
    have hy' := (V.active _ hw).mpr hy
    have hu' : σ u ∈ T.bag (e y) := by
      rw [show T.bag (e y) = _ from V.bag _ hw]
      exact Finset.mem_image_of_mem _ hu
    have hh : Both S T e W y (budget k t K J) :=
      ⟨domain_ball (P a) τ _ hy hu,fun z hz => (hd z).mp (domain_ball (P c) τ _ hy' hu' _ hz)⟩
    have hb : budget k t K (j.val+1) ≤ budget k t K J := Nat.mul_le_mul_right _ j.isLt
    have hz := zone_step (states P τ) V b d k t K hk j
      (fun _ h => level_local (states P τ) V b d k t K hk j h) (hh.reduce hb) π ω
    rw [block_tag _ _ hy hu,block_tag _ _ hy' hu']
    exact tag_map V hz.1 hz.2 u
  · have hn : σ u ∉ T.active.biUnion T.bag := by
      intro hm
      obtain ⟨z,hz,hv⟩ := Finset.mem_biUnion.mp hm
      obtain ⟨y,rfl⟩ := e.surjective z
      have hw := (hd y).mp (in_domain T _ hz hv)
      rw [show T.bag (e y) = _ from V.bag _ hw] at hv
      exact h (Finset.mem_biUnion.mpr ⟨y,(V.active _ hw).mp hz,by simpa [Finset.mem_image] using hv⟩)
    rw [isolated_tag _ _ h,isolated_tag _ _ hn]
    have h0 := tag_map V (Finset.empty_subset W) (Finset.image_empty (f := e)) u
    have zero {G : SimpleGraph (Fin n)} (R : State G) : block R ∅ = ⊥ := by
      ext v z
      simp [block,TargetBagObservation433.inside]
    rwa [zero,zero] at h0

end
end ryo.Planar.TargetTwoDisks433
end Unit378
section Unit379
-- ryo.TargetDecoderCost433
namespace ryo.Planar.TargetDecoderCost433
open scoped Classical
open SimpleGraph TargetChoice TargetPrivateComponent433 TargetPrivateEdge433
open TargetPrivateLaw433 TargetCanonicalComponent433 TargetDecoder433 TargetPrediction433
open TargetPhysicalDeletion433 ryo.PlaneDrawingBridge TCS500.Full.D
noncomputable section

variable {n : ℕ} {g : AtlasA.Graph n} {B : PublicBounds}

theorem loss_edges (hg : AtlasA.simple g) (H : SimpleGraph (Fin n)) (hs : H ≤ graph g)
    (D : Finset (Sym2 (Fin n))) :
    differentEdges g (matrix (H.deleteEdges (↑D : Set (Sym2 (Fin n))))) ≤
      ((graph g).edgeFinset \ H.edgeFinset).card + D.card := by
  rw [diff_eq]
  refine le_trans ?_ (Finset.card_union_le ((graph g).edgeFinset \ H.edgeFinset) D)
  apply Finset.card_le_card_of_injOn (fun p : Fin n × Fin n => s(p.1,p.2))
  · rintro ⟨x,y⟩ hxy
    obtain ⟨_,hne⟩ := (mem_pairs _ _).mp hxy
    simp only [matrix] at hne
    have hx : (graph g).Adj x y := by
      by_contra hn
      have ha : ¬H.Adj x y := fun h => hn (hs h)
      exact hne (by simp [deleteEdges_adj,ha,Bool.eq_false_iff.mpr (mt (adj_true hg x y).mpr hn)])
    apply Finset.mem_union.mpr
    by_cases h : H.Adj x y
    · right
      by_contra hd
      apply hne
      simp [(adj_true hg x y).mp hx]
      exact ⟨h,hd⟩
    · exact Or.inl (Finset.mem_sdiff.mpr ⟨mem_edgeFinset.mpr hx,mt mem_edgeFinset.mp h⟩)
  · rintro ⟨a,b⟩ hab ⟨x,y⟩ hxy he
    have h1 : a < b := ((mem_pairs _ _).mp hab).1
    have h2 : x < y := ((mem_pairs _ _).mp hxy).1
    change s(a,b) = s(x,y) at he
    rcases Sym2.eq_iff.mp he with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · rfl
    · exact (lt_asymm h1 h2).elim

end
end ryo.Planar.TargetDecoderCost433
end Unit379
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

theorem output_loss {U T : Type*} (w : Fin n → U) (K : ℕ) (p : Fin n → T) :
    (S.H.edgeFinset \ (output S (refined (base S) w K p)).edgeFinset).card ≤
      (separated S w).card + (separated S p).card := by
  let Q := refined (base S) w K p
  let C := separated S w ∪ separated S p
  refine le_trans ?_ (Finset.card_union_le _ _)
  rw [← Finset.card_image_of_injective C Subtype.val_injective]
  apply Finset.card_le_card
  intro z hz
  obtain ⟨hz,hno⟩ := Finset.mem_sdiff.mp hz
  let e : Edge S := ⟨z,hz⟩
  refine Finset.mem_image.mpr ⟨e,?_,rfl⟩
  by_contra hne
  simp only [C,Finset.mem_union,separated,Finset.mem_filter,Finset.mem_univ,true_and,
    not_or,not_not] at hne
  obtain ⟨ha,hc,u,hu,v,hv,h,heq⟩ := endpoints S e
  have hr : Q.Reachable (src S e) (dst S e) := by
    by_cases he : src S e = dst S e
    · rw [he]
    · exact ((refined_adj _ _ _ _ _ _).mpr
        ⟨⟨he,ha,hc,u,hu,v,hv,h⟩,hne.1,Or.inr hne.2⟩ : Q.Adj (src S e) (dst S e)).reachable
  apply hno
  change e.val ∈ (output S Q).edgeFinset
  rw [← heq,mem_edgeFinset]
  exact ⟨h,src S e,ha,hu,dst S e,hc,hv,hr⟩

theorem edit {g : AtlasA.Graph n} (hg : AtlasA.simple g) (R : State (graph g))
    {U T : Type*} (w : Fin n → U) (K : ℕ) (p : Fin n → T) :
    differentEdges g (result hg R (refined (base R) w K p)).graph ≤
      ((graph g).edgeFinset \ R.H.edgeFinset).card +
      ((separated R w).card + (separated R p).card) := by
  let Q := refined (base R) w K p
  have h := TargetDecoderCost433.loss_edges hg (output R Q) (output_sub R Q) ∅
  simp only [Finset.coe_empty,deleteEdges_empty,Finset.card_empty,add_zero] at h
  exact h.trans ((TargetChoice.card_sdiff_triangle _ R.H.edgeFinset _).trans
    (Nat.add_le_add_left (output_loss R w K p) _))

end
end ryo.Planar.TargetSeparatedEdges433
end Unit380
section Unit381
-- ryo.TargetWinnerEdit433
namespace ryo.Planar.TargetSeparatedEdges433
open scoped Classical
open SimpleGraph BagState TargetHistogram TargetQuotientRounds433
open TargetBagObservation433 ryo.PlaneDrawingBridge TCS500.Full.D
noncomputable section

variable {n : ℕ} {g : AtlasA.Graph n} (hg : AtlasA.simple g) (S : State (graph g))
  {Ω U : Type*} [Fintype Ω] [Nonempty Ω] [Fintype U]

theorem count_sep {T : Type*} [DecidableEq T] (w : Fin n → T) :
    (∑ e : Edge S, if w (src S e) ≠ w (dst S e) then (1 : ℕ) else 0) =
      (separated S w).card := by
  rw [← Finset.sum_filter]
  simp only [Finset.sum_const,smul_eq_mul,mul_one]
  apply congrArg Finset.card
  ext e
  simp [sep_iff]

variable (p : Ω → Fin n → Finset (Fin n)) (hp : ∀ ω x, x ∈ p ω x) (fine : Fin n → U)

theorem win_sep :
    Fintype.card Ω * (∑ π : Ticket Ω U, (separated S (winner p
      (fun ω v => ⟨v,hp ω v⟩) fine π)).card) ≤
    2 * Fintype.card (Ticket Ω U) * (∑ ω, (separated S (p ω)).card) := by
  have h := winner_cost p (fun ω v => ⟨v,hp ω v⟩) fine (src S) (dst S) (fun _ => 1)
  simpa only [count_sep] using h

def chosen (π : Ticket Ω U) := winner p (fun ω v => ⟨v,hp ω v⟩) fine π

theorem win_edit (K : ℕ) :
    (∑ π : Ticket Ω U, ∑ ω, differentEdges g
      (result hg S (refined (base S) (chosen p hp fine π) K (p ω))).graph) ≤
    Fintype.card (Ticket Ω U) * (Fintype.card Ω *
      ((graph g).edgeFinset \ S.H.edgeFinset).card + 3 * ∑ ω, (separated S (p ω)).card) := by
  let A := ((graph g).edgeFinset \ S.H.edgeFinset).card
  let W := fun π => (separated S (chosen p hp fine π)).card
  let C := fun ω => (separated S (p ω)).card
  calc
    _ ≤ ∑ π : Ticket Ω U, ∑ ω, (A + (W π + C ω)) :=
      Finset.sum_le_sum fun π _ => Finset.sum_le_sum fun ω _ =>
        edit hg S (chosen p hp fine π) K (p ω)
    _ = Fintype.card (Ticket Ω U) * (Fintype.card Ω * A) +
        (Fintype.card Ω * (∑ π, W π) + Fintype.card (Ticket Ω U) * ∑ ω, C ω) := by
      simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,
        smul_eq_mul,Finset.mul_sum]
    _ ≤ Fintype.card (Ticket Ω U) * (Fintype.card Ω * A) +
        (2 * Fintype.card (Ticket Ω U) * (∑ ω, C ω) +
        Fintype.card (Ticket Ω U) * ∑ ω, C ω) :=
      Nat.add_le_add_left (Nat.add_le_add_right (win_sep S p hp fine) _) _
    _ = _ := by unfold A C; ring

end
end ryo.Planar.TargetSeparatedEdges433
end Unit381
section Unit382
-- ryo.TargetRefinedEdit433
namespace ryo.Planar.TargetSeparatedEdges433
open scoped Classical
open SimpleGraph BagState TargetHistogram TargetQuotientRounds433 TargetQuotientPart433
open TargetBagObservation433 ryo.PlaneDrawingBridge TCS500.Full.D TargetPrivateLaw433
open TargetCommonClass433 TargetPhysicalDeletion433 TargetPrivateComponent433 TargetChoice
noncomputable section
variable {n : ℕ} {g : AtlasA.Graph n} (hg : AtlasA.simple g) (S : State (graph g))

abbrev Ballot (V L U : Type*) [Fintype V] [Fintype L] := Ticket (V → L) U

def ballot {U V L : Type*} [Fintype U] [Fintype V] [Fintype L] [Inhabited L]
    (p : (V → L) → Fin n → Finset (Fin n)) (hp : ∀ ω x, x ∈ p ω x)
    (fine : Fin n → U) (π : Ballot V L U) := chosen p hp fine π

theorem sum_edit {U V L : Type*} [Fintype U] [Fintype V] [Fintype L] [Inhabited L]
    [f : Fintype (V → L)] [ft : Fintype (Ballot V L U)]
    (p : (V → L) → Fin n → Finset (Fin n)) (hp : ∀ ω x, x ∈ p ω x)
    (fine : Fin n → U) (K : ℕ) :
    (∑ π : Ballot V L U, ∑ ω, (differentEdges g
      (result hg S (refined (base S) (ballot p hp fine π) K (p ω))).graph : ℝ)) ≤
    Fintype.card (Ballot V L U) * ((Fintype.card (V → L) : ℝ) *
      ((graph g).edgeFinset \ S.H.edgeFinset).card + 3 * ∑ ω, ((separated S (p ω)).card : ℝ)) := by
  have he : f = (by clear f; infer_instance : Fintype (V → L)) := Subsingleton.elim _ _
  have ht : ft = (by clear ft; infer_instance : Fintype (Ballot V L U)) := Subsingleton.elim _ _
  subst ft
  subst f
  have h := Nat.cast_le (α := ℝ) |>.mpr (win_edit hg S p hp fine K)
  push_cast at h
  exact h

local instance instL (d k t : ℕ) : Inhabited (Label d k t) := ⟨fun _ => blank d k⟩

set_option maxHeartbeats 500000 in
theorem layout_edit {A : Type*} [Fintype A] {graphs : A → AtlasA.Graph n}
    (P : ∀ a, State (graph (graphs a))) (a : A) (hs : AtlasA.simple (graphs a))
    (b : ℝ) (d k t K : ℕ) (c : ℝ)
    [ft : Fintype (Seed A (Fin n) (Label d k t))]
    (hc : (∑ ω : Sample n d k t, ((separated (P a) (part (P a) b d k t ω)).card : ℝ)) ≤
      Fintype.card (Sample n d k t) * c) (j : ℕ) :
    let D := family P b d k t K
    let T := Seed A (Fin n) (Label d k t)
    (∑ π : T, ∑ ω : Sample n d k t, (differentEdges (graphs a)
      (result hs (P a) (partition D a j π ω)).graph : ℝ)) ≤
    Fintype.card T * ((Fintype.card (Sample n d k t) : ℝ) *
      ((((graph (graphs a)).edgeFinset \ (P a).H.edgeFinset).card : ℝ) + 3*c)) := by
  intro D T
  have h := sum_edit hs (P a) (D.part a) (D.self a) (palette D (level D j) a) K
  refine h.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  rw [mul_add, mul_left_comm _ (3 : ℝ)]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hc (by norm_num))

end
end ryo.Planar.TargetSeparatedEdges433
end Unit382
section Unit383
-- ryo.TargetPublicEdit433
namespace ryo.Planar.TargetChoice
open scoped Classical
open TargetFinalMarkedCut TargetPrivateComponent433 ryo.PlaneDrawingBridge
open PublicHistory
noncomputable section

theorem sum_public_loss {E : Type*} [DecidableEq E] (S : ℕ → Type) [∀ i, Fintype (S i)]
    (p : ∀ i, S i → ℝ) (hp : ∀ i u, 0 ≤ p i u) (hp1 : ∀ i, ∑ u, p i u = 1)
    (A : ∀ i, Hist S i → Finset E) (N : ℕ) :
    (∑ h ∈ allHist S N, weight S p N h * (((A 0 PUnit.unit \ A N h).card : ℕ) : ℝ)) ≤
      ∑ i ∈ Finset.range N, ∑ h ∈ allHist S (i+1), weight S p (i+1) h *
        (((A i h.1 \ A (i+1) h).card : ℕ) : ℝ) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ]
    apply le_trans _ (add_le_add_left ih _)
    have prev :
        (∑ h ∈ allHist S (N+1), weight S p (N+1) h *
          (((A 0 PUnit.unit \ A N h.1).card : ℕ) : ℝ)) =
          ∑ h ∈ allHist S N, weight S p N h * (((A 0 PUnit.unit \ A N h).card : ℕ) : ℝ) := by
      rw [allHist,Finset.sum_product]
      apply Finset.sum_congr rfl
      intro h _
      simp only [weight,← Finset.sum_mul,← Finset.mul_sum,hp1,mul_one]
    rw [← prev,← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro h _
    rw [← mul_add]
    apply mul_le_mul_of_nonneg_left _ (weight_nonneg S p hp _ h)
    exact_mod_cast card_sdiff_triangle (A 0 PUnit.unit) (A N h.1) (A (N+1) h)

theorem canonical_terminal_edit
    {n : ℕ} (g : AtlasA.Graph n)
    (hg : AtlasA.simple g) (hp : AtlasA.plane g)
    (ρ : ℝ) (hρ : 0 < ρ) (N : ℕ)
    (τ : ℝ) (hτ : 0 ≤ τ) :
    let P := canonicalPublicHistory g hg hp ρ hρ N
    let W := fun (i : ℕ) (h : PublicHistory.Hist (publicSeed n ρ hρ) i) =>
      PublicHistory.weight (publicSeed n ρ hρ)
        (fun j u => jointSeedWeight u) i h
    (∑ h ∈ allHist (publicSeed n ρ hρ) N, W N h *
      (((graph g).edgeFinset \ (terminal (P N h) τ).H.edgeFinset).card : ℝ)) ≤
      (N : ℝ) * (6 * ρ * originalMass g) +
        (15 / 16 : ℝ) ^ N * residualCount (initialRoundData g) +
        2 * τ *
          ((3 * 2 ^ (2 * ((publicBounds n ρ hρ N).degree + 1)) +
            (publicBounds n ρ hρ N).degree : ℕ) : ℝ) * originalMass g := by
  intro P W
  let Seed := publicSeed n ρ hρ
  let A := fun i (h : Hist Seed i) => (P i h).round.state.H.edgeFinset
  have hA : A 0 PUnit.unit = (graph g).edgeFinset := by
    unfold A P
    rw [canonicalPublicHistory_initial]
    rfl
  have hp0 : ∀ i (u : Seed i), 0 ≤ jointSeedWeight u := by
    intro i u
    let b := publicBounds n ρ hρ i
    let p := choosePublicRoundNumerics ρ hρ b.degree
    let req := ryo.Planar.BagRoundParameterChoice.required
      p.τ p.positiveThreshold b.degree p.windowCount (5 ^ p.radiusCount)
    let k : Fin p.windowCount → ℕ := fun j =>
      ryo.Planar.GapWindowChoice.exponent b.exponent req j
    let T : Fin p.windowCount → ℕ := fun j => p.windowCount * (2 * k j + 1)
    have hT : ∀ j, 0 < T j := fun j => Nat.mul_pos p.positiveWindows (by omega)
    exact (jointSeedWeight_pos p.positiveWindows p.positiveRadii hT u).le
  have hp1 : ∀ i, ∑ u : Seed i, jointSeedWeight u = 1 := by
    intro i
    let b := publicBounds n ρ hρ i
    let p := choosePublicRoundNumerics ρ hρ b.degree
    let req := ryo.Planar.BagRoundParameterChoice.required
      p.τ p.positiveThreshold b.degree p.windowCount (5 ^ p.radiusCount)
    let k : Fin p.windowCount → ℕ := fun j =>
      ryo.Planar.GapWindowChoice.exponent b.exponent req j
    let T : Fin p.windowCount → ℕ := fun j => p.windowCount * (2 * k j + 1)
    have hT : ∀ j, 0 < T j := fun j => Nat.mul_pos p.positiveWindows (by omega)
    exact jointSeedWeight_sum_one p.positiveWindows p.positiveRadii hT
  have hl := sum_public_loss Seed (fun _ u => jointSeedWeight u) hp0 hp1 A N
  rw [hA] at hl
  have hcost := canonical_public_with_final_cleanup_bound g hg hp ρ hρ N τ hτ
  refine le_trans ?_ hcost
  dsimp only
  let D := fun h : Hist Seed N => (((A N h \ (terminal (P N h) τ).H.edgeFinset).card : ℕ) : ℝ)
  refine le_trans (b := (∑ h ∈ allHist Seed N, W N h *
    ((((graph g).edgeFinset \ A N h).card : ℕ) : ℝ)) +
    ∑ h ∈ allHist Seed N, W N h * D h) ?_ ?_
  · rw [← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro h _
    rw [← mul_add]
    apply mul_le_mul_of_nonneg_left _ (weight_nonneg Seed _ hp0 N h)
    unfold D
    exact_mod_cast card_sdiff_triangle (graph g).edgeFinset (A N h) (terminal (P N h) τ).H.edgeFinset
  · apply add_le_add _ le_rfl
    refine hl.trans ?_
    apply Finset.sum_le_sum
    intro i _
    apply Finset.sum_le_sum
    intro h _
    apply mul_le_mul_of_nonneg_left _ (weight_nonneg Seed _ hp0 (i+1) h)
    unfold publicPhysicalCost
    exact Nat.cast_le.mpr (Nat.le_add_right _ _)

end
end ryo.Planar.TargetChoice
end Unit383
section Unit384
-- ryo.TargetPublicTolerance433
namespace ryo.Planar.TargetChoice
open scoped Classical
open TargetFinalMarkedCut TargetPrivateComponent433 ryo.PlaneDrawingBridge
open PublicHistory TargetPhysicalDeletion433
noncomputable section

theorem residual_mass {n : ℕ} {g : AtlasA.Graph n} (R : RoundData g) :
    residualCount R ≤ originalMass g := by
  unfold residualCount originalMass
  rw [Fintype.sum_prod_type]
  apply Finset.sum_le_sum
  intro u _
  simp only [Finset.sum_boole]
  apply Nat.cast_le.mpr
  apply le_trans _ (Nat.le_add_left _ _)
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  apply Finset.card_le_card
  intro v hv
  exact ((graph g).mem_neighborFinset u v).mpr (R.state.surviving (Finset.mem_filter.mp hv).2.1)

def publicFactor (b : PublicBounds) : ℝ :=
  ((3 * 2 ^ (2 * (b.degree + 1)) + b.degree : ℕ) : ℝ)

theorem tolerance_small (x a : ℝ) (hx : 0 < x) (ha : 0 ≤ a) :
    ∃ t : ℝ, 0 < t ∧ a * t ≤ x := by
  refine ⟨x / (a+1),by positivity,?_⟩
  rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
  nlinarith

theorem public_tolerance (δ : ℝ) (hδ : 0 < δ) :
    ∃ (N : ℕ) (ρ : ℝ) (hρ : 0 < ρ) (τ : ℝ), 0 < τ ∧
    ∀ {n : ℕ} {g : AtlasA.Graph n} (hg : AtlasA.simple g) (pg : AtlasA.plane g),
    let P := canonicalPublicHistory g hg pg ρ hρ N
    let S := publicSeed n ρ hρ
    (∑ h ∈ allHist S N, weight S (fun _ u => jointSeedWeight u) N h *
      (((graph g).edgeFinset \ (terminal (P N h) τ).H.edgeFinset).card : ℝ)) ≤ δ * n := by
  have h : 0 < δ / 21 := by positivity
  obtain ⟨N,hn⟩ := exists_pow_lt_of_lt_one h (show (15/16 : ℝ) < 1 by norm_num)
  obtain ⟨ρ,hρ,hr⟩ := tolerance_small _ (N*6) h (by positivity)
  let B := publicBounds 0 ρ hρ N
  obtain ⟨τ,hτ,ht⟩ := tolerance_small _ (2 * publicFactor B) h (by unfold publicFactor; positivity)
  refine ⟨N,ρ,hρ,τ,hτ,?_⟩
  intro n g hg pg P S
  refine (canonical_terminal_edit g hg pg ρ hρ N τ hτ.le).trans ?_
  change (N : ℝ) * (6 * ρ * originalMass g) + (15 / 16 : ℝ)^N * residualCount (initialRoundData g) +
    2 * τ * publicFactor (publicBounds n ρ hρ N) * originalMass g ≤ δ * n
  rw [publicBounds_order_free n 0 ρ hρ N]
  have hm := originalMass_le_seven hg pg
  have hm0 : 0 ≤ originalMass g := Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
  have ha := mul_le_mul_of_nonneg_right hr hm0
  have hb := mul_le_mul_of_nonneg_right hn.le hm0
  have hc := mul_le_mul_of_nonneg_right ht hm0
  have hd := mul_le_mul_of_nonneg_left (residual_mass (initialRoundData g))
    (show 0 ≤ (15/16 : ℝ)^N by positivity)
  unfold B at hc
  linarith only [ha,hb,hc,hd,mul_le_mul_of_nonneg_left hm hδ.le]

end
end ryo.Planar.TargetChoice
end Unit384
section Unit385
-- ryo.TargetExpectedRule433
namespace ryo.Planar.TargetExpectedRule433
open scoped Classical
open TargetChoice TargetChoice.PublicHistory TargetPrivateComponent433 TargetPrivateLaw433
open TargetCanonicalComponent433 TargetDecoder433 TargetPrediction433 TargetDecoderCost433
open ryo.PlaneDrawingBridge TCS500.Full.D
noncomputable section

theorem public_probability (n : ℕ) (ρ : ℝ) (hρ : 0 < ρ) (N : ℕ) :
    let Seed := publicSeed n ρ hρ
    let W := weight Seed (fun _ u => jointSeedWeight u) N
    (∀ h, 0 < W h) ∧ (∑ h ∈ allHist Seed N, W h) = 1 := by
  intro Seed W
  have hp0 : ∀ i (u : Seed i), 0 < jointSeedWeight u := by
    intro i u
    let b := publicBounds n ρ hρ i
    let p := choosePublicRoundNumerics ρ hρ b.degree
    let req := ryo.Planar.BagRoundParameterChoice.required
      p.τ p.positiveThreshold b.degree p.windowCount (5 ^ p.radiusCount)
    let k : Fin p.windowCount → ℕ := fun j =>
      ryo.Planar.GapWindowChoice.exponent b.exponent req j
    let T : Fin p.windowCount → ℕ := fun j => p.windowCount * (2 * k j + 1)
    have hT : ∀ j, 0 < T j := fun j => Nat.mul_pos p.positiveWindows (by omega)
    exact (jointSeedWeight_pos p.positiveWindows p.positiveRadii hT u)
  have hp1 : ∀ i, ∑ u : Seed i, jointSeedWeight u = 1 := by
    intro i
    let b := publicBounds n ρ hρ i
    let p := choosePublicRoundNumerics ρ hρ b.degree
    let req := ryo.Planar.BagRoundParameterChoice.required
      p.τ p.positiveThreshold b.degree p.windowCount (5 ^ p.radiusCount)
    let k : Fin p.windowCount → ℕ := fun j =>
      ryo.Planar.GapWindowChoice.exponent b.exponent req j
    let T : Fin p.windowCount → ℕ := fun j => p.windowCount * (2 * k j + 1)
    have hT : ∀ j, 0 < T j := fun j => Nat.mul_pos p.positiveWindows (by omega)
    exact jointSeedWeight_sum_one p.positiveWindows p.positiveRadii hT
  refine ⟨?_,weight_sum_one Seed _ hp1 N⟩
  unfold W
  clear W
  induction N with
  | zero => intro h; simp [weight]
  | succ N ih =>
    rintro ⟨h,u⟩
    exact mul_pos (ih h) (hp0 N u)

end
end ryo.Planar.TargetExpectedRule433
end Unit385
section Unit386
-- ryo.TargetRefinedDecoder433
namespace ryo.Planar.TargetRefinedDecoder433
open scoped Classical
open SimpleGraph BagState TargetHistogram TargetQuotientPart433 TargetQuotientRounds433
open TargetPrivateLaw433 TargetChoice TargetTwoDisks433 TargetDecoder433
open TargetBagObservation433 TargetCommonClass433 TargetCanonicalComponent433
open ryo.PlaneDrawingBridge TargetPrediction433
noncomputable section

abbrev Input (n : ℕ) := {g : AtlasA.Graph n // AtlasA.simple g ∧ AtlasA.plane g}

variable {n : ℕ} {g g' : AtlasA.Graph n}
attribute [local instance] TargetTwoDisks433.instL

abbrev Draw (n d k t : ℕ) := Seed (Input n) (Fin n) (Label d k t)

def data (p : ℝ) (hp : 0 < p) (N : ℕ)
    (h : PublicHistory.Hist (publicSeed n p hp) N) (a : Input n) :=
  canonicalPublicHistory a.val a.property.1 a.property.2 p hp N N h

def rad (p : ℝ) (hp : 0 < p) (N k t K J : ℕ) :=
  publicUniformRadius p hp N (rootRadius (publicBounds 0 p hp N) (budget k t K J))

variable (p : ℝ) (hp : 0 < p) (N : ℕ) (τ b : ℝ) (d k t K J : ℕ)
  (h : PublicHistory.Hist (publicSeed n p hp) N) (j : Fin J) (π : Draw n d k t)

def sampleLayout (a : Input n) (ω : Sample n d k t) :=
  let P := states (data p hp N h) τ
  let D := family P b d k t K
  result a.property.1 (P a) (partition D a j.val π ω)

def forecast (g : AtlasA.Graph n) (u : Fin n) (i : Code n) : ℝ :=
  if hg : AtlasA.simple g ∧ AtlasA.plane g then
    (∑ ω, if ((sampleLayout p hp N τ b d k t K J h j π ⟨g,hg⟩ ω).loc u).1 = i
      then (1 : ℝ) else 0) / Fintype.card (Sample n d k t)
  else 0

theorem forecast_mean (a : Input n) (i : Code n) :
    prediction (forecast p hp N τ b d k t K J h j π a.val) i =
    (∑ ω, (sampleLayout p hp N τ b d k t K J h j π a ω).hist i) /
       Fintype.card (Sample n d k t) := by
  unfold prediction forecast
  simp only [dif_pos a.property,hist_slots]
  rw [← Finset.sum_div,Finset.sum_comm]

theorem forecast_local (hk : 0 < k)
    (hg : AtlasA.simple g) (hg' : AtlasA.simple g') (pg : AtlasA.plane g) (pg' : AtlasA.plane g')
    (u v : Fin n) (hne : TCS500.Full.D.nearRoot g g' (rad p hp N k t K J) u v) :
    forecast p hp N τ b d k t K J h j π g u = forecast p hp N τ b d k t K J h j π g' v := by
  let P := canonicalPublicHistory g hg pg p hp N
  let Q := canonicalPublicHistory g' hg' pg' p hp N
  let q := rootRadius (publicBounds n p hp N) (budget k t K J)
  let R := publicBackwardRadius n p hp N q
  have hn : TCS500.Full.D.nearRoot g g' (R 0 + 1) u v := by
    unfold rad at hne
    rw [publicBounds_order_free 0 n p hp N,publicUniformRadius_eq n] at hne
    exact hne
  obtain ⟨σ,root,hw,all⟩ := public_history_local_views_of_radius_schedule g g' hg hg' p hp
    P Q (canonicalPublicHistory_initial g hg pg p hp N)
    (canonicalPublicHistory_initial g' hg' pg' p hp N)
    (canonicalPublicHistory_invariant g hg pg p hp N)
    (canonicalPublicHistory_invariant g' hg' pg' p hp N) R
    (by intro i hi; simpa only [R,publicOuterRadius] using publicBackwardRadius_step n p hp N q i hi)
    (fun i hi => publicBackwardRadius_le_initial n p hp N q i hi) u v hn
  have endR : R N = q := publicBackwardRadius_terminal n p hp N q
  have maxR : q ≤ R 0 := endR.ge.trans (publicBackwardRadius_le_initial n p hp N q N le_rfl)
  have last := all N le_rfl h
  rw [endR] at last
  obtain ⟨ρ,V,dom⟩ := last
  funext i
  unfold forecast
  rw [dif_pos ⟨hg,pg⟩,dif_pos ⟨hg',pg'⟩,← root]
  congr 1
  apply Fintype.sum_equiv (rename ρ d k t)
  intro ω
  unfold sampleLayout TargetBagObservation433.result
  simp only [layout_tag]
  have hm := root_tag (data p hp N h) (a := ⟨g,hg,pg⟩) (c := ⟨g',hg',pg'⟩)
    τ b d k t K J hk j π ω (σ := σ) (e := ρ) (u := u)
    (cleanup V (fun x hx => ((mem_supportRootDomain_iff _ _ _ _).mp hx).1) τ) dom
  dsimp only at hm
  rw [hm]

end
end ryo.Planar.TargetRefinedDecoder433
end Unit386
section Unit387
-- ryo.TargetCombinedLoss433
namespace ryo.Planar.TargetCombinedLoss433
open scoped Classical
open TargetHistogram FiniteDependencyVariance TCS500.Full.D
noncomputable section

variable {n m J : ℕ} {G : UG n} {D : Dictionary m}
  {T Ω : Type*} [Fintype T] [Fintype Ω] [Nonempty Ω]

theorem mean_loss (L : Ω → Layout G D) (K : Fin n → Fin m → ℝ)
    (hp : ∀ i, prediction K i = (∑ ω, (L ω).hist i) / Fintype.card Ω) :
    (∑ ω, loss (L ω) K) = (∑ ω, (differentEdges G (L ω).graph : ℝ)) +
      Fintype.card Ω * deviation (uniform Ω) (fun ω => (L ω).hist) := by
  have hc : (Fintype.card Ω : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have h (f : Ω → ℝ) : expect (uniform Ω) f = (∑ ω, f ω) / Fintype.card Ω := by
    unfold expect uniform
    rw [← Finset.mul_sum, one_div,div_eq_inv_mul]
  unfold loss deviation
  rw [Finset.sum_add_distrib,h,mul_div_cancel₀ _ hc]
  simp only [h,hp]

theorem combine (L : Fin J → T → Ω → Layout G D) (K : Fin J → T → Fin n → Fin m → ℝ)
    (hp : ∀ j π i, prediction (K j π) i = (∑ ω, (L j π ω).hist i) / Fintype.card Ω)
    (A c : ℝ)
    (he : ∀ j, (∑ π, ∑ ω, (differentEdges G (L j π ω).graph : ℝ)) ≤
      Fintype.card T * ((Fintype.card Ω : ℝ) * A))
    (hd : ∀ π, (∑ j, deviation (uniform Ω) (fun ω => (L j π ω).hist)) ≤ J * c) :
    (∑ z : Fin J × T × Ω, loss (L z.1 z.2.1 z.2.2) (K z.1 z.2.1)) ≤
      Fintype.card (Fin J × T × Ω) * (A + c) := by
  simp only [Fintype.sum_prod_type,mean_loss _ _ (hp _ _),Finset.sum_add_distrib]
  have h1 := Finset.sum_le_sum (s := Finset.univ) (fun j _ => he j)
  have h2 := Finset.sum_le_sum (s := Finset.univ) (fun π _ => hd π)
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at h1 h2
  simp only [← Finset.mul_sum]
  rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin J)))
    (t := (Finset.univ : Finset T)) (f := fun j π =>
      deviation (uniform Ω) (fun ω => (L j π ω).hist))]
  refine (add_le_add h1 (mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg (Fintype.card Ω)))).trans_eq ?_
  rw [Fintype.card_prod,Fintype.card_prod,Fintype.card_fin]
  push_cast
  ring

end
end ryo.Planar.TargetCombinedLoss433
end Unit387
section Unit388
-- ryo.TargetRuleAssembly433
namespace ryo.Planar.TargetCombinedLoss433
open scoped Classical
open TCS500.Full.D
noncomputable section

variable {n m r : ℕ} {U Z : Type} [Fintype Z] [Nonempty Z]

theorem weight_sum (S : Finset U) (w : U → ℝ) (f : U → Z → ℝ) :
    (∑ y : ↥S × Z, w y.1.val / Fintype.card Z * f y.1.val y.2) =
      ∑ h ∈ S, w h * ((∑ z, f h z) / Fintype.card Z) := by
  rw [Fintype.sum_prod_type]
  conv_rhs => rw [← Finset.sum_attach]
  change (∑ h ∈ S.attach, ∑ z, w h.val / (Fintype.card Z : ℝ) * f h.val z) = _
  apply Finset.sum_congr rfl
  intro h _
  rw [← Finset.mul_sum,div_mul_eq_mul_div,mul_div_assoc]

theorem assemble (δ a : ℝ) (ha : 6*a = δ) (D : Dictionary m)
    (S : Finset U) (w : U → ℝ) (hw : ∀ h, 0 < w h) (hw1 : ∑ h ∈ S, w h = 1)
    (K : U → Z → UG n → Fin n → Fin m → ℝ)
    (hl : ∀ h z G H i j, AtlasA.simple G → AtlasA.simple H →
        AtlasA.plane G → AtlasA.plane H →
        nearRoot G H r i j → K h z G i = K h z H j)
    (hc : ∀ G, AtlasA.simple G → AtlasA.plane G →
      ∃ (E : U → ℝ) (L : U → Z → Layout G D),
      (∑ h ∈ S, w h * E h) ≤ a*n ∧
      ∀ h, (∑ z, loss (L h z) (K h z G)) ≤
        Fintype.card Z * (E h + 3*(a*n) + 2*a*n)) :
    ∃ (b : ℕ) (p : Fin b → ℝ) (F : Fin b → UG n → Fin n → Fin m → ℝ),
      (∀ u, 0 < p u) ∧ (∑ u, p u) = 1 ∧
      (∀ u G H i j, AtlasA.simple G → AtlasA.simple H →
        AtlasA.plane G → AtlasA.plane H →
        nearRoot G H r i j → F u G i = F u H j) ∧
      ∀ G, AtlasA.simple G → AtlasA.plane G →
        ∃ L : Fin b → Layout G D, (∑ u, p u * loss (L u) (F u G)) ≤ δ * n := by
  let e := (Fintype.equivFin (↥S × Z)).symm
  have hn : (0 : ℝ) < Fintype.card Z := by exact_mod_cast Fintype.card_pos
  refine ⟨_,fun i => w (e i).1.val / Fintype.card Z,fun i => K (e i).1.val (e i).2,
    fun i => div_pos (hw _) hn,?_,fun i => hl _ _,?_⟩
  · have h := weight_sum S w (fun _ (_ : Z) => 1)
    simp only [mul_one,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,div_self hn.ne', hw1] at h
    exact (Fintype.sum_equiv e _ (fun y => w y.1.val / (Fintype.card Z : ℝ)) (fun _ => rfl)).trans h
  · intro G hs hp
    obtain ⟨E,L,he,hL⟩ := hc G hs hp
    refine ⟨fun i => L (e i).1.val (e i).2,?_⟩
    let f := fun h z => loss (L h z) (K h z G)
    rw [Fintype.sum_equiv e _ (fun y => w y.1.val / (Fintype.card Z : ℝ) * f y.1.val y.2)
      (fun _ => rfl),weight_sum S w f]
    calc
      _ ≤ ∑ h ∈ S, w h * (E h + (3*(a*n) + 2*a*n)) := by
        apply Finset.sum_le_sum
        intro h _
        apply mul_le_mul_of_nonneg_left _ (hw h).le
        rw [div_le_iff₀ hn,mul_comm _ (Fintype.card Z : ℝ),← add_assoc]
        exact hL h
      _ ≤ δ*n := by
        simp only [mul_add,Finset.sum_add_distrib,← Finset.sum_mul,hw1,one_mul]
        rw [← ha]
        linarith

end
end ryo.Planar.TargetCombinedLoss433
end Unit388
section Unit389
-- ryo.TargetConditionalLoss433
namespace ryo.Planar.TargetRefinedDecoder433
open scoped Classical
open SimpleGraph BagState TargetHistogram TargetQuotientPart433 TargetQuotientRounds433
open TargetPrivateLaw433 TargetChoice TargetTwoDisks433 TargetCombinedLoss433 TargetFinalMarkedCut
open TargetBagObservation433 TargetCommonClass433 TargetCanonicalComponent433
open ryo.PlaneDrawingBridge TargetSeparatedEdges433
noncomputable section

abbrev Joint (n d k t J : ℕ) := Fin J × Draw n d k t × Sample n d k t

theorem conditional_loss {n : ℕ} (p : ℝ) (hp : 0 < p) (N : ℕ)
    (τ a : ℝ) (ha : 0 < a) (d k t M J : ℕ) (hk : 0 < k)
    (hJ : 2 ≤ (J : ℝ)*a)
    (hM : ((Fintype.card (Label d k t) : ℝ)^bound d k t)^2 *
      ↑(bound d k t * bound d k t) ≤ a^2 * M)
    (h : PublicHistory.Hist (publicSeed n p hp) N) (G : Input n)
    (hd : ∀ x, (base (states (data p hp N h) τ G)).degree x ≤ d)
    (hc : let S := states (data p hp N h) τ G
          (∑ ω : Sample n d k t, ((separated S (part S (a/7) d k t ω)).card : ℝ)) ≤
            Fintype.card (Sample n d k t) * (a * n)) :
    let K := M * bound d k t * bound d k t
    let S := states (data p hp N h) τ G
    (∑ z : Joint n d k t J,
      loss (sampleLayout p hp N τ (a/7) d k t K J h z.1 z.2.1 G z.2.2)
        (forecast p hp N τ (a/7) d k t K J h z.1 z.2.1 G.val)) ≤
      Fintype.card (Joint n d k t J) *
        ((((graph G.val).edgeFinset \ S.H.edgeFinset).card : ℝ) + 3*(a*n) + 2*a*n) := by
  intro K S
  let P := states (data p hp N h) τ
  let L := fun j π => sampleLayout p hp N τ (a/7) d k t K J h j π G
  let F := fun j π => forecast p hp N τ (a/7) d k t K J h j π G.val
  haveI : Nonempty (Sample n d k t) := ⟨fun _ _ => blank d k⟩
  refine combine L F (fun j π => forecast_mean p hp N τ (a/7) d k t K J h j π G)
    ((((graph G.val).edgeFinset \ S.H.edgeFinset).card : ℝ) + 3*(a*n)) (2*a*n) ?_ ?_
  · intro j
    exact layout_edit P G G.property.1 (a/7) d k t K (a*n) hc j.val
  · intro π
    have hdev := layout_deviation P G G.property.1 (a/7) d k t J M hk hd a ha.le hM (fun _ => π)
    refine hdev.trans ?_
    exact (mul_le_mul_of_nonneg_right (add_le_add le_rfl hJ) (Nat.cast_nonneg n)).trans_eq (by ring)

end
end ryo.Planar.TargetRefinedDecoder433
end Unit389
section Unit390
-- ryo.TCS4376
namespace ryo.Planar.TargetRefinedDecoder433
open scoped Classical
open SimpleGraph BagState TargetHistogram TargetQuotientPart433 TargetQuotientRounds433
open TargetPrivateLaw433 TargetChoice TargetTwoDisks433 TargetCombinedLoss433 TargetFinalMarkedCut
open TargetBagObservation433 TargetCanonicalComponent433 TargetExpectedRule433
open ryo.PlaneDrawingBridge TargetSeparatedEdges433 TargetChoice.PublicHistory

theorem shared_rule : SharedRule := by
  intro δ hδ
  let a := δ/6
  have ha : 0 < a := by unfold a; positivity
  obtain ⟨N,p,hp,τ,hτ,pub⟩ := public_tolerance a ha
  let B := publicBounds 0 p hp N
  let d := ⌈((2 ^ B.exponent : ℕ) : ℝ) / τ⌉₊
  obtain ⟨k,t,hk,priv⟩ := ryo4376.PrivateLoss B τ a hτ ha
  obtain ⟨J,hJ⟩ := exists_nat_gt (2/a)
  have hj : 2 ≤ (J : ℝ) * a := ((div_lt_iff₀ ha).mp hJ).le
  have hj0 : 0 < J := by
    exact_mod_cast (show (0 : ℝ) < J from lt_trans (by positivity) hJ)
  let β := bound d k t
  let C := ((Fintype.card (Label d k t) : ℝ)^β)^2 * ↑(β * β)
  obtain ⟨M,hM⟩ := exists_nat_gt (C/a^2)
  have hm : C ≤ a^2 * M := by rw [mul_comm]; exact ((div_lt_iff₀ (by positivity)).mp hM).le
  let K := M * β * β
  refine ⟨rad p hp N k t K J,Nat.succ_pos _,?_⟩
  intro n _
  let H := publicSeed n p hp
  let W := PublicHistory.weight H (fun _ u => jointSeedWeight u) N
  letI : Nonempty (Sample n d k t) := ⟨fun _ _ => blank d k⟩
  letI : Nonempty (Joint n d k t J) :=
    ⟨⟨⟨0,hj0⟩,Equiv.refl _,fun _ _ => blank d k⟩⟩
  obtain ⟨hw,hw1⟩ := public_probability n p hp N
  let F := fun h (z : Joint n d k t J) =>
    forecast p hp N τ (a/7) d k t K J h z.1 z.2.1
  refine ⟨_,universalDictionary n,assemble δ a (by unfold a; ring) _ (allHist H N) W hw hw1 F ?_ ?_⟩
  · intro h z G G' u v hs hs' pg pg' hn
    exact forecast_local p hp N τ (a/7) d k t K J h z.1 z.2.1 hk hs hs' pg pg' u v hn
  intro G hs pg
  let A : Input n := ⟨G,hs,pg⟩
  let R := fun h => states (data p hp N h) τ A
  let E := fun h => (((graph G).edgeFinset \ (R h).H.edgeFinset).card : ℝ)
  let L := fun h (z : Joint n d k t J) =>
    sampleLayout p hp N τ (a/7) d k t K J h z.1 z.2.1 A z.2.2
  refine ⟨E,L,pub hs pg,?_⟩
  intro h
  have hd (x : Fin n) : (base (R h)).degree x ≤ d := by
    change (quotient (finalHeavyCut (data p hp N h A).round.state τ).H
      (finalHeavyCut (data p hp N h A).round.state τ).active
      (finalHeavyCut (data p hp N h A).round.state τ).bag).degree x ≤ d
    rw [finalHeavyCut_quotient]
    exact canonical_finalHeavyCut_degree_all_orders G hs pg p hp N τ hτ h x
  refine conditional_loss p hp N τ a ha d k t M J hk hj hm h A hd ?_
  have step := priv hs pg
  change ∀ Q : PublicPhysicalData G B,
    let S := TargetPrivateComponent433.terminal Q τ
    (∑ ω : Sample n d k t, ((separated S (part S (a/7) d k t ω)).card : ℝ)) ≤
      Fintype.card (Sample n d k t) * (a * n) at step
  have eq : B = publicBounds n p hp N := publicBounds_order_free 0 n p hp N
  rw [eq] at step
  exact step (data p hp N h A)

end ryo.Planar.TargetRefinedDecoder433

end Unit390
theorem solution : ryo.Planar.SharedRule := ryo.Planar.TargetRefinedDecoder433.shared_rule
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