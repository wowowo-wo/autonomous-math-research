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

/-- Reachability by a walk with a prescribed length bound. -/
def within {V : Type*} (A : SimpleGraph V) (r : ℕ) (x z : V) : Prop :=
  ∃ p : A.Walk x z, p.length ≤ r

/-- Vertex union of all supports in an auxiliary ball. -/
def supportBall {W V : Type*} (A : SimpleGraph W) (support : W → Set V)
    (r : ℕ) (x : W) : Set V :=
  {v | ∃ z : W, within A r x z ∧ v ∈ support z}

/-- Targets seen by an auxiliary ball of radius `r`. -/
def targets {V Y : Type*} (A : SimpleGraph V) (T : V → Y → Prop)
    (r : ℕ) (x : V) : Set Y :=
  {y | ∃ z : V, within A r x z ∧ T z y}

end ryo.StableTargets
end Unit4
section Unit6
-- ryo.PlaneDrawingBridge
open scoped Classical

namespace ryo.PlaneDrawingBridge

/-- Simple graph associated with an official Boolean graph. -/
def graph {n : ℕ} (g : AtlasA.Graph n) : SimpleGraph (Fin n) :=
  SimpleGraph.fromRel fun u v => g u v = true

end ryo.PlaneDrawingBridge
end Unit6
section Unit16
-- ryo.TargetWinnerZone433
namespace ryo.Planar.TargetHistogram
open scoped Classical
open SimpleGraph ryo.StableTargets
noncomputable section

variable {V U : Type*} [Fintype V]

def region (G : SimpleGraph V) (x : V) := Finset.univ.filter fun z => G.Reachable x z

end
end ryo.Planar.TargetHistogram
end Unit16
section Unit19
-- ryo.BagState
open SimpleGraph
open scoped Classical BigOperators
namespace ryo.Planar.BagState

noncomputable def quotient {n : ℕ} (H : SimpleGraph (Fin n))
    (active : Finset (Fin n)) (bag : Fin n → Finset (Fin n)) : SimpleGraph (Fin n) where
  Adj x y := x ≠ y ∧ x ∈ active ∧ y ∈ active ∧
    ∃ u ∈ bag x, ∃ v ∈ bag y, H.Adj u v
  symm := ⟨by
    intro x y h
    obtain ⟨hne, hx, hy, u, hu, v, hv, huv⟩ := h
    exact ⟨hne.symm, hy, hx, v, hv, u, hu, huv.symm⟩⟩
  loopless := ⟨by
    intro x h
    exact h.1 rfl⟩

structure State {n : ℕ} (G : SimpleGraph (Fin n)) where
  active : Finset (Fin n)
  bag : Fin n → Finset (Fin n)
  support : Fin n → Finset (Fin n)
  H : SimpleGraph (Fin n)
  marked : SimpleGraph (Fin n)
  surviving : H ≤ G
  edge_covered : ∀ u v, H.Adj u v →
    u ∈ active.biUnion bag ∧ v ∈ active.biUnion bag
  nonempty : ∀ x ∈ active, (bag x).Nonempty
  disjoint : ∀ x ∈ active, ∀ y ∈ active, x ≠ y → Disjoint (bag x) (bag y)
  contained : ∀ x ∈ active, bag x ⊆ support x
  connected : ∀ x ∈ active, (G.induce (support x : Set (Fin n))).Connected
  marks : marked ≤ quotient H active bag

noncomputable def State.mass {n : ℕ} {G : SimpleGraph (Fin n)}
    (s : State G) (x : Fin n) : ℕ :=
  (s.bag x).sum (fun v => 1 + G.degree v)

theorem State.bag_unique {n : ℕ} {G : SimpleGraph (Fin n)}
    (S : State G) {x y u : Fin n} (hx : x ∈ S.active) (hy : y ∈ S.active)
    (hux : u ∈ S.bag x) (huy : u ∈ S.bag y) : x = y := by
  by_contra hxy
  exact (Finset.disjoint_left.mp (S.disjoint x hx y hy hxy)) hux huy

noncomputable def cutPairEdges {n : ℕ} (bag : Fin n → Finset (Fin n))
    (a b : Fin n) : Set (Sym2 (Fin n)) :=
  {e | ∃ u ∈ bag a, ∃ v ∈ bag b, e = s(u, v)}

end ryo.Planar.BagState
end Unit19
section Unit20
-- ryo.StateConflict
open SimpleGraph
namespace ryo.Planar.BagState

/-- Exact support-intersection conflicts among active bags. -/
noncomputable def State.supportConflict {n : ℕ} {G : SimpleGraph (Fin n)}
    (S : State G) : SimpleGraph (Fin n) where
  Adj x y := x ≠ y ∧ x ∈ S.active ∧ y ∈ S.active ∧
    ¬Disjoint (S.support x) (S.support y)
  symm := ⟨by
    intro x y h
    refine ⟨h.1.symm, h.2.2.1, h.2.1, ?_⟩
    intro hd
    exact h.2.2.2 hd.symm⟩
  loopless := ⟨by intro x h; exact h.1 rfl⟩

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

/-- The vertices in all old supports within an auxiliary ball. Original
connector edges add no vertices beyond their two endpoint supports. -/
noncomputable def corridor (aux : SimpleGraph W) (support : W → Finset V)
    (r : ℕ) (x : W) : Finset V :=
  Finset.univ.filter (fun v =>
    v ∈ ryo.StableTargets.supportBall aux (fun z => (support z : Set V)) r x)

end ryo.StableCorridors
end Unit21
section Unit22
-- ryo.StateAuxiliary
open SimpleGraph
namespace ryo.Planar.BagState

/-- The auxiliary graph before any additional light-link cuts. -/
noncomputable def State.auxiliary {n : ℕ} {G : SimpleGraph (Fin n)}
    (S : State G) : SimpleGraph (Fin n) :=
  S.supportConflict ⊔ S.marked

end ryo.Planar.BagState
end Unit22
section Unit33
-- ryo.TargetOverlapCount
open SimpleGraph
open scoped Classical BigOperators
namespace ryo.TargetOverlapCount

variable {A W : Type*} [DecidableEq A] [Fintype W] [DecidableEq W]

noncomputable def groupSupport {V : Type*} [DecidableEq V]
    (src : A → Finset V) (P : A → Finset W)
    (support : W → Finset V) (i : A) : Finset V :=
  src i ∪ (P i).biUnion support

end ryo.TargetOverlapCount
end Unit33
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

/-- Sources with the same selected nonempty target set. -/
def fiber (R : Finset (Fin n)) (choice : Fin n → Finset (Fin n))
    (x : Fin n) : Finset (Fin n) :=
  R.filter (fun z => choice z = choice x)

/-- The least source in each choice fiber is its deterministic representative. -/
noncomputable def rep (R : Finset (Fin n))
    (choice : Fin n → Finset (Fin n)) (x : Fin n) : Fin n :=
  if hx : x ∈ R then
    (fiber R choice x).min' ⟨x, Finset.mem_filter.mpr ⟨hx, rfl⟩⟩
  else x

noncomputable def indices (R : Finset (Fin n))
    (choice : Fin n → Finset (Fin n)) : Finset (Fin n) :=
  R.image (rep R choice)

noncomputable def others (R : Finset (Fin n))
    (choice : Fin n → Finset (Fin n)) (i : Fin n) : Finset (Fin n) :=
  (R.filter (fun x => rep R choice x = i)).erase i

end ryo.Planar.ChoiceFamily
end Unit38
section Unit40
-- ryo.ChoicePhysicalBags
open Finset SimpleGraph
open scoped Classical
namespace ryo.Planar.ChoiceFamily

open ryo.Planar.BagState

variable {n : ℕ} {G : SimpleGraph (Fin n)}

/-- The final physical bags are indexed by equality fibers, with unchanged
bags outside the selected source set. The definition does not use the
least-labelled representatives. -/
noncomputable def physicalBags (S : State G) (R : Finset (Fin n))
    (choice : Fin n → Finset (Fin n)) : Finset (Finset (Fin n)) :=
  (S.active \ R).image S.bag ∪
    R.image (fun x => (fiber R choice x).biUnion S.bag)

end ryo.Planar.ChoiceFamily
end Unit40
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
def dartSymmPerm {V : Type*} (G : SimpleGraph V) : Perm G.Dart where
  toFun := Dart.symm
  invFun := Dart.symm
  left_inv := Dart.symm_symm
  right_inv := Dart.symm_symm

/-! ### 1. Permutation Cycle-Count Algebra -/

section PermOrbitCount

variable {α : Type*}

/-- Number of cycles (orbits) of a permutation `f : Equiv.Perm α`. -/
noncomputable def permOrbitCount (f : Equiv.Perm α) : ℕ :=
  Nat.card (Quotient (Equiv.Perm.SameCycle.setoid f))

end PermOrbitCount

/-! ### 2. Combinatorial Rotation Systems on Simple Graphs -/

section RotationSchemeDefs

variable {V W : Type*}

/-- A *combinatorial rotation system* on a simple graph `G` is a permutation `rot` of `G.Dart`
preserving source vertices and acting transitively on the outgoing darts at every vertex. -/
@[ext]
structure RotationScheme (G : SimpleGraph V) where
  /-- Cyclic permutation of outgoing darts at each vertex. -/
  rot : Equiv.Perm G.Dart
  /-- `rot` preserves the source vertex of every dart. -/
  fst_rot : ∀ d : G.Dart, (rot d).fst = d.fst
  /-- `rot` acts transitively on outgoing darts with the same source vertex. -/
  sameCycle_of_fst_eq : ∀ {d₁ d₂ : G.Dart}, d₁.fst = d₂.fst → rot.SameCycle d₁ d₂

/-- The facial permutation `φ = rot ∘ symm` of a rotation system `R`:
`φ (u → v) = rot (v → u)`, so consecutive darts in a `φ`-orbit satisfy `(φ d).fst = d.snd`. -/
def RotationScheme.facePerm {G : SimpleGraph V} (R : G.RotationScheme) : Equiv.Perm G.Dart :=
  R.rot * dartSymmPerm G

end RotationSchemeDefs

/-! ### 3. Finite Euler Characteristic and Edge-Deletion Identities -/

section EulerCharacteristic

variable {V W : Type*}

/-- Number of isolated vertices (degree `0`) of `G`. -/
noncomputable def isoCount (G : SimpleGraph V) : ℕ :=
  Nat.card {v : V // ∀ w, ¬ G.Adj v w}

/-- Number of connected components of `G`. -/
noncomputable def compCount (G : SimpleGraph V) : ℕ :=
  Nat.card G.ConnectedComponent

/-- Total face count of `(G, R)`: number of `facePerm`-orbits plus isolated vertices. -/
noncomputable def RotationScheme.faceCount {G : SimpleGraph V} (R : G.RotationScheme) : ℕ :=
  permOrbitCount R.facePerm + isoCount G

/-- Euler characteristic `χ(G, R) = |V| - |E| + F(G, R)` of a rotation system on a finite graph. -/
noncomputable def RotationScheme.eulerChar {G : SimpleGraph V} (R : G.RotationScheme) : ℤ :=
  (Nat.card V : ℤ) - (Nat.card G.edgeSet : ℤ) + (R.faceCount : ℤ)

/-- A rotation system `R` on a finite graph `G` is a *genus-0 planar map* (`R.IsPlanarMap`) if
`χ(G, R) = 2 * compCount G`. -/
def RotationScheme.IsPlanarMap {G : SimpleGraph V} (R : G.RotationScheme) : Prop :=
  R.eulerChar = 2 * (compCount G : ℤ)

end EulerCharacteristic
end SimpleGraph
end Unit46
section Unit64
-- ryo.BagMass
open SimpleGraph
open scoped Classical BigOperators

namespace ryo.BagMass

variable {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]

/-- Number of oriented original edges from bag `x` to bag `y`. -/
noncomputable def linkWeight (G : SimpleGraph V) (bag : W → Finset V) (x y : W) : ℕ :=
  ∑ u ∈ bag x, ((bag y).filter (G.Adj u)).card

omit [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W] in
/-- An undirected surviving graph gives the same link weight in either orientation. -/
theorem linkWeight_symm (G : SimpleGraph V) (bag : W → Finset V) (x y : W) :
    linkWeight G bag x y = linkWeight G bag y x := by
  classical
  unfold linkWeight
  simp only [Finset.card_eq_sum_ones, Finset.sum_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro v hv
  apply Finset.sum_congr rfl
  intro u hu
  simp [G.adj_comm]

end ryo.BagMass
end Unit64
section Unit65
-- ryo.TargetCapacity
open scoped Classical BigOperators
namespace ryo.TargetCapacity

variable {A W : Type*} [Fintype W] [DecidableEq W]

end ryo.TargetCapacity

namespace ryo.TargetCapacity

open scoped Classical

/-- A uniform ball bound obtained from maximum degree. -/
def ballCapacity (D : ℕ) : ℕ → ℕ
  | 0 => 1
  | r + 1 => 1 + D * ballCapacity D r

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

/-- Delete all surviving edges incident to a bag that is no longer active.
The remaining graph is still represented on the original vertex labels. -/
noncomputable def State.discardedGraph (S : State G) (R : Finset (Fin n)) :
    SimpleGraph (Fin n) where
  Adj u v := S.H.Adj u v ∧
    u ∈ (S.active \ R).biUnion S.bag ∧
    v ∈ (S.active \ R).biUnion S.bag
  symm := ⟨by
    intro u v h
    exact ⟨h.1.symm, h.2.2, h.2.1⟩⟩
  loopless := ⟨by
    intro u h
    exact (S.H.loopless.irrefl u) h.1⟩

/-- Keep old marks exactly when both bags survive the discard. -/
noncomputable def State.discardedMarks (S : State G) (R : Finset (Fin n)) :
    SimpleGraph (Fin n) where
  Adj x y := S.marked.Adj x y ∧ x ∈ S.active \ R ∧ y ∈ S.active \ R
  symm := ⟨by
    intro x y h
    exact ⟨h.1.symm, h.2.2, h.2.1⟩⟩
  loopless := ⟨by
    intro x h
    exact (S.marked.loopless.irrefl x) h.1⟩

/-- Discard an arbitrary set of active bags, preserving every uncut
mark between remaining bags and leaving their mass and supports intact. -/
noncomputable def State.discard (S : State G) (R : Finset (Fin n)) : State G where
  active := S.active \ R
  bag := S.bag
  support := S.support
  H := S.discardedGraph R
  marked := S.discardedMarks R
  surviving := by
    intro u v h
    exact S.surviving h.1
  edge_covered := by
    intro u v h
    exact ⟨h.2.1, h.2.2⟩
  nonempty := by
    intro x hx
    exact S.nonempty x (Finset.mem_sdiff.mp hx).1
  disjoint := by
    intro x hx y hy hxy
    exact S.disjoint x (Finset.mem_sdiff.mp hx).1 y
      (Finset.mem_sdiff.mp hy).1 hxy
  contained := by
    intro x hx
    exact S.contained x (Finset.mem_sdiff.mp hx).1
  connected := by
    intro x hx
    exact S.connected x (Finset.mem_sdiff.mp hx).1
  marks := by
    intro x y h
    obtain ⟨hmark, hx, hy⟩ := h
    obtain ⟨hne, _, _, u, hu, v, hv, huv⟩ := S.marks hmark
    refine ⟨hne, hx, hy, u, hu, v, hv, ?_⟩
    exact ⟨huv,
      Finset.mem_biUnion.mpr ⟨x, hx, hu⟩,
      Finset.mem_biUnion.mpr ⟨y, hy, hv⟩⟩

end ryo.Planar.BagState
end Unit68
section Unit69
-- ryo.BinBoundary
open SimpleGraph Finset
open scoped Classical BigOperators
namespace ryo.Planar.BinBoundary

variable {n : ℕ} {G : SimpleGraph (Fin n)}
open ryo.Planar.BagState

/-- Bags whose level falls in a boundary strip for this shift. -/
noncomputable def boundaryBags (S : State G)
    (level : Fin n → ℕ) (T q : ℕ) (s : Fin T) : Finset (Fin n) :=
  S.active.filter (fun x => (level x + s.val) % T < q)

/-- The concrete logarithmic boundary choice used by the bag round. Adding
`k` makes the `2k+1` selected residues straddle the actual bin boundary. -/
noncomputable def logBoundaryBags (S : State G)
    (T k : ℕ) (s : Fin T) : Finset (Fin n) :=
  boundaryBags S (fun x => Nat.log2 (S.mass x) + k) T (2 * k + 1) s

end ryo.Planar.BinBoundary
end Unit69
section Unit70
-- ryo.BagMarkComparable
open SimpleGraph
open scoped Classical
namespace ryo.Planar.BagState

variable {n : ℕ} {G : SimpleGraph (Fin n)}

/-- Mark precisely the surviving quotient links whose endpoint masses
are comparable in both directions by `2^k`. This update does not cut any
edge or alter bags and historical supports. -/
noncomputable def State.markComparable (S : State G) (k : ℕ) : State G where
  active := S.active
  bag := S.bag
  support := S.support
  H := S.H
  marked := {
    Adj x y := (quotient S.H S.active S.bag).Adj x y ∧
      S.mass x ≤ S.mass y * 2 ^ k ∧
      S.mass y ≤ S.mass x * 2 ^ k
    symm := ⟨by
      intro x y h
      exact ⟨h.1.symm, h.2.2, h.2.1⟩⟩
    loopless := ⟨by
      intro x h
      exact (quotient S.H S.active S.bag).loopless.irrefl x h.1⟩ }
  surviving := S.surviving
  edge_covered := S.edge_covered
  nonempty := S.nonempty
  disjoint := S.disjoint
  contained := S.contained
  connected := S.connected
  marks := by
    intro x y h
    exact h.1

end ryo.Planar.BagState
end Unit70
section Unit71
-- ryo.BagMultiCut
open SimpleGraph
open scoped Classical BigOperators
namespace ryo.Planar.BagState

variable {n : ℕ} {G : SimpleGraph (Fin n)}

noncomputable def cutLinksEdges (S : State G) (K : Set (Sym2 (Fin n))) :
    Set (Sym2 (Fin n)) :=
  {e | ∃ a b, s(a,b) ∈ K ∧ a ∈ S.active ∧ b ∈ S.active ∧
    e ∈ cutPairEdges S.bag a b}

theorem State.cutLinksEdges_iff (S : State G) (K : Set (Sym2 (Fin n)))
    {x y u v : Fin n} (hx : x ∈ S.active) (hy : y ∈ S.active)
    (hu : u ∈ S.bag x) (hv : v ∈ S.bag y) :
    s(u,v) ∈ cutLinksEdges S K ↔ s(x,y) ∈ K := by
  constructor
  · rintro ⟨a, b, habK, ha, hb, u', hu', v', hv', heq⟩
    rcases Sym2.eq_iff.mp heq with ⟨huu', hvv'⟩ | ⟨huv', hvu'⟩
    · have hxa : x = a := S.bag_unique hx ha hu (huu' ▸ hu')
      have hyb : y = b := S.bag_unique hy hb hv (hvv' ▸ hv')
      simpa [hxa, hyb] using habK
    · have hxb : x = b := S.bag_unique hx hb hu (huv' ▸ hv')
      have hya : y = a := S.bag_unique hy ha hv (hvu' ▸ hu')
      simpa [hxb, hya, Sym2.eq_swap] using habK
  · intro hxy
    exact ⟨x, y, hxy, hx, hy, u, hu, v, hv, rfl⟩

theorem State.quotient_cutLinks_eq (S : State G) (K : Set (Sym2 (Fin n))) :
    quotient (S.H.deleteEdges (cutLinksEdges S K)) S.active S.bag =
      (quotient S.H S.active S.bag).deleteEdges K := by
  ext x y
  simp only [quotient, SimpleGraph.deleteEdges_adj]
  constructor
  · rintro ⟨hne, hx, hy, u, hu, v, hv, huv⟩
    refine ⟨⟨hne, hx, hy, u, hu, v, hv, huv.1⟩, ?_⟩
    intro hxy
    exact huv.2 ((S.cutLinksEdges_iff K hx hy hu hv).mpr hxy)
  · rintro ⟨⟨hne, hx, hy, u, hu, v, hv, huv⟩, hxy⟩
    refine ⟨hne, hx, hy, u, hu, v, hv, ?_⟩
    exact ⟨huv, fun hcut => hxy ((S.cutLinksEdges_iff K hx hy hu hv).mp hcut)⟩

noncomputable def State.cutLinks (S : State G) (K : Set (Sym2 (Fin n))) : State G where
  active := S.active
  bag := S.bag
  support := S.support
  H := S.H.deleteEdges (cutLinksEdges S K)
  marked := S.marked.deleteEdges K
  surviving := (SimpleGraph.deleteEdges_le (G := S.H) (cutLinksEdges S K)).trans S.surviving
  edge_covered := by
    intro u v huv
    exact S.edge_covered u v (SimpleGraph.deleteEdges_adj.mp huv).1
  nonempty := S.nonempty
  disjoint := S.disjoint
  contained := S.contained
  connected := S.connected
  marks := by
    intro x y hmark
    have hm := SimpleGraph.deleteEdges_adj.mp hmark
    rw [S.quotient_cutLinks_eq K]
    exact SimpleGraph.deleteEdges_adj.mpr ⟨S.marks hm.1, hm.2⟩

end ryo.Planar.BagState
end Unit71
section Unit73
-- ryo.StateMarkedDegree
open SimpleGraph
open scoped Classical BigOperators
namespace ryo.Planar.BagState

/-- Inactive labels contribute empty bags to a finite incidence sum. -/
noncomputable def State.activeBag {n : ℕ} {G : SimpleGraph (Fin n)}
    (S : State G) (x : Fin n) : Finset (Fin n) :=
  if x ∈ S.active then S.bag x else ∅

end ryo.Planar.BagState
end Unit73
section Unit74
-- ryo.BagRatioGap
open SimpleGraph
open scoped Classical
namespace ryo.Planar.BagState

variable {n : ℕ} {G : SimpleGraph (Fin n)}

/-- A quotient link whose endpoint masses lie strictly inside one chosen
ratio gap. The two orientations are written explicitly to make the cut set
independent of the representative of `Sym2`. -/
def gapRatio (S : State G) (A B : ℕ) (x y : Fin n) : Prop :=
  (A * S.mass x < S.mass y ∧ S.mass y < B * S.mass x) ∨
  (A * S.mass y < S.mass x ∧ S.mass x < B * S.mass y)

def gapPairs (S : State G) (A B : ℕ) : Set (Sym2 (Fin n)) :=
  {e | ∃ x y, e = s(x, y) ∧
    (quotient S.H S.active S.bag).Adj x y ∧ gapRatio S A B x y}

noncomputable def State.cutGap (S : State G) (k B : ℕ) : State G :=
  S.cutLinks (gapPairs S (2 ^ k) B)

end ryo.Planar.BagState
end Unit74
section Unit75
-- ryo.GapWindowChoice
open scoped Classical BigOperators

namespace ryo.Planar.GapWindowChoice

/-- Any finite list of required upper thresholds can be met by successive
power-of-two ratio windows. The threshold may itself depend on the current
lower endpoint, as in the bin length and exceptional-mass estimate. -/
def exponent (base : ℕ) (required : ℕ → ℕ) : ℕ → ℕ
  | 0 => base
  | i + 1 => max (2 ^ exponent base required i)
      (required (2 ^ exponent base required i)) + 1

def upper (base : ℕ) (required : ℕ → ℕ) (i : ℕ) : ℕ :=
  exponent base required (i + 1)

end ryo.Planar.GapWindowChoice
end Unit75
section Unit80
-- ryo.StateLightCut
open SimpleGraph Finset
open scoped Classical BigOperators
namespace ryo.Planar.BagState

variable {n : ℕ} {G : SimpleGraph (Fin n)}

noncomputable def State.minMassWeight (S : State G) :
    Sym2 (Fin n) → ℝ := Sym2.lift
  ⟨fun x y => min (S.mass x : ℝ) (S.mass y : ℝ), by
    intro x y
    exact min_comm _ _⟩

noncomputable def State.linkWeightSym (S : State G) :
    Sym2 (Fin n) → ℝ := Sym2.lift
  ⟨fun x y => (ryo.BagMass.linkWeight S.H S.activeBag x y : ℝ), by
    intro x y
    exact congrArg (fun t : ℕ => (t : ℝ))
      (ryo.BagMass.linkWeight_symm S.H S.activeBag x y)⟩

noncomputable def State.lightPairs (S : State G) (τ : ℝ) :
    Set (Sym2 (Fin n)) :=
  {e | e ∈ (quotient S.H S.active S.bag).edgeSet ∧
    S.linkWeightSym e < τ * S.minMassWeight e}

end ryo.Planar.BagState
end Unit80
section Unit82
-- ryo.BagPreRound
open SimpleGraph
open scoped Classical BigOperators
namespace ryo.Planar.BagState

variable {n : ℕ} {G : SimpleGraph (Fin n)}

/-- The first four deterministic state updates of one prospective round,
after the light-link threshold, mass-ratio gap and logarithmic shift have
been chosen. No random selection or expected-cost assertion is hidden here. -/
noncomputable def State.preRound (S : State G)
    (τ : ℝ) (k B T : ℕ) (s : Fin T) : State G :=
  let X := S.cutLinks (S.lightPairs τ)
  let Y := X.cutGap k B
  let Z := Y.markComparable k
  Z.discard (ryo.Planar.BinBoundary.logBoundaryBags Z T k s)

end ryo.Planar.BagState
end Unit82
section Unit89
-- ryo.ExceptionalActualCenters
open SimpleGraph Finset
open scoped Classical BigOperators
namespace ryo.Planar.ExceptionalActualCenters

open ryo.Planar.BagState

/-- Four independent, reachable, sufficiently heavy targets in one fixed
bag-state snapshot. The predicate is defined before sampling targets. -/
def HasFourTargets {n : ℕ} {G : SimpleGraph (Fin n)}
    (S : State G) (r A B j : ℕ) (x : Fin n) : Prop :=
  ∃ I : Finset (Fin n),
    S.supportConflict.IsIndepSet (I : Set (Fin n)) ∧
    I.card = 4 ∧
    (∀ y ∈ I, y ∈ S.active ∧ B * 2 ^ j ≤ A ^ r * S.mass y ∧
      y ∈ ryo.StableTargets.targets S.auxiliary
        (fun z t => (quotient S.H S.active S.bag).Adj z t) r x)

/-- The actual exceptional centers of one mass layer. -/
noncomputable def centers {n : ℕ} {G : SimpleGraph (Fin n)}
    (S : State G) (r A B j : ℕ) : Finset (Fin n) :=
  S.active.filter (fun x => 2 ^ j ≤ S.mass x ∧
    S.mass x < 2 * 2 ^ j ∧ HasFourTargets S r A B j x)

end ryo.Planar.ExceptionalActualCenters
end Unit89
section Unit91
-- ryo.ExceptionalLayerCoverage
open SimpleGraph Finset
open scoped Classical BigOperators
namespace ryo.Planar.ExceptionalActualCenters

open ryo.Planar.BagState

/-- A finite number of dyadic mass layers covers all active bags. -/
noncomputable def scaleCount {n : ℕ} {G : SimpleGraph (Fin n)}
    (S : State G) : ℕ :=
  S.active.sup (fun x => Nat.log2 (S.mass x)) + 1

end ryo.Planar.ExceptionalActualCenters
end Unit91
section Unit93
-- ryo.ExceptionalUpwardCoverage
open SimpleGraph Finset
open scoped Classical BigOperators
namespace ryo.Planar.ExceptionalActualCenters

open ryo.Planar.BagState

/-- The actual upward relation after marking consists of surviving
unmarked quotient links directed strictly toward the more massive bag. -/
def upward {n : ℕ} {G : SimpleGraph (Fin n)}
    (Q : State G) (z y : Fin n) : Prop :=
  (quotient Q.H Q.active Q.bag).Adj z y ∧
    ¬ Q.marked.Adj z y ∧ Q.mass z < Q.mass y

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

/-- All quotient targets seen in the auxiliary ball whose bin has bit one. -/
noncomputable def candidates {n : ℕ} {G : SimpleGraph (Fin n)}
    (S : State G) (r : ℕ) (bin : Fin n → ℕ) (bit : ℕ → Bool)
    (x : Fin n) : Finset (Fin n) :=
  Finset.univ.filter (fun t =>
    t ∈ ryo.StableTargets.targets S.auxiliary
      (ryo.Planar.ExceptionalActualCenters.upward S) r x ∧
    bit (bin t) = true)

/-- The manuscript's selected target set: all visible one-bit targets in
the highest represented bin, or the empty set if none are visible. -/
noncomputable def highestTargets {n : ℕ} {G : SimpleGraph (Fin n)}
    (S : State G) (r : ℕ) (bin : Fin n → ℕ) (bit : ℕ → Bool)
    (x : Fin n) : Finset (Fin n) := by
  classical
  let A := candidates S r bin bit x
  exact if h : A.Nonempty then
    A.filter (fun t => bin t = (A.image bin).max' (h.image bin))
  else ∅

end ryo.Planar.TargetChoice
end Unit94
section Unit104
-- ryo.StableScaleCount
namespace ryo.StableScaleCount
open scoped Classical

open ryo.StableTargets

/-- Finite target set visible through an auxiliary ball. -/
noncomputable def targetsAt {W Y : Type*} [Fintype Y]
    (A : SimpleGraph W) (T : W → Y → Prop) (r : ℕ) (x : W) : Finset Y :=
  Finset.univ.filter (fun y => y ∈ targets A T r x)

end ryo.StableScaleCount
end Unit104
section Unit107
-- ryo.BagUnstableDiscard
open SimpleGraph Finset
open scoped Classical BigOperators
namespace ryo.Planar.ExceptionalActualCenters

open ryo.Planar.BagState

/-- Instability is tested in the frozen pre-exception snapshot, among
centers still active after the exceptional discard. -/
noncomputable def unstableCenters {n : ℕ} {G : SimpleGraph (Fin n)}
    (Q P : State G) (i : ℕ) : Finset (Fin n) :=
  P.active.filter (fun x =>
    ryo.StableScaleCount.targetsAt Q.auxiliary (upward Q) (5 ^ i) x ≠
    ryo.StableScaleCount.targetsAt Q.auxiliary (upward Q) (5 ^ (i + 1)) x)

end ryo.Planar.ExceptionalActualCenters
end Unit107
section Unit113
-- ryo.TargetCooccurrence
open Finset SimpleGraph
open scoped Classical BigOperators
namespace ryo.Planar.TargetChoice

open ryo.Planar.BagState

/-- The minimum mass in a nonempty selected target set. The empty value is
only a harmless totalization. -/
noncomputable def minTargetMass {n : ℕ} {G : SimpleGraph (Fin n)}
    (Q : State G) (P : Finset (Fin n)) : ℕ :=
  if h : P.Nonempty then (P.image Q.mass).min' (h.image Q.mass) else 0

end ryo.Planar.TargetChoice
end Unit113
section Unit125
-- ryo.TargetSmallGroupSelection
open Finset SimpleGraph
open scoped Classical BigOperators
namespace ryo.Planar.TargetChoice
open ryo.Planar.BagState

/-- Select exactly the source fibers whose total original-degree mass lies
below the prescribed multiple of their least selected target mass. -/
noncomputable def smallSources {n : ℕ} {G : SimpleGraph (Fin n)}
    (Q : State G) (R : Finset (Fin n))
    (choice : Fin n → Finset (Fin n)) (ρ : ℝ) (F : ℕ) :
    Finset (Fin n) :=
  R.filter (fun x =>
    ((∑ z ∈ R.filter (fun z => choice z = choice x), Q.mass z : ℕ) : ℝ) ≤
      (ρ / (F : ℝ)) * (minTargetMass Q (choice x) : ℝ))

end ryo.Planar.TargetChoice

namespace ryo.Planar.TargetChoice
open ryo.Planar.BagState
open ryo.Planar.ExceptionalActualCenters

end ryo.Planar.TargetChoice

namespace ryo.Planar.TargetChoice
open ryo.Planar.BagState
open ryo.Planar.ExceptionalActualCenters

/-- All surviving zero-bit sources that actually see a one-bit upward target
in the frozen pre-round state. -/
noncomputable def eligibleZeroSources {n : ℕ} {G : SimpleGraph (Fin n)}
    (Q Z : State G) (r : ℕ) (bin : Fin n → ℕ) (bit : ℕ → Bool) :
    Finset (Fin n) :=
  Z.active.filter (fun x => bit (bin x) = false ∧
    (candidates Q r bin bit x).Nonempty)

end ryo.Planar.TargetChoice
end Unit125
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

/-- The physical output of a sixth-stage merge, before or after comparable
mark normalization. This records actual bags and historical supports, not
only their masses or the set of surviving original vertices. -/
def SixthPhysicalOutput {n : ℕ} {G : SimpleGraph (Fin n)}
    (live M : State G) (R : Finset (Fin n))
    (choice : Fin n → Finset (Fin n))
    (src : Fin n → Finset (Fin n)) : Prop :=
  let I := indices R choice
  let U := others R choice
  M.active = I ∪ (live.active \ R) ∧
  (∀ x ∈ I,
    M.support x = groupSupport src choice live.support x ∧
    M.bag x = live.bag x ∪ (U x).biUnion live.bag) ∧
  (∀ b ∈ live.active \ R,
    M.support b = live.support b ∧ M.bag b = live.bag b) ∧
  M.active.image M.bag = physicalBags live R choice ∧
  M.active.biUnion M.bag = live.active.biUnion live.bag

end ryo.Planar.TargetChoice
end Unit155
section Unit159
-- ryo.TargetSelfSupport
open Finset SimpleGraph
open scoped Classical
namespace ryo.Planar.BagState

/-- Every active bag label remains a vertex of its historical support. -/
def SelfSupported {n : ℕ} {G : SimpleGraph (Fin n)} (S : State G) : Prop :=
  ∀ z ∈ S.active, z ∈ S.support z

end ryo.Planar.BagState

namespace ryo.Planar.TargetChoice
open ryo.Planar.BagState
open ryo.Planar.ChoiceFamily

end ryo.Planar.TargetChoice
end Unit159
section Unit203
-- ryo.TargetBitFunction
open Finset
open scoped Classical
namespace ryo.Planar.TargetChoice

noncomputable def finiteBinBits (U : Finset ℕ)
    (bits : Finset {b : ℕ // b ∈ U}) (b : ℕ) : Bool :=
  if h : b ∈ U then decide ((⟨b,h⟩ : {z : ℕ // z ∈ U}) ∈ bits) else false

end ryo.Planar.TargetChoice
end Unit203
section Unit204
-- ryo.TargetAmbientBits
open Finset SimpleGraph
open scoped Classical
namespace ryo.Planar.TargetChoice
open ryo.Planar.BagState

/-- Every bag, including an inactive one, has original degree mass bounded
solely by the order of the graph. -/
theorem State.mass_le_order_square {n : ℕ} {G : SimpleGraph (Fin n)}
    (S : State G) (x : Fin n) : S.mass x ≤ n * (n + 1) := by
  classical
  have hdegree (v : Fin n) : G.degree v ≤ n := by
    have h := G.degree_lt_card_verts v
    simpa using h.le
  have hcard : (S.bag x).card ≤ n := by
    have h := Finset.card_le_card (Finset.subset_univ (S.bag x))
    simpa using h
  calc
    S.mass x = (S.bag x).sum (fun v => 1 + G.degree v) := rfl
    _ ≤ (S.bag x).sum (fun _ => n + 1) := by
      apply Finset.sum_le_sum
      intro v _
      have hv := hdegree v
      omega
    _ = (S.bag x).card * (n + 1) := by simp
    _ ≤ n * (n + 1) := Nat.mul_le_mul_right _ hcard

/-- A fixed ambient coordinate set for every shifted mass bin on every
state of a graph of order `n`. The bound need not be computationally sharp. -/
theorem shifted_bin_in_ambient {n : ℕ} {G : SimpleGraph (Fin n)}
    (S : State G) (T : ℕ) (s : Fin T) (x : Fin n) :
    (Nat.log2 (S.mass x) + s.val) / T ∈
      Finset.range (n * (n + 1) + T + 1) := by
  simp only [Finset.mem_range]
  have hlog := Nat.log2_le_self (S.mass x)
  have hmass := State.mass_le_order_square S x
  have hshift := s.isLt
  have hdiv := Nat.div_le_self (Nat.log2 (S.mass x) + s.val) T
  omega

/-- Restrict a public bit mask to coordinates actually queried by one state. -/
noncomputable def restrictBinMask (U V : Finset ℕ) (hUV : U ⊆ V)
    (bits : Finset {b : ℕ // b ∈ V}) : Finset {b : ℕ // b ∈ U} :=
  Finset.univ.filter (fun b =>
    (⟨b.val, hUV b.property⟩ : {z : ℕ // z ∈ V}) ∈ bits)

end ryo.Planar.TargetChoice
end Unit204
section Unit205
-- ryo.TargetJointSeed
open Finset
open scoped Classical BigOperators

namespace ryo.Planar.TargetChoice

/-- One public seed packages a window, its dependent shift, a radius,
and an ambient bit mask. The ranges may depend on the input order, but
not on the particular graph. -/
abbrev JointSeed (N J m : ℕ) (T : Fin N → ℕ) :=
  Σ i : Fin N, Fin (T i) × Fin J × Finset (Fin m)

noncomputable def jointSeedWeight {N J m : ℕ} {T : Fin N → ℕ}
    (u : JointSeed N J m T) : ℝ :=
  1 / (N : ℝ) / (T u.1 : ℝ) / (J : ℝ) /
    (Fintype.card (Finset (Fin m)) : ℝ)

/-- One ambient bit set covers the shifted mass bins for every window,
including windows of different lengths. -/
theorem all_shifted_bins_in_joint_ambient
    {n N : ℕ} {G : SimpleGraph (Fin n)}
    (S : ryo.Planar.BagState.State G) (T : Fin N → ℕ)
    (i : Fin N) (s : Fin (T i)) (x : Fin n) :
    (Nat.log2 (S.mass x) + s.val) / T i ∈
      Finset.range (n * (n + 1) + Finset.univ.sup T + 1) := by
  have h := shifted_bin_in_ambient S (T i) s x
  have hTi : T i ≤ Finset.univ.sup T :=
    Finset.le_sup (Finset.mem_univ i)
  simp only [Finset.mem_range] at h ⊢
  omega

end ryo.Planar.TargetChoice
end Unit205
section Unit217
-- ryo.ResidualPushforward
open SimpleGraph
open scoped Classical
namespace ryo.Planar.BagState

/-- A surviving original edge crossing two active bags without a mark. -/
def State.UnmarkedCrossEdge {n : ℕ} {G : SimpleGraph (Fin n)}
    (S : State G) (u v : Fin n) : Prop :=
  S.H.Adj u v ∧ ∃ p q : Fin n,
    p ∈ S.active ∧ q ∈ S.active ∧ p ≠ q ∧
    u ∈ S.bag p ∧ v ∈ S.bag q ∧ ¬ S.marked.Adj p q

end ryo.Planar.BagState
end Unit217
section Unit219
-- ryo.TargetMarkNormalization
open Finset SimpleGraph
open scoped Classical
namespace ryo.Planar.TargetChoice
open ryo.Planar.BagState
open ryo.Planar.ChoiceFamily
open ryo.Planar.ExceptionalActualCenters

/-- The next mark window can be chosen uniformly from the numerical
constants of the present round. -/
theorem exists_mark_window (k t C H : ℕ) :
    ∃ k' : ℕ, 2 ^ k ≤ 2 ^ k' ∧ t ≤ 2 ^ k' ∧
      C ≤ 2 ^ k' ∧ H ≤ 2 ^ k' := by
  refine ⟨k + t + C + H, ?_, ?_, ?_, ?_⟩
  · exact pow_le_pow_right₀ (by omega) (by omega)
  · exact (by omega : t ≤ k + t + C + H).trans
      (show k + t + C + H < 2 ^ (k + t + C + H) from Nat.lt_two_pow_self).le
  · exact (by omega : C ≤ k + t + C + H).trans
      (show k + t + C + H < 2 ^ (k + t + C + H) from Nat.lt_two_pow_self).le
  · exact (by omega : H ≤ k + t + C + H).trans
      (show k + t + C + H < 2 ^ (k + t + C + H) from Nat.lt_two_pow_self).le

end ryo.Planar.TargetChoice
end Unit219
section Unit232
-- ryo.TargetNormalizedProgress
open Finset SimpleGraph
open scoped Classical BigOperators
namespace ryo.Planar.TargetChoice
open ryo.Planar.BagState
open ryo.Planar.ChoiceFamily
open ryo.Planar.ExceptionalActualCenters

/-- Every vertex carried by an active input bag is carried by an active output bag. -/
def CoversActiveBags {n : ℕ} {G : SimpleGraph (Fin n)}
    (A B : State G) : Prop :=
  A.active.biUnion A.bag ⊆ B.active.biUnion B.bag

end ryo.Planar.TargetChoice
end Unit232
section Unit243
-- ryo.TargetJointSixthBits
open Finset
open scoped Classical BigOperators
namespace ryo.Planar.TargetChoice

def finRangeEquiv (m : ℕ) :
    Fin m ≃ {b : ℕ // b ∈ Finset.range m} where
  toFun a := ⟨a.val, Finset.mem_range.mpr a.isLt⟩
  invFun b := ⟨b.val, Finset.mem_range.mp b.property⟩
  left_inv := by intro a; ext; rfl
  right_inv := by intro b; ext; rfl

def finRangeMaskEquiv (m : ℕ) :
    Finset (Fin m) ≃ Finset {b : ℕ // b ∈ Finset.range m} :=
  (finRangeEquiv m).finsetCongr

end ryo.Planar.TargetChoice
end Unit243
section Unit249
-- ryo.TargetJointSixthActual
open Finset SimpleGraph
open scoped Classical BigOperators
namespace ryo.Planar.TargetChoice
open ryo.Planar.BagState
open ryo.Planar.ExceptionalActualCenters

/-- The graph-independent mask range used by the joint seed contains every
realized mass bin at each dependent window and shift. -/
theorem all_shifted_bins_subset_joint_ambient
    {n N : ℕ} {G : SimpleGraph (Fin n)}
    (S : State G) (T : Fin N → ℕ)
    (i : Fin N) (s : Fin (T i)) :
    Finset.univ.image (fun x : Fin n =>
      (Nat.log2 (S.mass x) + s.val) / T i) ⊆
      Finset.range (n * (n + 1) + Finset.univ.sup T + 1) := by
  intro b hb
  obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hb
  exact all_shifted_bins_in_joint_ambient S T i s x

end ryo.Planar.TargetChoice
end Unit249
section Unit253
-- ryo.BagRoundParameterChoice
open SimpleGraph Finset
open scoped Classical BigOperators
namespace ryo.Planar.BagRoundParameterChoice

/-- An integer covering any positive real link threshold. -/
noncomputable def coverCount (τ : ℝ) (hτ : 0 < τ) (A : ℕ) : ℕ :=
  Classical.choose (Archimedean.arch (A : ℝ) hτ)

theorem coverCount_spec (τ : ℝ) (hτ : 0 < τ) (A : ℕ) :
    (A : ℝ) ≤ (coverCount τ hτ A : ℝ) * τ := by
  simpa only [coverCount, nsmul_eq_mul] using
    (Classical.choose_spec (Archimedean.arch (A : ℝ) hτ))

/-- The coefficient appearing in the actual exceptional discard charge. -/
def exceptionalCoefficient (D K A r : ℕ) : ℕ :=
  4 * ((((D + K + 1) ^ r) * ((D + K + 1) ^ r) * (D + 1) + 1) *
    (2 ^ (4 * (D + 1)) * 3)) * A ^ r

/-- All three lower-endpoint-dependent requirements for the upper endpoint:
source-target separation, exceptional budget, and bin separation. -/
noncomputable def required (τ : ℝ) (hτ : 0 < τ)
    (D J r A : ℕ) : ℕ :=
  max (2 * A * (A ^ r * A ^ r))
    (max (J * exceptionalCoefficient D (coverCount τ hτ A) A r)
      (2 ^ (J * (2 * Nat.log2 A + 1)) * A ^ r))

end ryo.Planar.BagRoundParameterChoice
end Unit253
section Unit254
-- ryo.TargetSixthParameterChoice
namespace ryo.Planar.TargetChoice

/-- Every fixed sixth-stage scale admits graph-order-independent covering,
small-group and next-round mass-window parameters. -/
theorem exists_sixth_parameters
    (τ ρ : ℝ) (hτ : 0 < τ) (hρ : 0 < ρ)
    (k T i D : ℕ) :
    ∃ K t k' : ℕ,
      (2 ^ k : ℝ) ≤ (K : ℝ) * τ ∧
      (let a := 3 * 2 ^ (2 * (D + 1)) * (3 * (D + 1))
       let F := 2 ^ (2 * a + (3 * (D + 1)) * (D + 1))
       ((2 ^ T * F : ℕ) : ℝ) ≤ ρ * (t : ℝ)) ∧
      2 ^ k ≤ 2 ^ k' ∧
      t ≤ 2 ^ k' ∧
      (2 ^ k) ^ (5 ^ i) * K *
        ryo.TargetCapacity.ballCapacity (D + K) (5 ^ i) ≤ 2 ^ k' ∧
      (let C := (2 ^ k) ^ (5 ^ i) * K *
         ryo.TargetCapacity.ballCapacity (D + K) (5 ^ i)
       let H := max (C * (2 ^ k) * t)
         (max (C * (2 ^ k)) (max ((2 ^ k) * t) (2 ^ k)))
       H ≤ 2 ^ k') := by
  let K := ryo.Planar.BagRoundParameterChoice.coverCount τ hτ (2 ^ k)
  let a := 3 * 2 ^ (2 * (D + 1)) * (3 * (D + 1))
  let F := 2 ^ (2 * a + (3 * (D + 1)) * (D + 1))
  let t := ryo.Planar.BagRoundParameterChoice.coverCount ρ hρ (2 ^ T * F)
  let C := (2 ^ k) ^ (5 ^ i) * K *
    ryo.TargetCapacity.ballCapacity (D + K) (5 ^ i)
  let H := max (C * (2 ^ k) * t)
    (max (C * (2 ^ k)) (max ((2 ^ k) * t) (2 ^ k)))
  obtain ⟨k', hOld, hTarget, hGroup, hConflict⟩ :=
    exists_mark_window k t C H
  refine ⟨K, t, k', ?_, ?_, hOld, hTarget, hGroup, hConflict⟩
  · exact_mod_cast
      ryo.Planar.BagRoundParameterChoice.coverCount_spec τ hτ (2 ^ k)
  · change ((2 ^ T * F : ℕ) : ℝ) ≤ ρ * (t : ℝ)
    calc
      _ ≤ (t : ℝ) * ρ :=
        ryo.Planar.BagRoundParameterChoice.coverCount_spec ρ hρ (2 ^ T * F)
      _ = ρ * (t : ℝ) := mul_comm _ _

end ryo.Planar.TargetChoice
end Unit254
section Unit259
-- ryo.TargetJointSixthAll
open Finset SimpleGraph
open scoped Classical BigOperators
namespace ryo.Planar.TargetChoice
open ryo.Planar.BagState
open ryo.Planar.ExceptionalActualCenters

/-- Local sixth-state invariants, including the actual discarded graph. -/
def jointSixthInvariant
    {n N J m : ℕ} (g : AtlasA.Graph n)
    (S : State (ryo.PlaneDrawingBridge.graph g))
    (τ ρ : ℝ) (D : ℕ) (k B T : Fin N → ℕ)
    (hU : ∀ (i : Fin N) (s : Fin (T i)),
      Finset.univ.image (fun z : Fin n =>
        (Nat.log2 (S.mass z) + s.val) / T i) ⊆ Finset.range m)
    (K t kp : (i : Fin N) → Fin J → ℕ)
    (i : Fin N) (s : Fin (T i)) (j : Fin J) (bits : Finset (Fin m))
    (M : State (ryo.PlaneDrawingBridge.graph g)) : Prop :=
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
  let C := (2 ^ k i) ^ (5 ^ j.val) * K i j *
    ryo.TargetCapacity.ballCapacity (D + K i j) (5 ^ j.val)
  let D' := max ((3 * (D + 1)) * (D + K i j + 1) * (t i j * C + 1))
    ((D + K i j + 1) * (t i j * C) + (D + K i j))
  M.H = (Z.discard small).H ∧
    (∀ x, M.supportConflict.degree x ≤ D') ∧
    (∀ x y, M.supportConflict.Adj x y →
      M.mass x ≤ M.mass y * 2 ^ kp i j) ∧
    (∀ x y, M.marked.Adj x y →
      M.mass x ≤ M.mass y * 2 ^ kp i j) ∧
    (∀ u v, M.UnmarkedCrossEdge u v →
      Z.UnmarkedCrossEdge u v ∧ S.UnmarkedCrossEdge u v) ∧
    CoversActiveBags (Z.discard small) M

/-- Simultaneous graph-independent sixth parameters for every window and radius. -/
theorem exists_joint_sixth_parameter_families
    {N J : ℕ} (τ ρ : ℝ) (hτ : 0 < τ) (hρ : 0 < ρ)
    (D : ℕ) (k T : Fin N → ℕ) :
    ∃ K t kp : (i : Fin N) → Fin J → ℕ,
      (∀ i j, (2 ^ k i : ℝ) ≤ (K i j : ℝ) * τ) ∧
      (∀ i j,
        let a := 3 * 2 ^ (2 * (D + 1)) * (3 * (D + 1))
        let F := 2 ^ (2 * a + (3 * (D + 1)) * (D + 1))
        ((2 ^ T i * F : ℕ) : ℝ) ≤ ρ * (t i j : ℝ)) ∧
      (∀ i j, 2 ^ k i ≤ 2 ^ kp i j) ∧
      (∀ i j, t i j ≤ 2 ^ kp i j) ∧
      (∀ i j, (2 ^ k i) ^ (5 ^ j.val) * K i j *
        ryo.TargetCapacity.ballCapacity (D + K i j) (5 ^ j.val) ≤ 2 ^ kp i j) ∧
      (∀ i j,
        let C := (2 ^ k i) ^ (5 ^ j.val) * K i j *
          ryo.TargetCapacity.ballCapacity (D + K i j) (5 ^ j.val)
        let H := max (C * (2 ^ k i) * t i j)
          (max (C * (2 ^ k i)) (max ((2 ^ k i) * t i j) (2 ^ k i)))
        H ≤ 2 ^ kp i j) := by
  classical
  have hlocal : ∀ (i : Fin N) (j : Fin J),
      ∃ K t kp : ℕ,
        (2 ^ k i : ℝ) ≤ (K : ℝ) * τ ∧
        (let a := 3 * 2 ^ (2 * (D + 1)) * (3 * (D + 1))
         let F := 2 ^ (2 * a + (3 * (D + 1)) * (D + 1))
         ((2 ^ T i * F : ℕ) : ℝ) ≤ ρ * (t : ℝ)) ∧
        2 ^ k i ≤ 2 ^ kp ∧ t ≤ 2 ^ kp ∧
        (2 ^ k i) ^ (5 ^ j.val) * K *
          ryo.TargetCapacity.ballCapacity (D + K) (5 ^ j.val) ≤ 2 ^ kp ∧
        (let C := (2 ^ k i) ^ (5 ^ j.val) * K *
           ryo.TargetCapacity.ballCapacity (D + K) (5 ^ j.val)
         let H := max (C * (2 ^ k i) * t)
           (max (C * (2 ^ k i)) (max ((2 ^ k i) * t) (2 ^ k i)))
         H ≤ 2 ^ kp) := by
    intro i j
    exact exists_sixth_parameters τ ρ hτ hρ (k i) (T i) j.val D
  choose K t kp hK ht hOld hTarget hGroup hConflict using hlocal
  exact ⟨K, t, kp, hK, ht, hOld, hTarget, hGroup, hConflict⟩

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

/-- The same common-seed output has its actual physical bags and
fully normalized comparable marks. -/
def jointSixthPhysicalInvariant
    {n N J m : ℕ} (g : AtlasA.Graph n)
    (S : State (ryo.PlaneDrawingBridge.graph g))
    (τ ρ : ℝ) (D : ℕ) (k B T : Fin N → ℕ)
    (hU : ∀ (i : Fin N) (s : Fin (T i)),
      Finset.univ.image (fun z : Fin n =>
        (Nat.log2 (S.mass z) + s.val) / T i) ⊆ Finset.range m)
    (K t kp : (i : Fin N) → Fin J → ℕ)
    (i : Fin N) (s : Fin (T i)) (j : Fin J) (bits : Finset (Fin m))
    (M : State (ryo.PlaneDrawingBridge.graph g)) : Prop :=
  jointSixthInvariant g S τ ρ D k B T hU K t kp i s j bits M ∧
  (let Q := S.preRound τ (k i) (B i) (T i) s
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
   SixthPhysicalOutput live M R choice src) ∧
  (∀ x y, M.marked.Adj x y ↔
    (quotient M.H M.active M.bag).Adj x y ∧
      M.mass x ≤ M.mass y * 2 ^ kp i j ∧
      M.mass y ≤ M.mass x * 2 ^ kp i j)

end ryo.Planar.TargetChoice
end Unit260
section Unit267
-- ryo.TargetPhysicalReachability
open Finset SimpleGraph
open scoped Classical BigOperators
namespace ryo.Planar.TargetChoice
open ryo.Planar.BagState
open ryo.Planar.ExceptionalActualCenters
open ryo.Planar.ChoiceFamily

/-- A uniform next-round support diameter, fixed from public radius J. -/
def nextJointSupportDiameter (L J : ℕ) : ℕ :=
  max L (2 * (2 * ((5 ^ J + 1) * (L + 1)) + L + 1))

end ryo.Planar.TargetChoice
end Unit267
section Unit271
-- ryo.TargetOrderFreeParameters
namespace ryo.Planar.TargetChoice

/-- Sixth-stage parameters are numerical data, with no graph order in their
type. The ambient bit space may still depend on the order. -/
structure OrderFreeSixthParameters
    {N J : ℕ} (τ ρ : ℝ) (D : ℕ) (k T : Fin N → ℕ) where
  K : Fin N → Fin J → ℕ
  t : Fin N → Fin J → ℕ
  kp : Fin N → Fin J → ℕ
  hK : ∀ i j, (2 ^ k i : ℝ) ≤ (K i j : ℝ) * τ
  ht : ∀ i j,
    let a := 3 * 2 ^ (2 * (D + 1)) * (3 * (D + 1))
    let F := 2 ^ (2 * a + (3 * (D + 1)) * (D + 1))
    ((2 ^ T i * F : ℕ) : ℝ) ≤ ρ * (t i j : ℝ)
  hOld : ∀ i j, 2 ^ k i ≤ 2 ^ kp i j
  hTarget : ∀ i j, t i j ≤ 2 ^ kp i j
  hGroup : ∀ i j, (2 ^ k i) ^ (5 ^ j.val) * K i j *
    ryo.TargetCapacity.ballCapacity (D + K i j) (5 ^ j.val) ≤ 2 ^ kp i j
  hConflict : ∀ i j,
    let C := (2 ^ k i) ^ (5 ^ j.val) * K i j *
      ryo.TargetCapacity.ballCapacity (D + K i j) (5 ^ j.val)
    let H := max (C * (2 ^ k i) * t i j)
      (max (C * (2 ^ k i)) (max ((2 ^ k i) * t i j) (2 ^ k i)))
    H ≤ 2 ^ kp i j

noncomputable def chooseOrderFreeSixthParameters
    {N J : ℕ} (τ ρ : ℝ) (hτ : 0 < τ) (hρ : 0 < ρ)
    (D : ℕ) (k T : Fin N → ℕ) :
    OrderFreeSixthParameters (J := J) τ ρ D k T := by
  classical
  let w := exists_joint_sixth_parameter_families (J := J) τ ρ hτ hρ D k T
  let K := Classical.choose w
  let wt := Classical.choose_spec w
  let t := Classical.choose wt
  let wkp := Classical.choose_spec wt
  let kp := Classical.choose wkp
  let hs := Classical.choose_spec wkp
  exact ⟨K, t, kp, hs.1, hs.2.1, hs.2.2.1, hs.2.2.2.1,
    hs.2.2.2.2.1, hs.2.2.2.2.2⟩

noncomputable def orderFreeRoundParameters
    (τ ρ : ℝ) (hτ : 0 < τ) (hρ : 0 < ρ)
    (D base N J : ℕ) :
    let req := ryo.Planar.BagRoundParameterChoice.required τ hτ D N (5 ^ J)
    let k : Fin N → ℕ := fun i =>
      ryo.Planar.GapWindowChoice.exponent base req i
    let T : Fin N → ℕ := fun i => N * (2 * k i + 1)
    OrderFreeSixthParameters (J := J) τ ρ D k T := by
  dsimp only
  exact chooseOrderFreeSixthParameters τ ρ hτ hρ D _ _

end ryo.Planar.TargetChoice
end Unit271
section Unit281
-- ryo.TargetRoundIteration
open Finset SimpleGraph
open scoped Classical BigOperators
namespace ryo.Planar.TargetChoice
open ryo.Planar.BagState

/-- The degree and two mass comparisons needed to run another round. -/
structure RoundData {n : ℕ} (g : AtlasA.Graph n) where
  state : State (ryo.PlaneDrawingBridge.graph g)
  degreeBound : ℕ
  massExponent : ℕ
  degree_le : ∀ x, state.supportConflict.degree x ≤ degreeBound
  conflict_mass_le : ∀ x y, state.supportConflict.Adj x y →
    state.mass x ≤ state.mass y * 2 ^ massExponent
  mark_mass_le : ∀ x y, state.marked.Adj x y →
    state.mass x ≤ state.mass y * 2 ^ massExponent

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

def outputDegree (D : ℕ) (k : Fin N → ℕ)
    (K t : Fin N → Fin J → ℕ) (i : Fin N) (j : Fin J) : ℕ :=
  let C := (2 ^ k i) ^ (5 ^ j.val) * K i j *
    ryo.TargetCapacity.ballCapacity (D + K i j) (5 ^ j.val)
  max ((3 * (D + 1)) * (D + K i j + 1) * (t i j * C + 1))
    ((D + K i j + 1) * (t i j * C) + (D + K i j))

def publicDegreeEnvelope (D : ℕ) (k : Fin N → ℕ)
    (K t : Fin N → Fin J → ℕ) : ℕ :=
  Finset.univ.sup (fun ij : Fin N × Fin J => outputDegree D k K t ij.1 ij.2)

def publicMassEnvelope (kp : Fin N → Fin J → ℕ) : ℕ :=
  Finset.univ.sup (fun ij : Fin N × Fin J => kp ij.1 ij.2)

/-- The actual edge and vertex deletion charge of a physical round. -/
noncomputable def publicPhysicalCost {n : ℕ} {g : AtlasA.Graph n}
    (S M : State (ryo.PlaneDrawingBridge.graph g)) : ℝ :=
  (((S.H.edgeFinset \ M.H.edgeFinset).card +
    ((S.active.biUnion S.bag) \ (M.active.biUnion M.bag)).card : ℕ) : ℝ)

noncomputable def publicPhysicalResidual {n : ℕ} {g : AtlasA.Graph n}
    (weight : Fin n × Fin n → ℝ)
    (M : State (ryo.PlaneDrawingBridge.graph g)) : ℝ :=
  ∑ e : Fin n × Fin n,
    if M.UnmarkedCrossEdge e.1 e.2 then weight e else 0

end ryo.Planar.TargetChoice
end Unit282
section Unit285
-- ryo.TargetPublicRoundSchedule
/-! Numerical parameters for every branch of one public round are chosen
from the current uniform degree bound, never from a graph or a seed history. -/

namespace ryo.Planar.TargetChoice

open scoped Classical BigOperators
open ryo.Planar.BagState

structure PublicBounds where
  degree : ℕ
  exponent : ℕ
  diameter : ℕ

structure PublicPhysicalData {n : ℕ} (g : AtlasA.Graph n)
    (b : PublicBounds) where
  round : RoundData g
  degree_eq : round.degreeBound = b.degree
  exponent_eq : round.massExponent = b.exponent
  self : SelfSupported round.state
  diameter_bound : ∀ z ∈ round.state.active,
    ∀ u v : (round.state.support z : Set (Fin n)),
      ((ryo.PlaneDrawingBridge.graph g).induce
        (round.state.support z : Set (Fin n))).dist u v ≤ b.diameter
  walk_bound : ∀ z ∈ round.state.active,
    ∀ u v : (round.state.support z : Set (Fin n)),
      ∃ p : ((ryo.PlaneDrawingBridge.graph g).induce
        (round.state.support z : Set (Fin n))).Walk u v,
        p.length ≤ b.diameter

end ryo.Planar.TargetChoice
end Unit285
section Unit293
-- ryo.BoundedPartition
/-! A finite round of the bounded-degree partition argument. The small-cut,
candidate coverage, and conflict bounds are explicit hypotheses. -/
namespace ryo.Planar.BoundedPartition
open scoped Classical BigOperators
open ryo.Planar.EligibleMass ryo.Planar.PriorityWin

variable {C E A : Type*} [Fintype C] [DecidableEq C]
  [Fintype E] [Fintype A] [DecidableEq A] [LinearOrder A]

/-- Eligible connected induced vertex sets, as in the partition round.
The boundary and mass functions are supplied by the graph's edge weights. -/
noncomputable def eligibleSets {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (boundarySet massSet : Finset V → ℝ)
    (b : ℝ) (k : ℕ) : Finset (Finset V) :=
  Finset.univ.filter fun P => P.Nonempty ∧ P.card ≤ k ∧
    (G.induce (P : Set V)).Connected ∧ boundarySet P ≤ (b / 2) * massSet P

end ryo.Planar.BoundedPartition
end Unit293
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

noncomputable def minMark (mark : V → Fin q)
    (P : Finset V) (hP : P.Nonempty) : Fin q :=
  (P.image mark).min' (hP.image mark)

omit [Fintype V] [DecidableEq V] in
theorem exists_minMark (mark : V → Fin q)
    (P : Finset V) (hP : P.Nonempty) :
    ∃ v ∈ P, mark v = minMark mark P hP := by
  have hmem : minMark mark P hP ∈ P.image mark := by
    exact Finset.min'_mem _ _
  obtain ⟨v, hv, heq⟩ := Finset.mem_image.mp hmem
  exact ⟨v, hv, heq⟩

noncomputable def anchor (mark : V → Fin q)
    (P : Finset V) (hP : P.Nonempty) : V :=
  Classical.choose (exists_minMark mark P hP)

/-- One candidate priority is read from the bank stored at its marked
anchor, using the set of its vertex marks as an invariant address. -/
noncomputable def candidatePriority {p : ℕ}
    (label : V → Fin q × (Finset (Fin q) → Fin p))
    (P : Finset V) (hP : P.Nonempty) : Fin p :=
  let mark : V → Fin q := fun v => (label v).1
  (label (anchor mark P hP)).2 (P.image mark)

/-- A collision guard is checked inside each candidate. The strict priority
rule declines all ties, so no ambient or label-dependent tie breaker enters
the selected family. -/
def markedCandidateValid {p : ℕ}
    (label : V → Fin q × (Finset (Fin q) → Fin p))
    (P : Finset V) : Prop :=
  Set.InjOn (fun v => (label v).1) (↑P : Set V)

def strictSelected {p : ℕ}
    (label : V → Fin q × (Finset (Fin q) → Fin p))
    (candidates : Finset (Finset V)) (P : Finset V)
    (hP : P.Nonempty) : Prop :=
  P ∈ candidates ∧ markedCandidateValid label P ∧
    ∀ Q ∈ candidates, ∀ hQ : Q.Nonempty,
      markedCandidateValid label Q → Q ≠ P → (P ∩ Q).Nonempty →
        candidatePriority label P hP < candidatePriority label Q hQ

end ryo.Planar.TargetPrivateCandidateSlots
end Unit295
section Unit301
-- ryo.TargetPrivateBoundaryTransport
/-! Weighted edge boundary and vertex mass commute with graph isomorphisms.
The intended use is the root-domain quotient isomorphism of a physical view. -/

namespace ryo.Planar.TargetPrivateBoundaryTransport

open scoped Classical BigOperators

noncomputable def vertexMass
    {V : Type*} [Fintype V] [DecidableEq V]
    (μ : V → ℝ) (P : Finset V) : ℝ := ∑ v ∈ P, μ v

noncomputable def edgeBoundary
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (μ : V → ℝ) (P : Finset V) : ℝ :=
  ∑ e : G.edgeFinset,
    if (e.1.out.1 ∈ P) ≠ (e.1.out.2 ∈ P) then
      min (μ e.1.out.1) (μ e.1.out.2) else 0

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

def selectedCarrier
    {V : Type*} [Fintype V] [DecidableEq V] {p₀ p₁ : ℕ}
    (J : SimpleGraph V) (μ : V → ℝ) (b : ℝ) (k : ℕ)
    (label : V → Fin p₀ × (Finset (Fin p₀) → Fin p₁))
    (v : V) : Prop :=
  ∃ P, ∃ hP : P ∈ eligibleSets J (edgeBoundary J μ)
      (vertexMass μ) b k,
    v ∈ P ∧ strictSelected label
      (eligibleSets J (edgeBoundary J μ) (vertexMass μ) b k)
      P (Finset.mem_filter.mp hP).2.1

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

noncomputable def restrictedMass
    {n : ℕ} {G : SimpleGraph (Fin n)}
    (S : State G) (U : Finset (Fin n)) (x : Fin n) : ℝ :=
  if x ∈ U then (S.mass x : ℝ) else 0

/-- One residual step removes all vertices covered by selected candidates. -/
noncomputable def restrictedNextActive
    {n p₀ p₁ : ℕ} {G : SimpleGraph (Fin n)}
    (S : State G) (U : Finset (Fin n)) (b : ℝ) (k : ℕ)
    (label : Fin n → Fin p₀ × (Finset (Fin p₀) → Fin p₁)) :
    Finset (Fin n) :=
  U.filter fun v =>
    ¬selectedCarrier (quotient S.H U S.bag)
      (restrictedMass S U) b k label v

/-- Iteration uses the fixed terminal public state and shrinks only the
private residual set. -/
noncomputable def restrictedRounds
    {n p₀ p₁ : ℕ} {G : SimpleGraph (Fin n)}
    (S : State G) (U : Finset (Fin n)) (b : ℝ) (k : ℕ)
    (labels : ℕ → Fin n → Fin p₀ × (Finset (Fin p₀) → Fin p₁)) :
    ℕ → Finset (Fin n)
  | 0 => U
  | t+1 => restrictedNextActive S (restrictedRounds S U b k labels t)
      b k (labels t)

end ryo.Planar.TargetPrivateRestrictedView
end Unit304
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

abbrev conflictCap (d k : ℕ) : ℕ := 2 ^ ((d + 1) ^ k * k)
abbrev baseAlphabet (d k : ℕ) : ℕ :=
  2 * (conflictCap d k * k) * (conflictCap d k * k) + 1

abbrev PrioritySample (V : Type*) (d k : ℕ) : Type _ :=
  (V → Fin (baseAlphabet d k)) ×
    ((V × Finset (Fin (baseAlphabet d k))) → Fin (2 * conflictCap d k))

def vertexLabel {V : Type*} {d k : ℕ}
    (ω : PrioritySample V d k) (v : V) :
    Fin (baseAlphabet d k) ×
      (Finset (Fin (baseAlphabet d k)) → Fin (2 * conflictCap d k)) :=
  (ω.1 v, fun key => ω.2 (v, key))

def selected {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (boundarySet massSet : Finset V → ℝ)
    (b : ℝ) (d k : ℕ)
    (ω : PrioritySample V d k) (P : Finset V) : Prop :=
  ∃ hP : P.Nonempty,
    strictSelected (vertexLabel ω)
      (eligibleSets G boundarySet massSet b k) P hP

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

abbrev VertexLabel (d k : ℕ) :=
  Fin (baseAlphabet d k) ×
    (Finset (Fin (baseAlphabet d k)) → Fin (2 * conflictCap d k))

def sampleEquiv {V : Type*} {d k : ℕ} :
    PrioritySample V d k ≃ (V → VertexLabel d k) where
  toFun ω v := (ω.1 v, fun key => ω.2 (v, key))
  invFun label := (fun v => (label v).1,
    fun vk => (label vk.1).2 vk.2)
  left_inv ω := by
    apply Prod.ext
    · funext v
      rfl
    · funext vk
      rfl
  right_inv label := by
    funext v
    apply Prod.ext
    · rfl
    · funext key
      rfl

end ryo.Planar.TargetPrivateLabelEquiv
end Unit307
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

noncomputable def nextResidual
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (m : V → ℝ)
    (b : ℝ) (d k : ℕ) (U : Finset V)
    (label : V → VertexLabel d k) : Finset V :=
  let GU := G.induce (↑U : Set V)
  let μ : (↑U : Set V) → ℝ := fun v => m v.1
  let w : GU.edgeFinset → ℝ := fun e =>
    min (μ e.1.out.1) (μ e.1.out.2)
  let massSet : Finset (↑U : Set V) → ℝ := fun P => ∑ v ∈ P, μ v
  let boundarySet : Finset (↑U : Set V) → ℝ := fun P =>
    ∑ e : GU.edgeFinset,
      if (e.1.out.1 ∈ P) ≠ (e.1.out.2 ∈ P) then w e else 0
  (Finset.univ.filter fun v : (↑U : Set V) =>
    ¬∃ P ∈ eligibleSets GU boundarySet massSet b k,
      selected GU boundarySet massSet b d k
        (sampleEquiv.symm (fun s => label s.1)) P ∧ v ∈ P).image Subtype.val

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
/-- A history of independent full-vertex label assignments. -/
def History (Γ : Type u) : ℕ → Type u
  | 0 => PUnit
  | n + 1 => History Γ n × Γ

noncomputable def residual
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (m : V → ℝ) (b : ℝ) (d k : ℕ) :
    (n : ℕ) → History (V → VertexLabel d k) n → Finset V
  | 0, _ => Finset.univ
  | n + 1, h =>
      nextResidual G m b d k (residual G m b d k n h.1) h.2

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

/-- A history whose rounds are a prescribed sequence of private labels. -/
def historyPrefix {Γ : Type*} (labels : ℕ → Γ) :
    (t : ℕ) → History Γ t
  | 0 => PUnit.unit
  | t+1 => (historyPrefix labels t, labels t)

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

noncomputable def finalMarkedCut
    {n : ℕ} {G : SimpleGraph (Fin n)}
    (S : State G) : State G :=
  S.cutLinks {e | e ∈ (quotient S.H S.active S.bag).edgeSet ∧
    e ∉ S.marked.edgeSet}

/-- The manuscript's final light-link deletion is performed only after
the unmarked links have been removed. -/
noncomputable def finalHeavyCut
    {n : ℕ} {G : SimpleGraph (Fin n)}
    (S : State G) (τ : ℝ) : State G :=
  (finalMarkedCut S).cutLinks ((finalMarkedCut S).lightPairs τ)

end ryo.Planar.TargetFinalMarkedCut
end Unit320
section Unit323
-- ryo.TargetFinalSelectedPieces
/-! Connect an actual terminal bag state to the finite path-piece input
used by the separator transfer argument. -/
namespace ryo.Planar.TargetFinalSelectedPieces

open scoped Classical
open SimpleGraph
open ryo.Planar.BagState

variable {n : ℕ} {G : SimpleGraph (Fin n)} (S : State G)

abbrev Active := (↑S.active : Set (Fin n))

noncomputable def activeQuotient : SimpleGraph (Active S) :=
  (quotient S.H S.active S.bag).induce (Active S)

end ryo.Planar.TargetFinalSelectedPieces
end Unit323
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

noncomputable def selectedFamily
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (m : V → ℝ)
    (b : ℝ) (d k : ℕ) (U : Finset V)
    (label : V → VertexLabel d k) :
    Finset (Finset (↑U : Set V)) :=
  let GU := G.induce (↑U : Set V)
  let μ : (↑U : Set V) → ℝ := fun v => m v.1
  let w : GU.edgeFinset → ℝ := fun e =>
    min (μ e.1.out.1) (μ e.1.out.2)
  let massSet : Finset (↑U : Set V) → ℝ := fun P => ∑ v ∈ P, μ v
  let boundarySet : Finset (↑U : Set V) → ℝ := fun P =>
    ∑ e : GU.edgeFinset,
      if (e.1.out.1 ∈ P) ≠ (e.1.out.2 ∈ P) then w e else 0
  (eligibleSets GU boundarySet massSet b k).filter fun P =>
    selected GU boundarySet massSet b d k
      (sampleEquiv.symm (fun v => label v.1)) P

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

noncomputable def mass (x : Active X) : ℝ := X.mass x.val

end ryo.Planar.TargetPhysicalDeletion433

namespace ryo.Planar.TargetPhysicalDeletion433
open ryo.PlaneDrawingBridge TargetChoice TargetFinalMarkedCut TargetFinalSelectedPieces
open TargetPrivateIteration TargetPrivateLabelEquiv
open scoped Classical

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

open TargetChoice TargetPrivateCandidateLocality

variable {n : ℕ} {G : SimpleGraph (Fin n)}

noncomputable def live (S : State G) (b : ℝ) (d k : ℕ)
    (l : ℕ → Fin n → VertexLabel d k) (t : ℕ) :=
  TargetPrivateIteration.residual (activeQuotient S) (mass S) b d k t
    (historyPrefix (fun j x => l j x.val) t)

def splitAtRound (S : State G) (b : ℝ) (d k : ℕ)
    (l : ℕ → Fin n → VertexLabel d k) (t : ℕ) (v w : Fin n) : Prop :=
  let U := live S b d k l t
  ∃ x y : (↑U : Set (Active S)), x.val.val = v ∧ y.val.val = w ∧
    ∃ P ∈ selectedFamily (activeQuotient S) (mass S) b d k U (fun a => l t a.val),
      x ∈ P ∧ y ∉ P

end ryo.Planar.TargetActiveResidual433
end Unit356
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

noncomputable abbrev base (S : State G) := quotient S.H S.active S.bag

end ryo.Planar.TargetQuotientRounds433
end Unit358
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

def cuts (S : State G) (b : ℝ) (l : ℕ → Fin n → VertexLabel d k) (t : ℕ) (a z : Fin n) :=
  (∃ i < t, splitAtRound S b d k l i a z ∨ splitAtRound S b d k l i z a) ∨
    (a ≠ z ∧ a ∈ restrictedRounds S S.active b k l t ∧ z ∈ restrictedRounds S S.active b k l t)

def kept (S : State G) (b : ℝ) (l : ℕ → Fin n → VertexLabel d k) (t : ℕ) : SimpleGraph (Fin n) where
  Adj a z := (base S).Adj a z ∧ ¬cuts S b l t a z
  symm := ⟨by
    intro a z h
    refine ⟨h.1.symm,fun h' => h.2 ?_⟩
    rcases h' with ⟨i,hi,hx⟩|⟨hn,ha,hz⟩
    · exact Or.inl ⟨i,hi,hx.symm⟩
    · exact Or.inr ⟨hn.symm,hz,ha⟩⟩
  loopless := ⟨fun _ h => h.1.ne rfl⟩

end ryo.Planar.TargetQuotientPart433
end Unit361
section Unit362
-- ryo.TargetPrivateComponent433
namespace ryo.Planar.TargetPrivateComponent433
open scoped Classical
open SimpleGraph TargetPrivateEdge433 TargetPrivateLabelEquiv TargetChoice
open TargetPrivateClosed433 TargetFinalMarkedCut ryo.StableTargets

variable {n : ℕ} {g g' : AtlasA.Graph n} {B : PublicBounds}

noncomputable abbrev terminal (P : PublicPhysicalData g B) (τ : ℝ) :=
  finalHeavyCut P.round.state τ

end ryo.Planar.TargetPrivateComponent433
end Unit362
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

def blank (d k : ℕ) : VertexLabel d k :=
  (⟨0,by unfold baseAlphabet; omega⟩,fun _ => ⟨0,by unfold conflictCap; positivity⟩)

abbrev Sample (n d k t : ℕ) := Fin n → Fin t → VertexLabel d k

def stream {V : Type*} (ω : V → Fin t → VertexLabel d k) (i : ℕ) (v : V) :=
  if h : i < t then ω v ⟨i,h⟩ else blank d k

end
end ryo.Planar.TargetPrivateLaw433
end Unit365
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

noncomputable def part (S : State G) (b : ℝ) (d k t : ℕ) (ω : Sample n d k t) (x : Fin n) :=
  region (kept S b (stream ω) t) x

end ryo.Planar.TargetQuotientPart433
end Unit366
section Unit380
-- ryo.TargetSeparatedEdges433
namespace ryo.Planar.TargetSeparatedEdges433
open scoped Classical
open SimpleGraph BagState TargetHistogram TargetQuotientPart433 TargetQuotientRounds433
open TargetPrivateLaw433 TargetPrivateEdge433 TargetPhysicalDeletion433 TargetFinalSelectedPieces
open TargetBagObservation433 TargetCanonicalComponent433 ryo.PlaneDrawingBridge TCS500.Full.D
noncomputable section

variable {n : ℕ} {G : SimpleGraph (Fin n)} (S : State G)

abbrev Edge := ↥S.H.edgeFinset

theorem ends (e : Edge S) :
    ∃ a c : Fin n, a ∈ S.active ∧ c ∈ S.active ∧
      ∃ u ∈ S.bag a, ∃ v ∈ S.bag c, S.H.Adj u v ∧ s(u,v) = e.val := by
  obtain ⟨z,hz⟩ := e
  induction z using Sym2.inductionOn with
  | _ u v =>
    have h := mem_edgeFinset.mp hz
    obtain ⟨hu,hv⟩ := S.edge_covered _ _ h
    obtain ⟨a,ha,ua⟩ := Finset.mem_biUnion.mp hu
    obtain ⟨c,hc,vc⟩ := Finset.mem_biUnion.mp hv
    exact ⟨a,c,ha,hc,u,ua,v,vc,h,rfl⟩

def src (e : Edge S) := (ends S e).choose
def dst (e : Edge S) := (ends S e).choose_spec.choose

def separated {U : Type*} (w : Fin n → U) :=
  Finset.univ.filter fun e : Edge S => w (src S e) ≠ w (dst S e)

end
end ryo.Planar.TargetSeparatedEdges433
end Unit380
