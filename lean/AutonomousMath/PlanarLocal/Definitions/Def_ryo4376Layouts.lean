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

section Unit317
-- ryo.Components
/-! Matching whole copies, with no vertex labels shared between inputs. -/

open TCS500.Full.D
open scoped Classical BigOperators

namespace ryo.Planar
noncomputable section

variable {n k : ℕ} {G H : UG n}

/-- The two inputs will use the same dictionary of part types. A part can
be large. The second coordinate is its copy number within the type. -/
structure Dictionary (k : ℕ) where
  size : Fin k → ℕ
  edge : Fin k → ℕ → ℕ → Bool

abbrev Slots (D : Dictionary k) (m : Fin k → ℕ) :=
  Σ i : Fin k, Fin (m i) × Fin (D.size i)

def link (D : Dictionary k) {m : Fin k → ℕ} (x y : Slots D m) : Bool :=
  if x.1 = y.1 ∧ x.2.1.val = y.2.1.val then
    D.edge x.1 x.2.2.val y.2.2.val else false

/-- Naming the parts in each cut graph independently. -/
structure Layout (G : UG n) (D : Dictionary k) where
  copies : Fin k → ℕ
  loc : Fin n ≃ Slots D copies
  graph : UG n
  simple : AtlasA.simple graph
  sub : ∀ i j, graph i j = true → G i j = true
  rule : ∀ i j, graph i j = link D (loc i) (loc j)

variable {D : Dictionary k}

def Layout.hist (L : Layout G D) (i : Fin k) : ℝ :=
  ((L.copies i * D.size i : ℕ) : ℝ)


/-- Unnormalized component counts are predicted by adding one vector per
root. Equal local views force equal predictions in the two inputs. -/
def prediction (K : Fin n → Fin k → ℝ) (i : Fin k) := ∑ v, K v i

def loss (L : Layout G D) (K : Fin n → Fin k → ℝ) :=
  (differentEdges G L.graph : ℝ) + ∑ i, |L.hist i - prediction K i|

end
end ryo.Planar
end Unit317
section Unit318
-- ryo.Shared
/-! Transfer from a single randomized rule to every pair of planar graphs.
The rule can depend on the order n. The radius cannot. -/

open TCS500.Full.D
open scoped Classical BigOperators

namespace ryo.Planar
noncomputable section

/-- For each order, one finite probability space supplies the local predictions
for every graph. The layout may use the whole graph. Weights are strictly
positive because we can omit zero-probability seeds. The error counts vertices
and deleted edges, without dividing by the order. -/
def SharedRule : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ r : ℕ, 1 ≤ r ∧ ∀ n : ℕ, 1 ≤ n →
    ∃ (k : ℕ) (D : Dictionary k) (b : ℕ) (p : Fin b → ℝ)
      (K : Fin b → UG n → Fin n → Fin k → ℝ),
      (∀ u, 0 < p u) ∧ (∑ u, p u) = 1 ∧
      (∀ u G H i j, AtlasA.simple G → AtlasA.simple H →
        AtlasA.plane G → AtlasA.plane H →
        nearRoot G H r i j → K u G i = K u H j) ∧
      ∀ G, AtlasA.simple G → AtlasA.plane G →
        ∃ L : Fin b → Layout G D,
          (∑ u, p u * loss (L u) (K u G)) ≤ δ * n

end
end ryo.Planar
end Unit318
