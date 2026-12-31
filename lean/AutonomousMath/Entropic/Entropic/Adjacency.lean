import Entropic.MeanZero
import Entropic.Regular
import Mathlib.Combinatorics.SimpleGraph.AdjMatrix

namespace Entropic
open Finset
noncomputable section

variable {X : Type} [Fintype X] (G : SimpleGraph X) [DecidableRel G.Adj]
  {d : ℕ} (hd : 3 ≤ d) (hG : G.IsRegularOfDegree d)

def ofGraph : Regular X where
  adj x y := decide (G.Adj x y)
  sym x y := by simp [G.adj_comm x y]
  irref x := by simp
  d := d
  large := hd
  degree x := by
    have h : (univ.filter fun y => decide (G.Adj x y) = true) = G.neighborFinset x := by
      ext y
      simp
    rw [h, G.card_neighborFinset_eq_degree, hG x]

theorem graph_neighbors (x : X) : (ofGraph G hd hG).N x = G.neighborFinset x := by
  ext y
  simp [Regular.N, ofGraph]

/-- Eigenvalue condition for the normalized adjacency A/d on the complement of constants.
Writing A f = d μ f leaves the matrix unnormalized. -/
def AdjacencyBound (d : ℕ) (P : ℝ → Prop) : Prop :=
  ∀ μ : ℝ, ∀ f : X → ℝ, f ≠ 0 → (∑ x, f x) = 0 →
    (G.adjMatrix ℝ).mulVec f = ((d : ℝ) * μ) • f → P μ

theorem graph_bound {P : ℝ → Prop} (h : AdjacencyBound G d P) :
    (ofGraph G hd hG).kernel.EigenBound P := by
  intro μ f hf hz he
  apply h μ f hf hz
  funext x
  rw [G.adjMatrix_mulVec_apply, ← graph_neighbors G hd hG, ← Regular.act, he]
  simp [ofGraph, mul_assoc]

end
end Entropic
