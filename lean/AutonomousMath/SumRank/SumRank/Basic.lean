import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Tactic.Linarith

/-! # Comparison with the diagonal assignment -/

namespace SumRank
noncomputable section

def Gap {n : ℕ} (A : Fin n → Fin n → ℝ) (B : ℝ) : Prop :=
  ∀ p : Equiv.Perm (Fin n), p ≠ 1 → B < (∑ i, A i i) - ∑ i, A i (p i)

def loss {X : Type*} (A : X → X → ℝ) (i j : X) := A i i + A j j - A i j - A j i

def Minor {X : Type*} (A : X → X → ℝ) (r : ℕ) (t : ℝ) : Prop :=
  ∃ a b : Fin r → X, Gap (fun i j => A (a i) (b j)) t

end
end SumRank
