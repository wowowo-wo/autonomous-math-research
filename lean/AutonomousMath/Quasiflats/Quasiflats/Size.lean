import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-! # The integer lattice and its lengths -/

namespace Quasiflats
noncomputable section
abbrev L (n : ℕ) := Fin n → ℤ

structure Size {n : ℕ} (t : L n → ℝ) : Prop where
  nn : ∀ v, 0 ≤ t v
  zero : t 0 = 0
  neg : ∀ v, t (-v) = t v
  add : ∀ u v, t (u+v) ≤ t u + t v
  hom : ∀ (k : ℕ) v, t (k • v) = k * t v
  finite : ∀ R : ℝ, Set.Finite {v | t v ≤ R}

end
end Quasiflats
