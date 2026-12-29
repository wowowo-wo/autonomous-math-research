import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Strict fundamental cuts in a network with additional edges -/

namespace LevelTrees
open scoped Classical
noncomputable section
variable {V E : Type}

structure Net (V E : Type) where
  l : E → V
  r : E → V
  w : E → ℝ
  c : E → V → Bool
  extra : V → V → ℝ → Prop
  pos : ∀ e, 0 < w e
  basis : ∀ e j, c e (l j) ≠ c e (r j) ↔ e = j
  span : ∀ g : V → Bool, (∀ e, g (l e) = g (r e)) → ∀ x y, g x = g y
  strict : ∀ {x y a}, extra x y a → ∀ e, c e x ≠ c e y → w e + 1 ≤ a
  extra_pos : ∀ {x y a}, extra x y a → 1 ≤ a

namespace Net
variable (N : Net V E)

def Lip (f : V → ℝ) : Prop :=
  (∀ e, |f (N.l e) - f (N.r e)| ≤ N.w e) ∧
  ∀ ⦃x y a⦄, N.extra x y a → |f x - f y| ≤ a

def cheap (x y : V) : ℝ :=
  sSup {a | ∃ f, N.Lip f ∧ a = |f x - f y|}

def full [Fintype E] (x y : V) : ℝ :=
  ∑ e, if N.c e x = N.c e y then 0 else N.w e

end Net
end
end LevelTrees
