import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

namespace TripleReports

variable {V : Type}

structure IsMetric (d : V → V → ℝ) : Prop where
  nonneg : ∀ x y, 0 ≤ d x y
  refl : ∀ x, d x x = 0
  pos : ∀ x y, x ≠ y → 0 < d x y
  symm : ∀ x y, d x y = d y x
  triangle : ∀ x y z, d x z ≤ d x y + d y z

noncomputable def first (a b c : ℝ) := min a (min b c)
noncomputable def middle (a b c : ℝ) := max (min a b) (max (min a c) (min b c))

def Near (R a b : ℝ) : Prop := a ≤ R*b ∧ b ≤ R*a

def Agree (R : ℝ) (d e : V → V → ℝ) : Prop :=
  ∀ x y z, x ≠ y → x ≠ z → y ≠ z →
    Near R (first (d x y) (d x z) (d y z)) (first (e x y) (e x z) (e y z)) ∧
    Near R (middle (d x y) (d x z) (d y z)) (middle (e x y) (e x z) (e y z))

noncomputable def fullFactor (R : ℝ) := R^3 + R
noncomputable def clipFactor (R : ℝ) := min (R^5) (fullFactor R)

end TripleReports
