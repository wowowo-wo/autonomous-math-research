import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

namespace OrbitRadius

structure Mat (X : Type) where
  d : X → X → ℝ
  refl : ∀ x, d x x = 0
  symm : ∀ x y, d x y = d y x
  pos : ∀ {x y}, x ≠ y → 0 < d x y
  tri : ∀ x y z, d x z ≤ d x y + d y z

theorem Mat.nn {X : Type} (d : Mat X) (x y : X) : 0 ≤ d.d x y := by
  by_cases h : x = y
  · rw [h, d.refl]
  · exact (d.pos h).le

variable {B Q : Type}

def Internal (d : Mat Q) (f : Mat (B × Q)) : Prop :=
  ∀ u x y, f.d (u,x) (u,y) = d.d x y

end OrbitRadius
