import OrbitRadius.Base

namespace OrbitRadius

variable {B Q : Type}

def Iso (d : Mat Q) (g : Q ≃ Q) : Prop := ∀ x y, d.d (g x) (g y) = d.d x y

def Realizes (r : Mat B) (d : Mat Q) (f : Mat (B × Q)) : Prop :=
  Internal d f ∧ ∀ i j, ∃ g : Q ≃ Q, Iso d g ∧ ∀ x, f.d (i,x) (j,g x) ≤ r.d i j

structure Bounds (r : Mat B) (d : Mat Q) where
  p : Q → Q → ℝ
  q : Q → Q → ℝ
  M : ℝ
  T : ℝ
  A : ℝ
  p_le : ∀ {g}, Iso d g → ∀ x y, p x y ≤ d.d (g x) y
  le_q : ∀ {g}, Iso d g → ∀ x y, d.d (g x) y ≤ q x y
  low : ∀ x y, ∃ g, Iso d g ∧ p x y = d.d (g x) y
  high : ∀ x y, ∃ g, Iso d g ∧ q x y = d.d (g x) y
  mov : ∀ {g}, Iso d g → ∀ x, d.d (g x) x ≤ M
  maxMov : ∃ g, Iso d g ∧ ∃ x, M = d.d (g x) x
  rad : ∀ i j, r.d i j ≤ T
  diam : ∃ i j, i ≠ j ∧ r.d i j = T
  width : ∀ x y, q x y + T ≤ A + max 0 (p x y - T)
  maxWidth : ∃ x y, q x y + T = A + max 0 (p x y - T)

end OrbitRadius
