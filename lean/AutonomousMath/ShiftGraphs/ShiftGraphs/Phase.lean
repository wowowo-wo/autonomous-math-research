import ShiftGraphs.Family

/-! # Periodic extensions and selected components -/
namespace ShiftGraphs
variable {A : Type}

def Period (z : ℤ → A) (p : ℕ) : Prop := ∀ i, z (i+p) = z i
def Align (x : Word A) (z : ℤ → A) (n L R : ℕ) : Prop :=
  ∀ i : ℕ, L ≤ i → i+R < n → x i = z i
def Periodic (n M b : ℕ) (x : Word A) : Prop :=
  ∃ z : ℤ → A, ∃ p : ℕ, 1 ≤ p ∧ p ≤ b ∧ Period z p ∧ Align x z n M M

def On (D : A → A → Prop) (n r C : ℕ) (P : Word A → Prop)
    (c : Word A → Fin 2) : Prop :=
  ∀ x y, Valid D n x → P x →
    Relation.ReflTransGen (fun u v => Near D n r u v ∧ c u = c v ∧ P v) x y →
      Near D n C x y

structure Phase (n M b : ℕ) (x : Word A) where
  z : ℤ → A
  p : ℕ
  pos : 1 ≤ p
  bound : p ≤ b
  per : Period z p
  L : ℕ
  R : ℕ
  hL : L ≤ M
  hR : R ≤ M
  aligned : Align x z n L R
  left : 0 < L → x (L-1) ≠ z ((L:ℤ)-1)
  right : 0 < R → x (n-R) ≠ z ((n:ℤ)-R)

end ShiftGraphs
