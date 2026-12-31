import OrbitRadius.RadiusMain

namespace OrbitRadius

def Within {X : Type} (f g : Mat X) (s : ℝ) : Prop :=
  ∀ a b, |f.d a b - g.d a b| ≤ s

namespace Bounds

variable {B Q : Type} {r : Mat B} {d : Mat Q} (c : Bounds r d) {R : ℝ}

def Fixed (R : ℝ) (f : Mat (B × Q)) : Prop :=
  ∀ a b, min (c.p a.2 b.2 + r.d a.1 b.1) (c.limit R a b) ≤ f.d a b ∧
    f.d a b ≤ c.limit R a b

theorem image (ha : c.A ≤ 2*R) (f : Mat (B × Q)) : c.Fixed R (c.center f ha) := by
  intro a b
  exact ⟨min_le_min (le_max_right _ _) le_rfl, min_le_right _ _⟩

theorem fixed_eq (ha : c.A ≤ 2*R) {f : Mat (B × Q)} (h : c.Fixed R f) (a b : B × Q) :
    (c.center f ha).d a b = f.d a b := by
  obtain ⟨l,u⟩ := h a b
  simp only [center,core]
  apply le_antisymm _ (le_min (le_max_left _ _) u)
  rcases min_le_iff.mp l with e|e
  · rw [max_eq_left e]
    exact min_le_left _ _
  exact (min_le_right _ _).trans e

theorem shift {s x y p q : ℝ} (hs : 0 ≤ s) (h : x ≤ y+s) :
    min (max x p) q ≤ min (max y p) q + s := by
  rw [← min_add_add_right]
  apply le_min
  · apply (min_le_left _ _).trans
    exact max_le (h.trans (add_le_add_left (le_max_left _ _) _))
      ((le_max_right _ _).trans (le_add_of_nonneg_right hs))
  exact (min_le_right _ _).trans (le_add_of_nonneg_right hs)

theorem nonexp (ha : c.A ≤ 2*R) (f g : Mat (B × Q)) (a b : B × Q) :
    |(c.center f ha).d a b - (c.center g ha).d a b| ≤ |f.d a b - g.d a b| := by
  apply abs_sub_le_iff.mpr
  constructor <;> apply sub_le_iff_le_add'.mpr <;> apply shift (abs_nonneg _)
  · linarith [le_abs_self (f.d a b - g.d a b)]
  linarith [neg_le_abs (f.d a b - g.d a b)]

end Bounds
end OrbitRadius
