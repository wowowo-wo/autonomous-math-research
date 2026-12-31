import OrbitRadius.RadiusMain

namespace OrbitRadius

noncomputable def segment {X : Type} (f g : Mat X) (t : ℝ) (l : 0 ≤ t) (u : t ≤ 1) : Mat X where
  d x y := (1-t)*f.d x y + t*g.d x y
  refl x := by simp [f.refl,g.refl]
  symm x y := by rw [f.symm x y,g.symm x y]
  pos := by
    intro x y h
    rcases l.eq_or_lt with e|p
    · rw [← e, sub_zero, one_mul, zero_mul, add_zero]
      exact f.pos h
    exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr u) (f.nn _ _))
      (mul_pos p (g.pos h))
  tri x y z := by
    linarith only [mul_le_mul_of_nonneg_left (f.tri x y z) (sub_nonneg.mpr u),
      mul_le_mul_of_nonneg_left (g.tri x y z) l]

variable {B Q : Type} {r : Mat B} {d : Mat Q} {f g : Mat (B × Q)} {S : ℝ}

theorem segment_keeps (h : Keeps r d f g) (t : ℝ) (l : 0 ≤ t) (u : t ≤ 1) :
    Keeps r d f (segment f g t l u) := by
  intro i j k hk x hx
  simp only [segment]
  linarith only [mul_le_mul_of_nonneg_left hx (sub_nonneg.mpr u),
    mul_le_mul_of_nonneg_left (h i j k hk x hx) l]

theorem segment_realizes (hf : Realizes r d f) (hg : Realizes r d g) (h : Keeps r d f g)
    (t : ℝ) (l : 0 ≤ t) (u : t ≤ 1) : Realizes r d (segment f g t l u) := by
  constructor
  · intro i x y
    simp only [segment,hf.1 i x y,hg.1 i x y]
    linarith
  intro i j
  obtain ⟨k,hk,hx⟩ := hf.2 i j
  exact ⟨k,hk,fun x => segment_keeps h t l u i j k hk x (hx x)⟩

theorem segment_error (hf : Error r d f S) (hg : Error r d g S)
    (t : ℝ) (l : 0 ≤ t) (u : t ≤ 1) : Error r d (segment f g t l u) S := by
  intro k hk a b
  obtain ⟨f₁,f₂⟩ := hf k hk a b
  obtain ⟨g₁,g₂⟩ := hg k hk a b
  simp only [segment]
  constructor
  · linarith only [mul_le_mul_of_nonneg_left f₁ (sub_nonneg.mpr u),
      mul_le_mul_of_nonneg_left g₁ l]
  · linarith only [mul_le_mul_of_nonneg_left f₂ (sub_nonneg.mpr u),
      mul_le_mul_of_nonneg_left g₂ l]

end OrbitRadius
