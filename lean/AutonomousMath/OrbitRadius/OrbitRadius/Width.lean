import OrbitRadius.Orbit

namespace OrbitRadius.Bounds

variable {B Q : Type} {r : Mat B} {d : Mat Q} (c : Bounds r d) {R : ℝ}

theorem positive (ha : c.A ≤ 2*R) : 0 < R := by linarith [c.tpos,c.atLeast]

theorem small (ha : c.A ≤ 2*R) (hs : R < c.T) (x y : Q) : c.p x y ≤ c.T := by
  have w := c.range x y ha
  by_contra! h
  rw [max_eq_right (sub_nonneg.mpr h.le)] at w
  linarith [c.pq x y]

theorem common (ha : c.A ≤ 2*R) (x y : Q) :
    c.q x y ≤ 2*R ∨ c.q x y ≤ c.p x y + 2*(R-c.T) := by
  have w := c.range x y ha
  rcases le_total (c.p x y) c.T with h|h
  · rw [max_eq_left (sub_nonpos.mpr h)] at w
    left
    linarith [c.tpos]
  rw [max_eq_right (sub_nonneg.mpr h)] at w
  right
  linarith

theorem env {f : Mat (B × Q)} (hf : Realizes r d f) (i j : B) (x y : Q) :
    max 0 (c.p x y - r.d i j) ≤ f.d (i,x) (j,y) ∧
      f.d (i,x) (j,y) ≤ c.q x y + r.d i j := by
  obtain ⟨g,hg,e⟩ := hf.2 i j
  have lo := f.tri (j,g x) (i,x) (j,y)
  have hi := f.tri (i,x) (j,g x) (j,y)
  rw [hf.1,f.symm (j,g x)] at lo
  rw [hf.1] at hi
  exact ⟨max_le (f.nn _ _) (by linarith [c.p_le hg x y,e x]),by linarith [c.le_q hg x y,e x]⟩

end OrbitRadius.Bounds
