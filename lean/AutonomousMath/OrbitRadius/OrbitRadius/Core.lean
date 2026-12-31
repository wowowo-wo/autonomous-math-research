import OrbitRadius.Cap

namespace OrbitRadius.Bounds

variable {B Q : Type} {r : Mat B} {d : Mat Q} (c : Bounds r d)

noncomputable def core (f : Mat (B × Q)) (a b : B × Q) :=
  max (f.d a b) (c.p a.2 b.2 + r.d a.1 b.1)

theorem core_symm (f : Mat (B × Q)) (a b : B × Q) : c.core f a b = c.core f b a := by
  unfold core
  rw [f.symm,r.symm,c.ps]

theorem core_tri (f : Mat (B × Q)) (a b e : B × Q) :
    c.core f a e ≤ c.core f a b + c.core f b e := by
  unfold core
  apply max_le
  · exact (f.tri a b e).trans (add_le_add (le_max_left _ _) (le_max_left _ _))
  apply le_trans _ (add_le_add (le_max_right _ _) (le_max_right _ _))
  linarith [c.pt a.2 b.2 e.2,r.tri a.1 b.1 e.1]

theorem mixed (f : Mat (B × Q)) (R : ℝ) (a b e : B × Q) :
    c.limit R a e ≤ c.core f a b + c.limit R b e := by
  have hp := c.pt a.2 b.2 e.2
  have hn := c.pn a.2 b.2
  have hr := r.nn a.1 b.1
  unfold core limit
  apply le_trans _ (add_le_add (le_max_right _ _) le_rfl)
  rw [min_def (α := ℝ) (R + max 0 (c.p b.2 e.2 - r.d b.1 e.1))]
  split
  · apply (min_le_left _ _).trans
    have w := r.tri b.1 a.1 e.1
    rw [r.symm b.1 a.1] at w
    rw [add_comm R, ← le_sub_iff_add_le]
    apply max_le <;> linarith [le_max_left (0 : ℝ) (c.p b.2 e.2 - r.d b.1 e.1),
      le_max_right (0 : ℝ) (c.p b.2 e.2 - r.d b.1 e.1)]
  apply (min_le_right _ _).trans
  apply max_le <;> linarith [le_max_left (2*R) (c.p b.2 e.2 + 2*(R-c.T)),
    le_max_right (2*R) (c.p b.2 e.2 + 2*(R-c.T))]

end OrbitRadius.Bounds
