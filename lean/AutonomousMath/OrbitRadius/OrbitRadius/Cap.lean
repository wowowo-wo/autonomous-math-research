import OrbitRadius.Width

namespace OrbitRadius.Bounds

variable {B Q : Type} {r : Mat B} {d : Mat Q} (c : Bounds r d) {R : ℝ}

noncomputable def limit (R : ℝ) (a b : B × Q) :=
  min (R + max 0 (c.p a.2 b.2 - r.d a.1 b.1))
      (max (2*R) (c.p a.2 b.2 + 2*(R-c.T)))

theorem limit_symm (R : ℝ) (a b : B × Q) : c.limit R a b = c.limit R b a := by
  unfold limit
  rw [c.ps a.2 b.2,r.symm]

theorem limit_lo (ha : c.A ≤ 2*R) (a b : B × Q) :
    R ≤ c.limit R a b ∧ c.p a.2 b.2 + R - c.T ≤ c.limit R a b := by
  have h := c.positive ha
  have e := le_max_left (0 : ℝ) (c.p a.2 b.2 - r.d a.1 b.1)
  have g := le_max_right (0 : ℝ) (c.p a.2 b.2 - r.d a.1 b.1)
  unfold limit
  refine ⟨le_min (by linarith) ((show R ≤ 2*R by linarith).trans (le_max_left _ _)), ?_⟩
  apply le_min
  · linarith [c.rad a.1 b.1]
  rcases lt_or_ge R c.T with k|k
  · exact le_max_of_le_left (by linarith [c.small ha k a.2 b.2])
  exact le_max_of_le_right (by linarith)

theorem limit_tri (ha : c.A ≤ 2*R) (a b e : B × Q) :
    c.limit R a e ≤ c.limit R a b + c.limit R b e := by
  obtain ⟨l,h⟩ := c.limit_lo ha a b
  obtain ⟨m,k⟩ := c.limit_lo ha b e
  apply (min_le_right _ _).trans
  apply max_le <;> linarith [c.pt a.2 b.2 e.2]

theorem limit_fiber (ha : c.A ≤ 2*R) (hm : c.M ≤ R) (i : B) (x y : Q) :
    d.d x y ≤ c.limit R (i,x) (i,y) := by
  simp only [limit,r.refl,sub_zero,max_eq_right (c.pn x y)]
  apply le_min
  · linarith [c.dq x y,c.spread x y]
  rcases c.common ha x y with h|h
  · exact le_max_of_le_left ((c.dq x y).trans h)
  exact le_max_of_le_right ((c.dq x y).trans h)

end OrbitRadius.Bounds
