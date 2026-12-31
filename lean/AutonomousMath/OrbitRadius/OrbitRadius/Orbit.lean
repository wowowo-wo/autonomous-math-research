import OrbitRadius.Data

namespace OrbitRadius

variable {B Q : Type} {r : Mat B} {d : Mat Q}

theorem Iso.inverse {g} (h : Iso d g) : Iso d g.symm := by
  intro x y
  simpa using (h (g.symm x) (g.symm y)).symm

theorem Iso.mul {g k} (hg : Iso d g) (hk : Iso d k) : Iso d (g.trans k) :=
  fun x y => (hk _ _).trans (hg x y)

namespace Bounds
variable (c : Bounds r d)
theorem ps (x y : Q) : c.p x y = c.p y x := by
  suffices h : ∀ u v, c.p u v ≤ c.p v u from le_antisymm (h x y) (h y x)
  intro u v
  obtain ⟨g,hg,e⟩ := c.low v u
  rw [e,d.symm]
  apply (c.p_le hg.inverse u v).trans
  rw [← hg, Equiv.apply_symm_apply]

theorem pt (x y z : Q) : c.p x z ≤ c.p x y + c.p y z := by
  obtain ⟨g,hg,e⟩ := c.low x y
  obtain ⟨k,hk,w⟩ := c.low y z
  rw [e,w,← hk (g x) y]
  exact (c.p_le (hg.mul hk) x z).trans (d.tri _ _ _)

theorem pd (x y : Q) : c.p x y ≤ d.d x y :=
  c.p_le (g := Equiv.refl Q) (fun _ _ => rfl) x y

theorem dq (x y : Q) : d.d x y ≤ c.q x y :=
  c.le_q (g := Equiv.refl Q) (fun _ _ => rfl) x y

theorem pn (x y : Q) : 0 ≤ c.p x y := by
  obtain ⟨_,_,e⟩ := c.low x y
  rw [e]
  exact d.nn _ _

theorem pq (x y : Q) : c.p x y ≤ c.q x y := (c.pd x y).trans (c.dq x y)

theorem spread (x y : Q) : c.q x y ≤ c.p x y + c.M := by
  obtain ⟨g,hg,e⟩ := c.low x y
  obtain ⟨k,hk,w⟩ := c.high x y
  have hm := c.mov (hg.inverse.mul hk) (g x)
  simp only [Equiv.trans_apply, Equiv.symm_apply_apply] at hm
  linarith [d.tri (k x) (g x) y]

theorem tpos : 0 < c.T := by
  obtain ⟨i,j,h,e⟩ := c.diam
  exact e ▸ r.pos h

theorem atLeast : c.T ≤ c.A := by
  obtain ⟨_,_,x,_⟩ := c.maxMov
  have w := c.width x x
  rw [max_eq_left (by linarith [c.pd x x,d.refl x,c.tpos] : c.p x x - c.T ≤ 0)] at w
  linarith [c.dq x x,d.refl x]

theorem range (x y : Q) {R : ℝ} (ha : c.A ≤ 2*R) :
    c.q x y + c.T ≤ 2*R + max 0 (c.p x y - c.T) :=
  (c.width x y).trans (add_le_add_left ha _)

end Bounds
end OrbitRadius
