import OrbitRadius.Nearest

namespace OrbitRadius

variable {B Q : Type} {r : Mat B} {d : Mat Q}

def Exact (r : Mat B) (d : Mat Q) (g : Mat (B × Q)) : Prop :=
  Realizes r d g ∧ ∀ i j x y, r.d i j ≤ g.d (i,x) (j,y)

namespace Bounds

variable (c : Bounds r d) {R : ℝ} {f : Mat (B × Q)}

theorem exact_lower (hf : Exact r d f) (he : Error r d f R) : c.T ≤ R := by
  obtain ⟨i,j,ne,ht⟩ := c.diam
  obtain ⟨x,_,_⟩ := c.maxWidth
  by_contra! hr
  have hs : 0 < (c.T - R) / 2 := by linarith
  have hl : c.p x x ≤ (c.T - R) / 2 + r.d i j := by
    linarith [c.pd x x,d.refl x,r.nn i j]
  obtain ⟨g,hg,hp⟩ := c.floor i j ne x x _ hs hl
  linarith [hf.2 i j x x, (he g hg (i,x) (j,x)).1]

theorem exact_center (hf : Realizes r d f) (ha : c.A ≤ 2*R) (hm : c.M ≤ R)
    (ht : c.T ≤ R) : Exact r d (c.center f ha) := by
  refine ⟨c.feasible hf ha hm,?_⟩
  intro i j x y
  apply le_trans _ (c.image ha f (i,x) (j,y)).1
  exact le_min (le_add_of_nonneg_left (c.pn x y))
    (((c.rad i j).trans ht).trans (c.limit_lo ha (i,x) (j,y)).1)

theorem exact_radius (hf : Realizes r d f) :
    (∃ g, Exact r d g ∧ Keeps r d f g ∧ Error r d g R) ↔
      c.A ≤ 2*R ∧ c.M ≤ R ∧ c.T ≤ R := by
  constructor
  · rintro ⟨g,hg,_,he⟩
    exact ⟨c.half he,c.movement hg.1 he,c.exact_lower hg he⟩
  rintro ⟨ha,hm,ht⟩
  exact ⟨c.center f ha,c.exact_center hf ha hm ht,c.keeps_center ha f,c.center_error f ha hm⟩

end Bounds
end OrbitRadius
