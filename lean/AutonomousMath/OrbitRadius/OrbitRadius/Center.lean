import OrbitRadius.Core
import OrbitRadius.Lower

namespace OrbitRadius.Bounds

variable {B Q : Type} {r : Mat B} {d : Mat Q} (c : Bounds r d) {R : ℝ}

noncomputable def center (f : Mat (B × Q)) (ha : c.A ≤ 2*R) : Mat (B × Q) where
  d a b := min (c.core f a b) (c.limit R a b)
  refl a := by
    have h := (c.positive ha).le.trans (c.limit_lo ha a a).1
    unfold core
    rw [r.refl, f.refl, add_zero,max_eq_left ((c.pd a.2 a.2).trans_eq (d.refl _)),min_eq_left h]
  symm a b := by rw [c.core_symm f a b,c.limit_symm R a b]
  pos := by
    intro a b h
    exact lt_min ((f.pos h).trans_le (le_max_left _ _)) ((c.positive ha).trans_le (c.limit_lo ha a b).1)
  tri a b e := by
    rw [min_def (c.core f a b),min_def (c.core f b e)]
    split <;> split
    · exact (min_le_left _ _).trans (c.core_tri f _ _ _)
    · exact (min_le_right _ _).trans (c.mixed f R _ _ _)
    · rw [add_comm,c.limit_symm R a b,c.core_symm f b e,c.limit_symm R a e]
      exact (min_le_right _ _).trans (c.mixed f R _ _ _)
    exact (min_le_right _ _).trans (c.limit_tri ha _ _ _)

theorem preserve (f : Mat (B × Q)) (ha : c.A ≤ 2*R) {i j : B} {x y : Q}
    (hp : c.p x y = 0) (h : f.d (i,x) (j,y) ≤ r.d i j) :
    (c.center f ha).d (i,x) (j,y) ≤ r.d i j := by
  apply (min_le_left _ _).trans
  exact max_le h (by simp [hp])

theorem feasible {f : Mat (B × Q)} (hf : Realizes r d f) (ha : c.A ≤ 2*R) (hm : c.M ≤ R) :
    Realizes r d (c.center f ha) := by
  constructor
  · intro i x y
    simp only [center,core,hf.1 i x y,r.refl,add_zero,max_eq_left (c.pd x y),min_eq_left (c.limit_fiber ha hm i x y)]
  intro i j
  obtain ⟨g,hg,w⟩ := hf.2 i j
  refine ⟨g,hg,fun x => c.preserve f ha ?_ (w x)⟩
  exact le_antisymm ((c.p_le hg x (g x)).trans_eq (d.refl _)) (c.pn _ _)

theorem center_error (f : Mat (B × Q)) (ha : c.A ≤ 2*R) (hm : c.M ≤ R) :
    Error r d (c.center f ha) R := by
  rintro g hg ⟨i,x⟩ ⟨j,y⟩
  obtain ⟨lo,hi⟩ := c.env hg i j x y
  simp only [center,core,limit]
  constructor
  · exact (min_le_right _ _).trans ((min_le_left _ _).trans (by linarith))
  rw [← sub_le_iff_le_add]
  apply le_min
  · exact le_max_of_le_right (by linarith [c.spread x y])
  have w := c.range x y ha
  have h := c.rad i j
  have b : max 0 (c.p x y - c.T) ≤ max 0 (c.p x y - r.d i j) :=
    max_le_max le_rfl (sub_le_sub_left h _)
  apply le_min
  · linarith
  rcases le_total (c.p x y) c.T with k|k
  · rw [max_eq_left (sub_nonpos.mpr k)] at w
    exact le_max_of_le_left (by linarith [c.positive ha])
  rw [max_eq_right (sub_nonneg.mpr k)] at w
  have t : c.T ≤ R := by linarith [c.pq x y]
  exact le_max_of_le_right (by linarith)

end OrbitRadius.Bounds
