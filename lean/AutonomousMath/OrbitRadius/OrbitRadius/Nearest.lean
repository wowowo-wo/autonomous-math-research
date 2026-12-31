import OrbitRadius.Projection

namespace OrbitRadius.Bounds

variable {B Q : Type} {r : Mat B} {d : Mat Q} (c : Bounds r d) {R : ℝ}

theorem scalar_nearest {x y p q : ℝ} (hl : min p q ≤ y) (hu : y ≤ q) :
    |x - min (max x p) q| ≤ |x-y| := by
  rcases le_total q x with h|h
  · rw [min_eq_right (h.trans (le_max_left _ _)),abs_of_nonneg (sub_nonneg.mpr h)]
    exact (sub_le_sub_left hu _).trans (le_abs_self _)
  rcases le_total x p with k|k
  · rw [max_eq_right k, abs_of_nonpos (sub_nonpos.mpr (le_min k h))]
    linarith [neg_le_abs (x-y)]
  rw [max_eq_left k,min_eq_left h,sub_self,abs_zero]
  exact abs_nonneg _

theorem nearest (ha : c.A ≤ 2*R) (f : Mat (B × Q)) {g : Mat (B × Q)} (h : c.Fixed R g)
    (a b : B × Q) :
    |f.d a b - (c.center f ha).d a b| ≤ |f.d a b - g.d a b| :=
  scalar_nearest (h a b).1 (h a b).2

theorem keeps_center (ha : c.A ≤ 2*R) (f : Mat (B × Q)) : Keeps r d f (c.center f ha) := by
  intro i j k hk x
  apply c.preserve f ha
  exact le_antisymm ((c.p_le hk x (k x)).trans_eq (d.refl _)) (c.pn _ _)

theorem normalized (ha : c.A ≤ 2*R) (f : Mat (B × Q)) (i j : B) (x y : Q)
    (h : c.p x y = 0) :
    (c.center f ha).d (i,x) (j,y) = min (max (f.d (i,x) (j,y)) (r.d i j)) R := by
  have hr := c.positive ha
  simp only [center,core,limit,h,zero_add,max_eq_left (by linarith [r.nn i j] : (0:ℝ) - r.d i j ≤ 0),
    add_zero,min_eq_left (le_max_of_le_left (show R ≤ 2*R by linarith))]

end OrbitRadius.Bounds
