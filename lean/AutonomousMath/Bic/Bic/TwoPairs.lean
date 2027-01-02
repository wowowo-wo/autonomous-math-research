import Bic.Matching

/-! # The six point argument with both orientations at the same radius -/
noncomputable section
namespace Bic.Rank

variable {X : Type*} [PseudoMetricSpace X] {δ r : ℝ}

def weight (x y a b : X) : ℝ :=
  (dist a b + dist a y - dist x b) / 2

lemma left_margin (x y a b : X)
    (ha : dist a x ≤ r) (hf : 8*r ≤ dist x y) (hr : 0 < r)
    (hg : 4*δ < dist a b + dist x y - dist a y - dist x b)
    (hd : 0 ≤ δ) : dist a x + δ < weight x y a b := by
  unfold weight
  linarith [dist_triangle_left x y a]

lemma right_margin (x y a b : X)
    (hb : dist b y ≤ r) (hf : 8*r ≤ dist x y) (hr : 0 < r)
    (hg : 4*δ < dist a b + dist x y - dist a y - dist x b)
    (hd : 0 ≤ δ) : dist b y + δ < weight y x b a := by
  apply left_margin y x b a hb _ hr _ hd
  · rwa [dist_comm]
  · rw [dist_comm b a, dist_comm y x, dist_comm b x, dist_comm y a]
    linarith

set_option maxHeartbeats 500000 in
theorem six_point (h : JL X 3 δ) (hd : 0 ≤ δ) (a x c b y d : X)
    (hr : 0 < r) (hf : 8*r ≤ dist x y)
    (ha : dist a x ≤ r) (hc : dist c x ≤ r)
    (hb : dist b y ≤ r) (hd' : dist d y ≤ r)
    (hL : ∀ z, 2*dist x z ≤ dist a z + dist c z)
    (hR : ∀ z, 2*dist z y ≤ dist z b + dist z d) :
    2*dist x y - dist a b - dist c d ≤ 16*δ := by
  by_contra! hbad
  have g₁ : 4*δ < dist a d + dist x y - dist a y - dist x d := by
    linarith only [hR a, hL d, hbad, hd]
  have g₂ : 4*δ < dist c b + dist x y - dist c y - dist x b := by
    linarith only [hR c, hL b, hbad, hd]
  have hxy : δ < dist x y / 2 := by
    linarith only [hbad, dist_nonneg (x := a) (y := b), dist_nonneg (x := c) (y := d), hd]
  refine forbid_pairs h hd (three x a c) (three y d b)
    (three (dist x y / 2) (weight x y a d) (weight x y c b))
    (three (dist x y / 2) (weight y x d a) (weight y x b c)) ?_ ?_
    (same_side (o := x) ?_) (same_side (o := y) ?_)
  · intro i
    fin_cases i <;> simp [three, weight, dist_comm d a, dist_comm b c,
      dist_comm d x, dist_comm b x, dist_comm y a, dist_comm y c] <;> ring

  · intro i j ne
    fin_cases i <;> fin_cases j <;>
      simp [three, weight, dist_comm d a, dist_comm b c, dist_comm d x,
        dist_comm b x, dist_comm y a, dist_comm y c] at ne ⊢
    all_goals linarith only [g₁, g₂, hbad, hd, hL d, hL b, hL y, hR x, hR a, hR c]
  · intro i
    fin_cases i
    · simpa [three] using hxy
    · exact left_margin x y a d ha hf hr g₁ hd
    · exact left_margin x y c b hc hf hr g₂ hd
  · intro i
    fin_cases i
    · simpa [three] using hxy
    · exact right_margin x y a d hd' hf hr g₁ hd
    · exact right_margin x y c b hb hf hr g₂ hd

end Bic.Rank
