import Bic.TwinMetric

/-! # A one-sided comparison with the sup plane -/
noncomputable section
open Set
namespace Bic.Rank.Twin

variable {N s t : ℝ}

lemma height_bound (hN : 4 ≤ N) (t : ℝ) : height N t ≤ N^2 / 4 := by
  apply (div_le_iff₀ (pow_pos (pos hN) 4)).mpr
  linarith only [sq_nonneg (t - N^3/2)]

/-- On the active part of the quadratic term the two times differ by at most
twice the maximum height. Thus the added quadratic term costs at most `1/4`. -/
private lemma remainder (hN : 4 ≤ N) (hs : s ∈ Icc 0 (N^3)) (ht : t ∈ Icc 0 (N^3))
    (ha : |s - t| ≤ quad N s t) : (s - t)^2 / N^4 ≤ 1/4 := by
  have h₄ := pow_pos (pos hN) 4
  have hb : |s - t| ≤ N^3 := abs_le.mpr
    ⟨by linarith only [hs.1, ht.2], by linarith only [hs.2, ht.1]⟩
  have hc : (s - t)^2 / N^4 ≤ |s - t| / 2 := by
    apply (div_le_iff₀ h₄).mpr
    rw [← sq_abs, sq]
    have hh : |s - t| ≤ N^4/2 := by linarith only [hb, scale hN]
    exact (mul_le_mul_of_nonneg_left hh (abs_nonneg _)).trans_eq (by ring)
  have hd : |s - t| ≤ N^2 / 2 := by
    unfold quad at ha
    linarith only [ha, hc, height_bound hN t]
  apply (div_le_iff₀ h₄).mpr
  exact (sq_le_sq' (abs_le.mp hd).1 (abs_le.mp hd).2).trans_eq (by ring)

lemma cross_bounds (hN : 4 ≤ N) (hs : s ∈ Icc 0 (N^3)) (ht : t ∈ Icc 0 (N^3)) :
    max |s - t| (height N t) ≤ cross N s t ∧
      cross N s t ≤ max |s - t| (height N t) + 1/4 := by
  constructor
  · exact max_le_max_left _ (le_add_of_nonneg_right
      (div_nonneg (sq_nonneg _) (pow_pos (pos hN) _).le))
  · rcases le_total |s - t| (quad N s t) with ha | ha
    · rw [cross, max_eq_right ha]
      exact add_le_add (le_max_right _ _) (remainder hN hs ht ha)
    · rw [cross, max_eq_left ha]
      exact (le_max_left _ _).trans (le_add_of_nonneg_right (by norm_num))

variable {hN : 4 ≤ N}

def x (p : Space hN) : ℝ := p.time

def y (p : Space hN) : ℝ := if p.side then height N p.time else 0

/-- The horizontal and vertical coordinates never increase distances.
The loss is bounded independently of the length of the two arms. -/
theorem compare (p q : Space hN) :
    max |x p - x q| |y p - y q| ≤ dist p q ∧
      dist p q ≤ max |x p - x q| |y p - y q| + 1/4 := by
  rcases p with ⟨_|_, s, hs⟩ <;> rcases q with ⟨_|_, t, ht⟩ <;>
    simp only [dist_def, d, x, y, Bool.false_eq_true, ite_false, ite_true]
  · rw [sub_self, abs_zero, max_eq_left (abs_nonneg _)]
    exact ⟨le_rfl, le_add_of_nonneg_right (by norm_num)⟩
  · rw [zero_sub, abs_neg, abs_of_nonneg (height_nonneg hN ht)]
    exact cross_bounds hN hs ht
  · rw [sub_zero, abs_of_nonneg (height_nonneg hN hs), abs_sub_comm s t]
    exact cross_bounds hN ht hs
  · rw [max_eq_left (height_lip hN hs ht)]
    exact ⟨le_rfl, le_add_of_nonneg_right (by norm_num)⟩

end Bic.Rank.Twin
