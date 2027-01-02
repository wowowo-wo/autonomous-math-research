import Bic.Sector

/-! # A positive second variation on the curved part of the norm -/
noncomputable section
namespace Bic.Sector
set_option maxHeartbeats 1200000

theorem det_bound {a b r s z g : ℝ} (_ha : 0 ≤ a) (hb : 0 ≤ b)
    (hr : 0 ≤ r) (_hs : 0 ≤ s) (ha' : 100*(a*r) ≤ 1) (hb' : 100*(b*s) ≤ 1)
    (he : z = a*r^2-b*s^2) (hz : 0 < z)
    (hg : g^2 = (r-s)^2/4 + z^2) (hact : |r-s| < g) :
    8*z*g^2*a*b < (a-b)*z^2 ∧ 0 < a := by
  have d0 := abs_nonneg (r-s)
  have hd : (r-s)^2 < g^2 := by nlinarith [sq_abs (r-s)]
  have hz' : 100*z ≤ r := by
    nlinarith [mul_le_mul_of_nonneg_right ha' hr,mul_nonneg hb (sq_nonneg s)]
  have hr' : 0 < r := by linarith
  have hc : |r-s| < 2*z := by nlinarith [sq_abs (r-s)]
  have hd1 := le_abs_self (r-s)
  have hd2 := neg_le_abs (r-s)
  have hs' : 0 < s := by linarith
  have br : b*r ≤ 2/100 := by
    linarith [mul_le_mul_of_nonneg_left (show r ≤ 2*s by linarith) hb]
  have bh : (a-b)*r^2 ≥ z/2 := by
    have heq : (a-b)*r^2 = z-(b*r+b*s)*(r-s) := by rw [he]; ring
    have he' := mul_le_mul_of_nonneg_left (show r-s ≤ 2*z by linarith)
      (show 0 ≤ b*r+b*s by positivity)
    have he'' := mul_le_mul_of_nonneg_right (show b*r+b*s ≤ 3/100 by linarith)
      (show 0 ≤ 2*z by positivity)
    linarith
  have hap : 0 < a := by
    by_contra! hn
    nlinarith [mul_nonneg hb (sq_nonneg s),mul_nonpos_of_nonpos_of_nonneg hn (sq_nonneg r)]
  refine ⟨?_,hap⟩
  have hf : g^2 ≤ 2*z^2 := by nlinarith
  have hab : a*b*r^2 ≤ 2/10000 := by
    have t := mul_le_mul (show a*r ≤ 1/100 by linarith) br (by positivity) (by norm_num)
    linarith
  have t := mul_le_mul hf hab (by positivity) (by positivity)
  have t' := mul_le_mul_of_nonneg_left t hz.le
  have t'' := mul_le_mul_of_nonneg_right bh (sq_nonneg z)
  apply lt_of_mul_lt_mul_right _ (sq_nonneg r)
  linarith [show 0 < z^3 by positivity]

theorem pos_matrix {a b u v w : ℝ} (ha : 0 < a) (hw : 0 < w)
    (hd : w*a*b < a*v^2-b*u^2) (p q : ℝ) (hne : p ≠ 0 ∨ q ≠ 0) :
    0 < (u*p-v*q)^2 + w*(a*p^2-b*q^2) := by
  have H : 0 < u^2+w*a := by positivity
  rcases eq_or_ne q 0 with hq|hq
  · subst q
    have hp := hne.resolve_right (by simp)
    simp only [mul_zero,sub_zero,zero_pow (by decide : 2 ≠ 0)]
    positivity
  apply pos_of_mul_pos_right _ H.le
  have ht := mul_pos (mul_pos hw (sub_pos.mpr hd)) (sq_pos_of_ne_zero hq)
  nlinarith only [ht,sq_nonneg ((u^2+w*a)*p-u*v*q)]
end Bic.Sector
