import Recover.Game
import Mathlib.Analysis.Real.Sqrt

/-! # Budgets for two nested sequences of trials -/
namespace Recover
namespace Restart
open Real
noncomputable section

def stage (R z : ℝ) := 65536 * (4 * max R z - z)

theorem large {R z : ℝ} (h : 0 ≤ z) : 65536*z ≤ stage R z := by
  unfold stage
  linarith [le_max_right R z]

theorem small {R z : ℝ} (hr : 0 ≤ R) (hz : 0 ≤ z) :
    stage R z ≤ 262144*(R + z) := by
  unfold stage
  rcases le_total R z with a|a
  · rw [max_eq_right a]; linarith
  rw [max_eq_left a]; linarith

theorem stage_step {j D a : ℝ} (hj : 0 < j) (hd : 0 < D) (ha : 0 ≤ a) :
    65536*(j*D) + min (stage (√(j*a)) (j*(2*D)))
      (512*(j*D + a/D) * stage (√(j*a)) (j*(2*D)) / (65536*(j*D))) ≤
      stage (√(j*a)) (j*D) := by
  let R := √(j*a)
  let z := j*D
  have zp : 0 < z := by unfold z; positivity
  rw [show j*(2*D) = 2*z by unfold z; ring]
  change 65536*z + min (stage R (2*z))
    (512*(z+a/D)*stage R (2*z) / (65536*z)) ≤ stage R z
  by_cases h : 2*z ≤ R
  · apply le_trans (add_le_add_right (min_le_left _ _) _)
    unfold stage
    rw [max_eq_left h, max_eq_left (show z ≤ R by linarith)]
    linarith
  have a' : a/D ≤ 4*z := by
    have sq : R^2 = j*a := Real.sq_sqrt (by positivity)
    have nn : 0 ≤ R := sqrt_nonneg _
    have g : j*a ≤ (2*z)^2 := by nlinarith
    apply (div_le_iff₀ hd).mpr
    apply le_of_mul_le_mul_left _ hj
    convert g using 1
    unfold z
    ring
  apply le_trans (add_le_add_right (min_le_right _ _) _)
  have h2 : 512*(z+a/D)*stage R (2*z) / (65536*z) ≤ 32768*z := by
    apply (div_le_iff₀ (by positivity : 0 < 65536*z)).mpr
    unfold stage
    rw [max_eq_right (le_of_not_ge h)]
    nlinarith [mul_le_mul_of_nonneg_right a' zp.le]
  unfold stage
  unfold stage at h2
  linarith [le_max_right R z]

def start (j a L : ℝ) := √(j*a) + j*L

def cost (k j a L : ℝ) := 1048576 * (4 * max (2*start k a L) (start j a L) - start j a L)

theorem start_mono {j k a L : ℝ} (ha : 0 ≤ a) (hl : 0 ≤ L) (h : j ≤ k) :
    start j a L ≤ start k a L := by unfold start; gcongr

theorem cost_large {k j a L : ℝ} (hj : 0 ≤ j) (hl : 0 ≤ L) :
    1048576 * start j a L ≤ cost k j a L := by
  have n : 0 ≤ start j a L := by unfold start; positivity
  unfold cost
  linarith [le_max_right (2*start k a L) (start j a L)]

theorem cost_step {k j a L : ℝ} (hj : 0 ≤ j) (ha : 0 ≤ a) (hl : 0 ≤ L) (h : j < k) :
    cost k (2*j) a L + stage (√(j*a)) (j*L) ≤ cost k j a L := by
  have nj : 0 ≤ start j a L := by unfold start; positivity
  have jk := start_mono ha hl h.le
  have ub : start (2*j) a L ≤ 2*start j a L := by
    unfold start
    rw [mul_assoc 2, Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2)]
    have hh : √2 ≤ 2 := by nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
    nlinarith [mul_le_mul_of_nonneg_right hh (Real.sqrt_nonneg (j*a))]
  have lb : 5*start j a L ≤ 4*start (2*j) a L := by
    unfold start
    rw [mul_assoc 2, Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2)]
    have hh : 5 ≤ 4*√2 := by
      nlinarith [Real.sqrt_nonneg 2, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
    nlinarith [mul_le_mul_of_nonneg_right hh (Real.sqrt_nonneg (j*a))]
  have hh : stage (√(j*a)) (j*L) ≤ 262144 * start j a L :=
    small (sqrt_nonneg _) (by positivity)
  unfold cost
  rw [max_eq_left (show start j a L ≤ 2*start k a L by linarith),
    max_eq_left (show start (2*j) a L ≤ 2*start k a L by linarith)]
  linarith

end
end Restart
end Recover
