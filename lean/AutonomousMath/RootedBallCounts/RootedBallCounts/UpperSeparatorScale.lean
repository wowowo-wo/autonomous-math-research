import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! A potential for separators of order at most H times the square root. -/
namespace RootedBallCounts.Glue
noncomputable section
open Real

def root (x : ℝ) := √(√x)
def pot (x : ℝ) := x - (root x)^3

variable {n u v k H C : ℝ}

theorem root_nonneg (n : ℝ) : 0 ≤ root n := sqrt_nonneg _

theorem root_four (hn : 0 ≤ n) : root n ^ 4 = n := by
  unfold root
  rw [show 4 = 2*2 by rfl, pow_mul, sq_sqrt (sqrt_nonneg _), sq_sqrt hn]

theorem root_two (n : ℝ) : root n ^ 2 = √n := sq_sqrt (sqrt_nonneg _)

theorem root_low (hn : 2 ≤ n) : (11:ℝ)/10 ≤ root n := by
  apply le_of_pow_le_pow_left₀ (n := 4) (by decide) (root_nonneg n)
  rw [root_four (by linarith)]
  linarith

theorem base (hn : 2 ≤ n) : n ≤ 11 * pot n := by
  have h := mul_le_mul_of_nonneg_right (root_low hn) (pow_nonneg (root_nonneg n) 3)
  unfold pot
  linarith only [h,root_four (by linarith : 0 ≤ n)]

theorem smaller (hn : 2 ≤ n) (hu : 0 ≤ u) (small : 4*u ≤ 3*n) :
    21/20 * u * root n ^ 3 ≤ n * root u ^ 3 := by
  have np : 0 ≤ n := by linarith
  have a : (21/20:ℝ)^4 * u ≤ n := by linarith
  have pre := mul_le_mul_of_nonneg_right a (mul_nonneg (pow_nonneg hu 3) (pow_nonneg np 3))
  apply le_of_pow_le_pow_left₀ (n := 4) (by decide)
    (mul_nonneg np (pow_nonneg (root_nonneg u) _))
  rw [mul_pow,mul_pow,mul_pow,← pow_mul,← pow_mul,
    show 3*4 = 4*3 by rfl,pow_mul (root n),pow_mul (root u),root_four np,root_four hu]
  linarith only [pre]

theorem root_cost (hn : 2 ≤ n) : log (n+1) ≤ 5 * root n := by
  have np : 0 < n := by linarith
  have rp : 0 < root n := by linarith [root_low hn]
  have h := log_le_log (by positivity : 0 < n+1) (show n+1 ≤ 2*n by linarith)
  rw [log_mul (by norm_num) np.ne'] at h
  have eq := log_pow (root n) 4
  rw [root_four np.le] at eq
  push_cast at eq
  linarith [log_le_sub_one_of_pos rp,log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]

/-- The overlap and both child sizes may vary. -/
theorem step_budget (hn : 2 ≤ n) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (su : 4*u ≤ 3*n) (sv : 4*v ≤ 3*n) (lo : n ≤ u+v) (hi : u+v ≤ n+k)
    (hk : 0 ≤ k) (hK : k ≤ H * √n) (hH : 0 ≤ H) (big : (40*H)^4 ≤ n)
    (hc : 400*(1+H) ≤ C) :
    (2+2*k)*log (n+1) + C * pot u + C * pot v ≤ C * pot n := by
  have np : 0 < n := by linarith
  have rp := root_nonneg n
  have cp : 0 ≤ C := by linarith
  have h₁ : 21/20 * root n ^ 3 ≤ root u ^ 3 + root v ^ 3 := by
    apply le_of_mul_le_mul_left _ np
    have ht := mul_le_mul_of_nonneg_right lo (pow_nonneg rp 3)
    linarith only [smaller hn hu su, smaller hn hv sv,ht]
  have hh : 40*H ≤ root n :=
    le_of_pow_le_pow_left₀ (n := 4) (by decide) rp (big.trans_eq (root_four np.le).symm)
  rw [← root_two] at hK
  have h₂ : 40*k ≤ root n^3 := by
    linarith only [mul_le_mul_of_nonneg_right hh (sq_nonneg (root n)),hK]
  have gap : root n ^ 3 / 40 + pot u + pot v ≤ pot n := by
    unfold pot
    linarith only [hi,h₁,h₂]
  have rc : root n ≤ root n^3 := le_self_pow₀ (by linarith [root_low hn]) (by decide)
  have pay := mul_le_mul_of_nonneg_left (root_cost hn) (show 0 ≤ 2+2*k by linarith only [hk])
  have cost : (2+2*k)*log (n+1) ≤ C*(root n^3/40) := by
    linarith only [pay,rc,mul_le_mul_of_nonneg_right hK rp,
      mul_le_mul_of_nonneg_right hc (pow_nonneg rp 3)]
  linarith only [cost,mul_le_mul_of_nonneg_left gap cp]

end
end RootedBallCounts.Glue
