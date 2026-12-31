import RootedBallCounts.UpperScale

/-! Bounds on the tail and the incidence rate for the geometric weights. -/
namespace RootedBallCounts.Numeric
open Real
variable {n R s q : ℕ} {r e L : ℝ}

noncomputable def constant (L : ℝ) := 10^12 + 10^8 * L

theorem tail_identity (a : Scale n R s q)
    (hr : r = exp (-3 * log (2*(q:ℝ)) / s)) :
    r^s = ((2 * (q:ℝ))^3)⁻¹ := by
  have hq := a.qpos
  rw [hr, ← exp_nat_mul]
  have h : (s:ℝ) * (-3 * log (2*(q:ℝ)) / s) = -((3:ℝ)*log (2*(q:ℝ))) := by
    have hs := a.spos
    field_simp
  rw [h, exp_neg, ← show (↑(3 : ℕ) : ℝ) = 3 by norm_num, exp_nat_mul, exp_log (by linarith)]

theorem tail_bounds (a : Scale n R s q)
    (hr : r = exp (-3 * log (2*(q:ℝ)) / s)) (he : (1-r^s)*e = r^s) :
    0 < r ∧ r < 1 ∧ 0 ≤ e ∧ (q : ℝ)*e ≤ 1 := by
  have hq := a.qpos
  have qpos : 0 < 2*(q:ℝ) := by linarith
  have small : r < 1 := by
    rw [hr, exp_lt_one_iff]
    exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by norm_num)
      (log_pos (by linarith))) a.spos
  have rp : 0 < r := by rw [hr]; exact exp_pos _
  have amp : (2:ℝ)*q ≤ (2*(q:ℝ))^3 :=
    le_self_pow₀ (by linarith) (by decide)
  rw [tail_identity a hr] at he
  have eq : ((2*(q:ℝ))^3 - 1)*e = 1 := by
    have hp : (2*(q:ℝ))^3 ≠ 0 := by positivity
    have t := congrArg (fun z => (2*(q:ℝ))^3 * z) he
    change (2*(q:ℝ))^3 * ((1-((2*(q:ℝ))^3)⁻¹)*e) = (2*(q:ℝ))^3 * ((2*(q:ℝ))^3)⁻¹ at t
    rw [← mul_assoc, mul_sub, mul_one, mul_inv_cancel₀ hp] at t
    exact t
  have ep : 0 ≤ e := nonneg_of_mul_nonneg_right (show 0 ≤ ((2*(q:ℝ))^3 - 1)*e by rw [eq]; norm_num) (by linarith)
  exact ⟨rp,small,ep,(mul_le_mul_of_nonneg_right (by linarith : (q:ℝ) ≤ (2*q:ℝ)^3-1) ep).trans eq.le⟩

theorem incidence_rate (a : Scale n R s q) (hL : 0 ≤ L)
    (hr : r = exp (-3 * log (2*(q:ℝ)) / s)) :
    (1-r^2)/r^2 ≤ exp (constant L * log (2*((n:ℝ)/R)) / R) - 1 := by
  have rp : 0 < r := by rw [hr]; exact exp_pos _
  rw [sub_div, div_self (pow_pos rp _).ne', one_div]
  refine sub_le_sub ?_ le_rfl
  have eq : (r^2)⁻¹ = exp (6 * log (2*(q:ℝ)) / s) := by
    rw [hr, ← exp_nat_mul, ← exp_neg]
    congr 1
    push_cast
    ring
  rw [eq, exp_le_exp, div_le_div_iff₀ a.spos a.rpos]
  have lt : 0 ≤ log (2*((n:ℝ)/R)) := log_nonneg (by linarith [a.ratio])
  have hx := mul_le_mul_of_nonneg_right a.log_slots a.rpos.le
  have hy := mul_le_mul_of_nonneg_left a.radius lt
  have hc := mul_nonneg hL (mul_nonneg lt a.spos.le)
  unfold constant
  linarith only [hx,hy,hc,mul_nonneg lt a.spos.le]

end RootedBallCounts.Numeric
