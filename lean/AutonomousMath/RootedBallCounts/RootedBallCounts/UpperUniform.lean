import RootedBallCounts.UpperNumeric

/-! Eliminate the auxiliary parameters and enlarge the common constant. -/
namespace RootedBallCounts.Numeric
open Real
variable {n R s q d F Δ : ℕ} {L C : ℝ}

theorem from_count (a : Scale n R s q) (hd : d ≤ n) (hL : 0 ≤ L)
    (hC : constant L ≤ C)
    (count : ∀ (k m : ℕ) (r e : ℝ), 0 < r → r < 1 → 0 ≤ e → (1-r^s)*e = r^s →
      min ((1-r^2) * n * (1 + q*e) / r^2 + 2 * (n * L) / ((s+1 : ℕ) : ℝ))
        ((n : ℝ) * Δ) ≤ (k : ℝ) →
      2 * (n * L) / ((s+1 : ℕ) : ℝ) ≤ (m : ℝ) →
      F ≤ messages d q s n k m) :
    log (max 1 (F:ℝ)) ≤ C * ((n:ℝ)/R * log n +
      n * log (2*n/R) * min (Δ:ℝ) (exp (C * log (2*n/R) / R) - 1)) := by
  let r := exp (-3 * log (2*(q:ℝ)) / s)
  let e := r^s/(1-r^s)
  have rp : 0 < r := exp_pos _
  have rs : r < 1 := exp_lt_one_iff.mpr (div_neg_of_neg_of_pos
    (mul_neg_of_neg_of_pos (by norm_num) (log_pos (by linarith [a.qpos]))) a.spos)
  have sn : s ≠ 0 := Nat.ne_of_gt (Nat.cast_pos.mp a.spos)
  have den : 0 < 1-r^s := sub_pos.mpr (pow_lt_one₀ rp.le rs sn)
  have ep : 0 ≤ e := div_nonneg (pow_nonneg rp.le _) den.le
  have he : (1-r^s)*e = r^s := mul_div_cancel₀ _ den.ne'
  have base := count ⌈total n s q Δ L r e⌉₊ ⌈exceptional n s L⌉₊ r e rp rs ep he
    (by rw [Nat.cast_add, Nat.cast_one]; exact Nat.le_ceil _)
    (by rw [Nat.cast_add, Nat.cast_one]; exact Nat.le_ceil _)
  have bound := upper a hd hL (r := r) rfl he (Δ := Δ) base
  have hy : 0 ≤ log (2*((n:ℝ)/R)) := log_nonneg (by linarith [a.ratio])
  have hz : 0 ≤ log n := log_nonneg (by linarith [a.nlarge])
  have hp : 0 ≤ constant L := by unfold constant; positivity
  have hr : 0 ≤ rate n R Δ L := rate_nonneg a hL _
  rw [mul_div_assoc 2 (n:ℝ) (R:ℝ)]
  apply bound.trans
  have mono := exp_le_exp.mpr (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right hC hy) a.rpos.le)
  have nn := mul_nonneg (Nat.cast_nonneg (α := ℝ) n) hy
  have bb := mul_nonneg (div_nonneg (Nat.cast_nonneg (α := ℝ) n) a.rpos.le) hz
  exact mul_le_mul hC
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left (min_le_min le_rfl
      (sub_le_sub mono le_rfl)) nn))
    (add_nonneg bb (mul_nonneg nn hr)) (hp.trans hC)

end RootedBallCounts.Numeric
