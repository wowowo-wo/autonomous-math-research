import Light.RadialBase
namespace Light
open Real

theorem scale_count {t : ℝ} (ht : 512 ≤ t) :
    ∃ n : ℕ, log t ≤ 30*n ∧ ∀ k : Fin n, 512*(4:ℝ)^k.val ≤ t := by
  have hl : 0 < log 4 := log_pos (by norm_num)
  have hu : 0 ≤ log (t/512)/log 4 := div_nonneg (log_nonneg (by linarith)) hl.le
  let m := ⌊log (t/512)/log 4⌋₊
  have h : log (t/512) = log t - 9*log 2 := by
    rw [log_div (by linarith) (by norm_num)]
    rw [show (512 : ℝ) = 2^9 by norm_num, log_pow]; norm_num
  refine ⟨m+1, ?_, fun k => ?_⟩
  · have h' : log (t/512) < (m+1:ℝ)*log 4 :=
      (div_lt_iff₀ hl).mp (Nat.lt_floor_add_one _)
    have hx := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (show (0:ℝ)<4 by norm_num))
      (show (0:ℝ) ≤ m+1 by positivity)
    push_cast
    linarith [log_le_sub_one_of_pos (show (0:ℝ)<2 by norm_num), Nat.cast_nonneg (α := ℝ) m]
  · have hk : (k.val:ℝ) ≤ m := by exact_mod_cast Nat.le_of_lt_succ k.isLt
    have hk' := (le_div_iff₀ hl).mp (hk.trans (Nat.floor_le hu))
    rw [← log_pow] at hk'
    have hpow := (log_le_log_iff (by positivity) (show 0 < t/512 by linarith)).mp hk'
    linarith

theorem scale_sep {a b : ℕ} (hab : a < b) {r : ℝ} (hr : 0 < r) :
    4*(8*r*4^a) ≤ 8*r*4^b := by
  have h := pow_le_pow_right₀ (show (1:ℝ) ≤ 4 by norm_num) (Nat.succ_le_of_lt hab)
  rw [pow_succ] at h
  linarith [mul_le_mul_of_nonneg_left h hr.le]

end Light
