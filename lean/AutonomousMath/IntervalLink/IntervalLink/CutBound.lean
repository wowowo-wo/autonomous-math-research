import IntervalLink.CutBalanced

/-! # Explicit edge bound above stretch two -/

namespace IntervalLink

namespace Cut

open Real

private theorem half_log_two : 1 / 2 ≤ log 2 := by
  have h := log_le_sub_one_of_pos (show 0 < (2 : ℝ)⁻¹ by norm_num)
  rw [log_inv] at h
  linarith

theorem depth_le (n : ℕ) : (depth n : ℝ) ≤ 4 * log n := by
  by_cases hn : n < 2
  · have hn' : n = 0 ∨ n = 1 := by omega
    rcases hn' with rfl | rfl <;> simp [depth]
  have h := log_le_log (show (0 : ℝ) < 2 by norm_num)
    (show (2 : ℝ) ≤ n by exact_mod_cast (not_lt.mp hn))
  have hpos : 0 < log 2 := by linarith [half_log_two]
  have hquot : log n / log 2 ≤ 2 * log n := by
    apply (div_le_iff₀ hpos).mpr
    linarith only [mul_le_mul_of_nonneg_left half_log_two (hpos.le.trans h)]
  unfold depth
  linarith [Nat.ceil_lt_add_one (div_nonneg (hpos.le.trans h) hpos.le), half_log_two]

private theorem lower_log {δ : ℝ} (hδ : 0 < δ) (h1 : δ ≤ 1) :
    δ / 9 ≤ log (1 + δ / 8) := by
  have hp : 0 < 1 + δ / 8 := by linarith
  have h := log_le_sub_one_of_pos (inv_pos.mpr hp)
  rw [log_inv] at h
  have hbound : (1 + δ / 8)⁻¹ ≤ 1 - δ / 9 := by
    apply (inv_le_iff_one_le_mul₀ hp).mpr
    linarith only [mul_le_mul_of_nonneg_left h1 hδ.le]
  linarith

private theorem upper_log {δ : ℝ} (hδ : 0 < δ) (h1 : δ ≤ 1) :
    log (60 / (δ / 8)) ≤ 9 * log (2 / δ) := by
  have h := log_le_log (show (0 : ℝ) < 60 * 8 by norm_num)
    (show (60 : ℝ) * 8 ≤ 2 ^ 9 by norm_num)
  rw [log_pow] at h
  have hsmall := log_le_log hδ h1
  rw [log_one] at hsmall
  rw [div_div_eq_mul_div, log_div (by norm_num) hδ.ne', log_div (by norm_num) hδ.ne']
  norm_num at h ⊢
  linarith

theorem window_le {δ : ℝ} (hδ : 0 < δ) (h1 : δ ≤ 1) :
    1 + 6 * (window (δ / 8) : ℝ) ≤ 500 * (log (2 / δ) / δ) := by
  have hp := lower_log hδ h1
  have he : 0 < log (1 + δ / 8) := by linarith
  have hg : 1 / 2 ≤ log (2 / δ) :=
    half_log_two.trans (log_le_log (by norm_num) ((le_div_iff₀ hδ).mpr (by linarith)))
  have hlo : 1 / 2 ≤ log (2 / δ) / δ := (le_div_iff₀ hδ).mpr (by linarith)
  have hnn : 0 ≤ log (60 / (δ / 8)) :=
    log_nonneg ((one_le_div (by linarith)).mpr (by linarith))
  have hquot : log (60 / (δ / 8)) / log (1 + δ / 8) ≤ 81 * (log (2 / δ) / δ) := by
    apply (div_le_iff₀ he).mpr
    have hmul := mul_le_mul_of_nonneg_left hp
      (show 0 ≤ log (2 / δ) / δ by linarith)
    linarith only [hmul, div_mul_cancel₀ (log (2 / δ)) hδ.ne', upper_log hδ h1]
  unfold window
  linarith only [hlo, hquot, Nat.ceil_lt_add_one (div_nonneg hnn he.le)]

end Cut

/-- At stretch `2+δ`, an ordered metric has a graph serving every interval
with at most `2000 log(2/δ) / δ` times `n log n` edges. -/
theorem large_stretch {V : Type*} [Fintype V] [LinearOrder V] (d : V → V → ℝ)
    (hd : Metric d) (δ : ℝ) (hδ : 0 < δ) (h1 : δ ≤ 1) :
    ∃ E : Finset (V × V), Serves d E (2 + δ) ∧
      (E.card : ℝ) ≤ 2000 * (Real.log (2 / δ) / δ) * Fintype.card V *
        Real.log (Fintype.card V) := by
  obtain ⟨E, he, hc⟩ := Cut.balanced hd (show 0 < δ / 8 by linarith) (by linarith)
  rw [show 8 * (δ / 8) = δ by ring] at he
  refine ⟨E, he, ?_⟩
  have h := Nat.cast_le (α := ℝ) |>.mpr hc
  push_cast at h
  have hw := Cut.window_le hδ h1
  have hn := Nat.cast_nonneg (α := ℝ) (Fintype.card V)
  have hp : 0 ≤ 500 * (Real.log (2 / δ) / δ) := le_trans
    (add_nonneg zero_le_one (mul_nonneg (by norm_num) (Nat.cast_nonneg _))) hw
  apply h.trans
  apply le_trans (mul_le_mul (mul_le_mul_of_nonneg_right hw hn)
    (Cut.depth_le (Fintype.card V)) (Nat.cast_nonneg _) (mul_nonneg hp hn))
  exact le_of_eq (by ring)

end IntervalLink
