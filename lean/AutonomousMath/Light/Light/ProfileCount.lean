import Light.RadialScale

namespace Light.Sharp
open Real

noncomputable def levels (m : ℕ) (s R h : ℝ) :=
  (Finset.range m).filter fun k =>
    s ≤ 2*2^k ∧ 2^k ≤ h+2*R ∧ h-2*R ≤ 2*2^k

theorem level_count (m : ℕ) {s R h : ℝ} (hs : 0 < s) (hr : s ≤ R) :
    ((levels m s R h).card:ℝ)+1 ≤ 20+2*log (R/s) := by
  have hp : 0 < R := hs.trans_le hr
  have hn : 0 ≤ log (R/s) := log_nonneg ((one_le_div hs).mpr hr)
  let T := levels m s R h
  by_cases ht : T.Nonempty
  · let a := T.min' ht
    let b := T.max' ht
    have ha := (Finset.mem_filter.mp (T.min'_mem ht)).2
    have hb := (Finset.mem_filter.mp (T.max'_mem ht)).2
    change s ≤ 2*2^a ∧ 2^a ≤ h+2*R ∧ h-2*R ≤ 2*2^a at ha
    change s ≤ 2*2^b ∧ 2^b ≤ h+2*R ∧ h-2*R ≤ 2*2^b at hb
    have hab : a ≤ b := T.min'_le _ (T.max'_mem ht)
    have hc : T.card ≤ b+1-a := by
      rw [← Nat.card_Icc]
      exact Finset.card_le_card fun i hi => Finset.mem_Icc.mpr
        ⟨T.min'_le i hi,T.le_max' i hi⟩
    have hc' : (T.card:ℝ) + a ≤ (b:ℝ) + 1 := by
      exact_mod_cast (show T.card + a ≤ b+1 by omega)
    have hpow : (2:ℝ)^b ≤ 10*(R/s)*2^a := by
      have h1 := (one_le_div hs).mpr hr
      have h2 := mul_le_mul_of_nonneg_left ha.1 (show 0 ≤ R/s by positivity)
      rw [div_mul_cancel₀ _ hs.ne'] at h2
      linarith [mul_le_mul_of_nonneg_right h1 (show 0 ≤ (2:ℝ)^a by positivity)]
    have hh := log_le_log (by positivity) hpow
    rw [log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity),
      log_pow,log_pow] at hh
    have h2 := log_le_sub_one_of_pos (show (0:ℝ)<(2:ℝ)⁻¹ by norm_num)
    rw [log_inv] at h2
    have h3 : (0:ℝ) ≤ (b:ℝ) - a := sub_nonneg.mpr (by exact_mod_cast hab)
    change (T.card:ℝ)+1 ≤ _
    linarith [log_le_sub_one_of_pos (show (0:ℝ)<10 by norm_num),
      mul_le_mul_of_nonneg_left h2 h3]
  · have he : T = ∅ := Finset.not_nonempty_iff_eq_empty.mp ht
    change (T.card:ℝ)+1 ≤ _
    rw [he,Finset.card_empty,Nat.cast_zero]
    linarith
end Light.Sharp
