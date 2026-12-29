import LevelTrees.Ratio
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! # Asymptotic number of bands -/

namespace LevelTrees
open Filter Real
open scoped Topology
noncomputable section

/-- The increment of the logarithm of the self-power is bounded by
the new index. -/
private theorem increment {p q : ℝ} (hq : 0 < q) (hp : p = q + 1) :
    p*log p ≤ q*log q + p := by
  have h : 0 < p := by linarith
  have g := log_le_sub_one_of_pos (div_pos h hq)
  rw [log_div h.ne' hq.ne'] at g
  have a := mul_le_mul_of_nonneg_left g hq.le
  rw [mul_sub q (p/q),mul_div_cancel₀ _ hq.ne',mul_one] at a
  have b := log_le_sub_one_of_pos h
  rw [hp] at *
  linarith only [a,b]

private theorem logs {n : ℕ} (hn : 257 ≤ n) :
    (rounds n:ℝ) ≤ log n ∧
    (rounds n:ℝ)*log (rounds n) ≤ log n + rounds n ∧
    log n ≤ (rounds n:ℝ)*log (rounds n) := by
  have h := rounds_cover n
  have hp : 5 ≤ rounds n := by
    by_contra! small
    have h1 := h.trans (Nat.pow_le_pow_left (show rounds n ≤ 4 by omega) _)
    have h2 := h1.trans (Nat.pow_le_pow_right (by decide : 0 < 4) (show rounds n ≤ 4 by omega))
    omega
  let q := rounds n - 1
  have sq : 4 ≤ q := by unfold q; omega
  have q4 : (4 : ℝ) ≤ q := by exact_mod_cast sq
  have q0 : (0 : ℝ) < q := by linarith
  have pq : (rounds n:ℝ) = (q:ℝ)+1 := by
    exact_mod_cast (show rounds n = q+1 by unfold q; omega)
  have lo : q^q < n := by
    by_contra! bad
    have := rounds_le (show 2 ≤ q by omega) bad
    unfold q at this
    omega
  have hi := log_le_log (show (0:ℝ) < n by exact_mod_cast (show 0 < n by omega))
    (show (n:ℝ) ≤ (rounds n:ℝ)^rounds n by exact_mod_cast h)
  have l := log_le_log (pow_pos q0 q) (show (q:ℝ)^q ≤ n by exact_mod_cast lo.le)
  rw [log_pow] at hi l
  refine ⟨?_,(increment q0 pq).trans (add_le_add l le_rfl),hi⟩
  have a := log_le_log (by norm_num : (0:ℝ) < 2^2)
    (show (2:ℝ)^2 ≤ q by norm_num; exact sq)
  rw [log_pow,Nat.cast_ofNat] at a
  have g : (5:ℝ)/4 ≤ log q := by linarith only [a,log_two_gt_d9]
  linarith only [l,pq,q4,mul_le_mul_of_nonneg_left g q0.le]

/-- An explicit relative bound useful before taking the limit. -/
theorem rounds_log_bounds {n : ℕ} (hn : 257 ≤ n) :
    let a := log (n:ℝ)
    let b := log a
    1 - log b/b - b⁻¹ ≤ (a/b)/(rounds n:ℝ) ∧ (a/b)/(rounds n:ℝ) ≤ 1 := by
  obtain ⟨lower,inc,upper⟩ := logs hn
  let p : ℝ := rounds n
  let a := log (n:ℝ)
  let b := log a
  have p1 : 1 < p := by
    unfold p
    exact_mod_cast (show 1 < rounds n from rounds_ge _)
  have p0 := zero_lt_one.trans p1
  have a1 : 1 < a := p1.trans_le lower
  have a0 := zero_lt_one.trans a1
  have b0 : 0 < b := log_pos a1
  have pa : log p ≤ b := log_le_log p0 lower
  have u : a ≤ p*b := upper.trans (mul_le_mul_of_nonneg_left pa p0.le)
  have ub : b ≤ log p + log b := by
    rw [← log_mul p0.ne' b0.ne']
    exact log_le_log a0 u
  have low : p*b - p*log b - p ≤ a := by
    have i : p * log p ≤ a + p := inc
    linarith only [i,mul_le_mul_of_nonneg_left ub p0.le]
  change 1 - log b/b - b⁻¹ ≤ (a/b)/p ∧ (a/b)/p ≤ 1
  constructor
  · field_simp
    linarith only [low]
  rw [div_le_one p0]
  exact (div_le_iff₀ b0).mpr u

theorem rounds_asymptotic :
    Tendsto (fun n : ℕ => (rounds n:ℝ) / (log (n:ℝ) / log (log (n:ℝ)))) atTop (𝓝 1) := by
  let b := fun n : ℕ => log (log (n:ℝ))
  have big : Tendsto b atTop atTop :=
    tendsto_log_atTop.comp (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  have small : Tendsto (fun n => log (b n) / b n) atTop (𝓝 0) :=
    isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp big
  have tiny : Tendsto (fun n => (b n)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp big
  have low : Tendsto (fun n => 1 - log (b n)/b n - (b n)⁻¹) atTop (𝓝 1) := by
    simpa only [sub_zero] using (tendsto_const_nhds (x := (1:ℝ))).sub small |>.sub tiny
  have mid : Tendsto (fun n : ℕ => (log (n:ℝ) / b n)/(rounds n:ℝ)) atTop (𝓝 1) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' low tendsto_const_nhds ?_ ?_
    · exact (eventually_ge_atTop 257).mono fun _ hn => (rounds_log_bounds hn).1
    exact (eventually_ge_atTop 257).mono fun _ hn => (rounds_log_bounds hn).2
  simpa only [inv_div,inv_one,b] using mid.inv₀ one_ne_zero

/-- In particular the two upper bounds, with coefficients 2p+1 and
2p+3, both have limiting leading coefficient two. -/
theorem rounds_linear (u v : ℝ) :
    Tendsto (fun n : ℕ => (u*(rounds n:ℝ) + v) / (log (n:ℝ) / log (log (n:ℝ))))
      atTop (𝓝 u) := by
  have big : Tendsto (fun n : ℕ => log (n:ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have small : Tendsto (fun n : ℕ => log (log (n:ℝ)) / log (n:ℝ)) atTop (𝓝 0) :=
    isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp big
  have t := (tendsto_const_nhds (x := u) |>.mul rounds_asymptotic).add
    (tendsto_const_nhds (x := v) |>.mul small)
  simpa only [mul_one,mul_zero,add_zero,add_mul,add_div,div_div_eq_mul_div,← mul_div_assoc,mul_assoc] using t

end
end LevelTrees
