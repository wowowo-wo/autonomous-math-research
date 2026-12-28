import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Logarithmic size of the product construction

The single-factor grid bound only contributes a polynomial in k after
taking logarithms. We use explicit constants throughout.
-/

namespace FlowSize

/-- A universal constant. No optimization of its value is intended. -/
def C : ℝ := 34560 * 2 * 300

/-- Real upper bound for the size of one rounded space. -/
noncomputable def realBudget (k : ℕ) (η : ℝ) : ℝ :=
  k + k * (k * ((1024 / η + 1) * (2 * (128 * k / η ^ 2 + 2) + 1) ^ k))

variable {k n : ℕ} {ε : ℝ}

private theorem add_one_power {B x y : ℝ} {r : ℕ}
    (hB : 2 ≤ B) (hr : r ≠ 0) (hx : x ≤ B ^ r) (hy : y ≤ B) :
    x + y ≤ B ^ (r + 1) := by
  have h : 1 ≤ B := by linarith
  calc
    _ ≤ B ^ r + B ^ r := add_le_add hx (hy.trans (le_self_pow₀ h hr))
    _ = 2 * B ^ r := (two_mul _).symm
    _ ≤ B * B ^ r := mul_le_mul_of_nonneg_right hB (by positivity)
    _ = _ := (pow_succ' _ _).symm

/-- Dominate each numerical parameter and the reciprocal scale by a
common power of 2/ε. -/
private theorem parameters (hk : 2 ≤ k) (hε : 0 < ε) (h1 : ε ≤ 1) :
    let B := (2 / ε) ^ (10 * k)
    1024 ≤ B ∧ (k : ℝ) ≤ B ∧ 1 / (ε / 3) ≤ B := by
  have hx : 2 ≤ 2 / ε := (le_div_iff₀ hε).mpr (by linarith)
  have hy : 1 ≤ 2 / ε := by linarith
  have hh (m : ℕ) (hm : m ≤ 10 * k) : (2 : ℝ) ^ m ≤ (2 / ε) ^ (10 * k) :=
    (pow_le_pow_left₀ (by norm_num) hx m).trans (pow_le_pow_right₀ hy hm)
  refine ⟨?_, ?_, ?_⟩
  · have h := hh 10 (by omega)
    norm_num at h
    exact h
  · have ht : (k : ℝ) ≤ 2 ^ k := by
      exact_mod_cast (Nat.lt_two_pow_self (n := k)).le
    exact ht.trans (hh k (by omega))
  · rw [one_div_div]
    calc
      3 / ε ≤ 4 / ε := div_le_div_of_nonneg_right (by norm_num) hε.le
      _ = 2 * (2 / ε) := by rw [← mul_div_assoc]; norm_num
      _ ≤ (2 / ε) ^ 2 := by rw [sq]; gcongr
      _ ≤ _ := pow_le_pow_right₀ hy (by omega)

/-- Explicit polynomial envelope for the grid bound before taking logs. -/
theorem grid_bound (hk : 2 ≤ k) (hε : 0 < ε) (h1 : ε ≤ 1) :
    ((k : ℝ) + 1) * realBudget k (ε / 3) ≤ (2 / ε) ^ (150 * k ^ 2) := by
  let B := (2 / ε) ^ (10 * k)
  obtain ⟨hc, hkb, hi⟩ := parameters hk hε h1
  change 1024 ≤ B at hc
  change (k : ℝ) ≤ B at hkb
  change 1 / (ε / 3) ≤ B at hi
  have hb : 2 ≤ B := by linarith
  have ha : 1 ≤ B := by linarith
  have h128 : 128 ≤ B := by linarith
  have hg : 2 * (128 * (k : ℝ) / (ε / 3) ^ 2 + 2) + 1 ≤ B ^ 7 := by
    have h4 : 128 * (k : ℝ) / (ε / 3) ^ 2 ≤ B ^ 4 := by
      rw [div_eq_mul_one_div, ← one_pow 2, ← div_pow]
      calc
        _ ≤ B * B * B ^ 2 := by gcongr
        _ = _ := by ring
    have h5 := add_one_power hb (by decide) h4 hb
    apply add_one_power (r := 6) hb (by decide) _ ha
    rw [pow_succ' B 5]
    exact mul_le_mul hb h5 (by positivity) (by positivity)
  have hh : 1024 / (ε / 3) + 1 ≤ B ^ 3 := by
    apply add_one_power (r := 2) hb (by decide) _ ha
    rw [sq, div_eq_mul_one_div]
    exact mul_le_mul hc hi (by positivity) (by positivity)
  have hm : (k : ℝ) + 1 ≤ B ^ 2 := by
    apply add_one_power (r := 1) hb (by decide) _ ha
    simpa using hkb
  have hp : realBudget k (ε / 3) ≤ B ^ (7 * k + 6) := by
    unfold realBudget
    rw [add_comm]
    apply add_one_power (r := 7 * k + 5) hb (by omega) _ hkb
    calc
      _ ≤ B * (B * (B ^ 3 * (B ^ 7) ^ k)) := by gcongr
      _ = _ := by rw [← pow_mul, add_comm (7 * k), pow_add]; ring
  have hx : 1 ≤ 2 / ε := (one_le_div hε).mpr (by linarith)
  have he : 10 * k * (7 * k + 8) ≤ 150 * k ^ 2 := by
    nlinarith [Nat.le_self_pow (by decide : 2 ≠ 0) k]
  calc
    _ ≤ B ^ 2 * B ^ (7 * k + 6) := mul_le_mul hm hp (by unfold realBudget; positivity)
      (by positivity)
    _ = B ^ (7 * k + 8) := by rw [← pow_add]; congr 1; omega
    _ = (2 / ε) ^ (10 * k * (7 * k + 8)) := (pow_mul _ _ _).symm
    _ ≤ _ := pow_le_pow_right₀ hx he


private theorem count_factor (hk : 2 ≤ k) (hε : 0 < ε)
    (hn : (n : ℝ) ≤ 34560 ^ (k ^ 2) *
      (1 / Real.sqrt (ε / 3)) ^ (k.choose 2 - k - 1)) :
    (n : ℝ) * ↑(150 * k ^ 2 : ℕ) ≤
      C ^ (k ^ 2) * (1 / Real.sqrt ε) ^ (k.choose 2 - k - 1) := by
  let m := k.choose 2 - k - 1
  have hm : m ≤ k ^ 2 := le_trans (Nat.sub_le _ _)
    ((Nat.sub_le _ _).trans (Nat.choose_le_pow k 2))
  have hη : (1 / Real.sqrt (ε / 3)) ^ m ≤ (2 : ℝ) ^ (k ^ 2) * (1 / Real.sqrt ε) ^ m := by
    have hs : Real.sqrt 3 ≤ 2 := Real.sqrt_le_iff.mpr (by norm_num)
    have hh : 1 / Real.sqrt (ε / 3) ≤ 2 * (1 / Real.sqrt ε) := by
      rw [Real.sqrt_div hε.le, one_div_div, ← mul_div_assoc, mul_one]
      exact div_le_div_of_nonneg_right hs (Real.sqrt_nonneg _)
    calc
      _ ≤ (2 * (1 / Real.sqrt ε)) ^ m := pow_le_pow_left₀ (by positivity) hh m
      _ = _ := mul_pow 2 (1 / Real.sqrt ε) m
      _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hm) (by positivity)
  have hr : (↑(150 * k ^ 2 : ℕ) : ℝ) ≤ 300 ^ (k ^ 2) := by
    have hk' : 0 < k := by omega
    have hleft : 150 ≤ (150 : ℕ) ^ (k ^ 2) := Nat.le_self_pow (by positivity) _
    have hright : k ^ 2 ≤ (2 : ℕ) ^ (k ^ 2) := Nat.lt_two_pow_self.le
    have hnat : 150 * k ^ 2 ≤ (300 : ℕ) ^ (k ^ 2) :=
      (Nat.mul_le_mul hleft hright).trans_eq (mul_pow 150 2 (k ^ 2)).symm
    exact_mod_cast hnat
  calc
    _ ≤ (34560 ^ (k ^ 2) * (1 / Real.sqrt (ε / 3)) ^ m) * 300 ^ (k ^ 2) :=
      mul_le_mul hn hr (by positivity) (by positivity)
    _ ≤ (34560 ^ (k ^ 2) * (2 ^ (k ^ 2) * (1 / Real.sqrt ε) ^ m)) * 300 ^ (k ^ 2) := by
      gcongr
    _ = _ := by
      unfold C
      rw [mul_pow (34560 * 2 : ℝ), mul_pow (34560 : ℝ)]
      dsimp [m]
      ring

/-- The total size estimate with an explicit universal constant.
The exponent uses natural subtraction, including k = 2 and k = 3. -/
theorem log_bound (hk : 2 ≤ k) (hε : 0 < ε) (h1 : ε ≤ 1)
    (hn : (n : ℝ) ≤ 34560 ^ (k ^ 2) *
      (1 / Real.sqrt (ε / 3)) ^ (k.choose 2 - k - 1)) :
    Real.log ((((k : ℝ) + 1) * realBudget k (ε / 3)) ^ n) ≤
      C ^ (k ^ 2) * (1 / Real.sqrt ε) ^ (k.choose 2 - k - 1) * Real.log (2 / ε) := by
  have hx : 1 ≤ 2 / ε := (one_le_div hε).mpr (by linarith)
  have hs : 0 < ((k : ℝ) + 1) * realBudget k (ε / 3) := by
    have hk' : 0 < k := by omega
    unfold realBudget
    positivity
  have hl := Real.log_le_log hs (grid_bound hk hε h1)
  rw [Real.log_pow] at hl ⊢
  refine (mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg n)).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (count_factor hk hε hn) (Real.log_nonneg hx)

#print axioms grid_bound
#print axioms log_bound

end FlowSize
