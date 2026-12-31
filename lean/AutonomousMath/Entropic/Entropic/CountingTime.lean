import Mathlib.Analysis.SpecialFunctions.Log.Base

namespace Entropic
open Real
noncomputable section

def countingTime (q n k : ℝ) : ℕ := ⌊logb q (n / k)⌋₊

theorem countingTime_spec {q n k : ℝ} (hq : 1 < q) (hk : 0 < k) (hkn : k ≤ n) :
    k * q ^ countingTime q n k ≤ n ∧ n ≤ k * q ^ (countingTime q n k + 1) := by
  have hn := (one_le_div hk).mpr hkn
  have hp := lt_of_lt_of_le zero_lt_one hn
  constructor
  · rw [mul_comm, ← le_div_iff₀ hk, ← Real.rpow_natCast, ← Real.le_logb_iff_rpow_le hq hp]
    exact Nat.floor_le (logb_nonneg hq hn)
  rw [mul_comm, ← div_le_iff₀ hk, ← Real.rpow_natCast, ← Real.logb_le_iff_le_rpow hq hp,
    Nat.cast_add, Nat.cast_one]
  exact (Nat.lt_floor_add_one _).le

end
end Entropic
