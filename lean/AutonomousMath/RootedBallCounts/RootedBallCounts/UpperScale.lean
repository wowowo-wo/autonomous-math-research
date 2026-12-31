import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Comparing the number of chart slots with the order-to-radius ratio. -/
namespace RootedBallCounts.Numeric
open Real
variable {n R s q d : ℕ}

structure Scale (n R s q : ℕ) : Prop where
  large : 10^7 ≤ s
  low : 10000*s ≤ R
  high : R < 10000*(s+1)
  order : R ≤ n
  slots : q = 2*(2000000*n/s+1)

namespace Scale
variable (a : Scale n R s q)
include a

theorem spos : (0 : ℝ) < s := by
  have := a.large
  exact Nat.cast_pos.mpr (by omega)

theorem rpos : (0 : ℝ) < R := by
  have := a.large
  have := a.low
  exact Nat.cast_pos.mpr (by omega)

theorem nlarge : (2 : ℝ) ≤ n := by
  have := a.large
  have := a.low
  have := a.order
  exact_mod_cast (show 2 ≤ n by omega)

theorem radius : (R : ℝ) ≤ 20000 * s := by
  have := a.large
  have := a.high
  exact_mod_cast (show R ≤ 20000*s by omega)

theorem ratio : (1 : ℝ) ≤ (n : ℝ)/R := by
  rw [le_div_iff₀ a.rpos, one_mul]
  exact Nat.cast_le.mpr a.order

theorem log_ratio : log (2*((n : ℝ)/R)) ≤ log n := by
  have hx := a.ratio
  have rr : (2 : ℝ) ≤ R := by
    have := a.large
    have := a.low
    exact_mod_cast (show 2 ≤ R by omega)
  apply log_le_log (by linarith)
  rw [← mul_div_assoc, div_le_iff₀ a.rpos, mul_comm]
  exact mul_le_mul_of_nonneg_left rr (Nat.cast_nonneg _)

theorem qpos : (1 : ℝ) ≤ q := by
  have := a.slots
  exact_mod_cast (show 1 ≤ q by rw [a.slots]; exact Nat.succ_le_of_lt (by positivity))

theorem slot_estimate : (q : ℝ) ≤ n ∧ (q : ℝ) ≤ 10^11*((n : ℝ)/R) := by
  have hs : (10:ℝ)^7 ≤ s := by exact_mod_cast a.large
  have hn := a.nlarge
  have first : (q : ℝ) ≤ 2*((2000000:ℝ)*n/s + 1) := by
    rw [a.slots, Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    apply add_le_add_left
    exact_mod_cast (Nat.cast_div_le (α := ℝ) (m := 2000000*n) (n := s))
  constructor
  · have n4 : (4:ℝ) ≤ n := by
      have := a.large
      have := a.low
      have := a.order
      exact_mod_cast (show 4 ≤ n by omega)
    have term : (2000000:ℝ)*n/s ≤ n/4 := by
      rw [div_le_iff₀ a.spos]
      linarith only [mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg (α := ℝ) n),
        Nat.cast_nonneg (α := ℝ) n]
    linarith
  · have term : (2000000:ℝ)*n/s ≤ 40000000000 * ((n : ℝ)/R) := by
      rw [← mul_div_assoc, div_le_div_iff₀ a.spos a.rpos]
      linarith only [mul_le_mul_of_nonneg_left a.radius (Nat.cast_nonneg (α := ℝ) n)]
    linarith [a.ratio]

theorem log_slots : log (2*(q : ℝ)) ≤ 41 * log (2*((n : ℝ)/R)) := by
  let x := (n : ℝ)/R
  have hx : 1 ≤ x := a.ratio
  have p : (1:ℝ) ≤ x^41 := one_le_pow₀ hx
  have p' : x ≤ x^41 := le_self_pow₀ hx (by decide)
  have upper : 2*(q : ℝ) ≤ (2*x)^41 := by
    rw [mul_pow]
    have := a.slot_estimate.2
    change (q : ℝ) ≤ 10^11*x at this
    linarith
  have le := log_le_log (show 0 < 2*(q : ℝ) by linarith [a.qpos]) upper
  rw [log_pow] at le
  norm_num at le
  exact le

end Scale
end RootedBallCounts.Numeric
