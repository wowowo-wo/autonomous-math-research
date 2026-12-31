import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

namespace Entropic
open Real

def Supports (A κ : ℝ) : Prop :=
  ∀ a b : ℝ, 0 < a → 0 < b →
    2*A*(a+b)-4*κ*√a*√b ≤ (a-b)*(log a-log b)

theorem ratio (a b : ℝ) (hb : 0 < b) (hab : b ≤ a) :
    b*(log a-log b) ≤ a-b := by
  have ha := hb.trans_le hab
  have h := log_le_sub_one_of_pos (div_pos ha hb)
  rw [log_div ha.ne' hb.ne'] at h
  have g := mul_le_mul_of_nonneg_right h hb.le
  rw [sub_mul (a / b),div_mul_cancel₀ _ hb.ne',one_mul] at g
  rwa [mul_comm]

private theorem up (A κ : ℝ) (hA : 0 ≤ A) (hk : 0 ≤ κ) (support : Supports A κ)
    (a b u v : ℝ) (hb : 0 < b) (hab : b ≤ a)
    (hu : 0 ≤ u) (hua : u ≤ a) (_hv : 0 ≤ v) (hvb : v ≤ b) :
    2*A*(a+b)-4*κ*√a*√b ≤
      (u-v)*(log a-log b)+16*(A+1)*((a-u)+(b-v)) := by
  have ha := hb.trans_le hab
  have h := ratio a b hb hab
  have hl := sub_nonneg.mpr (log_le_log hb hab)
  by_cases e : log a - log b ≤ 16*(A+1)
  · apply (support a b ha hb).trans
    nlinarith [mul_le_mul_of_nonneg_left e (sub_nonneg.mpr hua),
      mul_nonneg (sub_nonneg.mpr hvb) hl, mul_nonneg hA (sub_nonneg.mpr hvb)]
  have hbig : 16*(A+1) ≤ log a-log b := le_of_not_ge e
  have hq : 16*b ≤ a-b := by nlinarith
  have hbound : 2*A*(a+b)-4*κ*√a*√b ≤ 4*A*a := by
    nlinarith [show 0 ≤ 4*κ*√a*√b by positivity]
  apply hbound.trans
  by_cases eu : 2*u ≤ a
  · nlinarith [mul_nonneg hu hl,mul_nonneg hA (sub_nonneg.mpr hvb)]
  have hlow := mul_le_mul_of_nonneg_left hbig (show 0 ≤ u-v by linarith)
  nlinarith [mul_nonneg hA (sub_nonneg.mpr hua),mul_nonneg hA (sub_nonneg.mpr hvb)]

theorem edge (A κ : ℝ) (hA : 0 ≤ A) (hk : 0 ≤ κ) (support : Supports A κ)
    (a b u v : ℝ) (hu : 0 ≤ u) (hua : u ≤ a) (hv : 0 ≤ v) (hvb : v ≤ b)
    (ha : a = 0 → v = 0) (hb : b = 0 → u = 0) :
    2*A*(a+b)-4*κ*√a*√b ≤
      (u-v)*(log a-log b)+16*(A+1)*((a-u)+(b-v)) := by
  rcases (hu.trans hua).eq_or_lt with h|ha'
  · have eu : u = 0 := by linarith
    rw [← h,ha h.symm,eu,Real.sqrt_zero]
    nlinarith
  rcases (hv.trans hvb).eq_or_lt with h|hb'
  · have ev : v = 0 := by linarith
    rw [← h,hb h.symm,ev,Real.sqrt_zero]
    nlinarith
  rcases le_total b a with h|h
  · exact up A κ hA hk support a b u v hb' h hu hua hv hvb
  linarith only [up A κ hA hk support b a v u ha' h hv hvb hu hua]

end Entropic
