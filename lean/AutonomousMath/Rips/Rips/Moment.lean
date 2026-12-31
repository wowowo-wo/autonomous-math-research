import Mathlib.Tactic.Ring
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

namespace Rips
open Finset
noncomputable section

def transform (p x : ℝ) := (1-p)*x/(1-p*x)

theorem moment {X : Type} (S : Finset X) (w : X → ℝ) (hw : ∀ x ∈ S, 0 ≤ w x)
    (Y : X → ℕ) (p z : ℝ) (hp : 0 ≤ p) (hz : 1 ≤ z) (hzp : p*z < 1)
    (ht : ∀ h : ℕ, (∑ x ∈ S.filter (fun x => h < Y x), w x) ≤ p^h*(∑ x ∈ S, w x)) :
    (∑ x ∈ S, w x * z^(Y x)) ≤ transform p z * (∑ x ∈ S, w x) := by
  let N := ∑ x ∈ S, Y x
  let W := ∑ x ∈ S, w x
  have hW : 0 ≤ W := sum_nonneg hw
  have hz0 : 0 ≤ z := by linarith
  have hd : 0 < 1-p*z := by linarith
  have tail :
      (∑ x ∈ S, w x * (∑ h ∈ range (Y x), z^h)) ≤ (1/(1-p*z))*W := by
    calc
      _ = ∑ x ∈ S, ∑ h ∈ range N, if h < Y x then w x * z^h else 0 := by
        refine sum_congr rfl fun x hx => ?_
        have hl : Y x ≤ N := single_le_sum (f := Y) (fun _ _ => Nat.zero_le _) hx
        have hf : (range N).filter (fun h => h < Y x) = range (Y x) := by
          ext h
          simp only [mem_filter,mem_range]
          exact and_iff_right_of_imp (fun hlt => lt_of_lt_of_le hlt hl)
        rw [← sum_filter,hf,mul_sum]
      _ = ∑ h ∈ range N, (∑ x ∈ S.filter (fun x => h < Y x), w x) * z^h := by
        rw [sum_comm]
        exact sum_congr rfl fun h _ => by rw [← sum_filter,sum_mul]
      _ ≤ ∑ h ∈ range N, (p*z)^h * W := by
        refine sum_le_sum fun h _ => ?_
        rw [mul_pow,mul_right_comm]
        exact mul_le_mul_of_nonneg_right (ht h) (by positivity)
      _ ≤ _ := by
        rw [← sum_mul]
        apply mul_le_mul_of_nonneg_right _ hW
        rw [le_div_iff₀ hd,geom_sum_mul_neg]
        exact sub_le_self _ (by positivity)
  calc
    _ = W + (∑ x ∈ S, w x * (∑ h ∈ range (Y x), z^h)) * (z-1) := by
      unfold W
      rw [sum_mul,← sum_add_distrib]
      exact sum_congr rfl fun x _ => by rw [mul_assoc,geom_sum_mul]; ring
    _ ≤ W + (1/(1-p*z))*W * (z-1) :=
      add_le_add_right (mul_le_mul_of_nonneg_right tail (by linarith)) _
    _ = _ := by
      change _ = transform p z * W
      unfold transform
      field_simp
      ring

def env (b e : ℝ) := b*(1-e)/(1-b*e)

variable {b e p f : ℝ}

theorem env_one (hb : 2 ≤ b) (h : 2*b*e ≤ 1) : 1 ≤ env b e := by
  unfold env
  rw [le_div_iff₀ (by linarith : 0 < 1-b*e)]
  linarith

theorem env_mono (hb : 2 ≤ b) (hef : e ≤ f) (h : 2*b*f ≤ 1) : env b e ≤ env b f := by
  have hb0 : 0 ≤ b := by linarith
  have h1 : 0 < 1-b*e := by linarith [mul_le_mul_of_nonneg_left hef hb0]
  unfold env
  rw [div_le_div_iff₀ h1 (by linarith : 0 < 1-b*f)]
  linarith only [mul_nonneg (mul_nonneg hb0 (show 0 ≤ b-1 by linarith)) (sub_nonneg.mpr hef)]

theorem env_excess (hb : 2 ≤ b) (he : 0 ≤ e) (h : 2*b*e ≤ 1) :
    env b e - b ≤ 2*b*(b-1)*e := by
  have hb0 : 0 ≤ b := by linarith
  unfold env
  rw [sub_le_iff_le_add,div_le_iff₀ (by linarith : 0 < 1-b*e)]
  linarith only [mul_nonneg (mul_nonneg (mul_nonneg hb0 (show 0 ≤ b-1 by linarith)) he)
    (sub_nonneg.mpr h)]

theorem env_small (hb : 2 ≤ b) (he : 0 ≤ e) (hp : 0 ≤ p) (h : 2*b*(e+p) ≤ 1) :
    p * env b e < 1 := by
  have hb0 : 0 ≤ b := by linarith
  have hd : 0 < 1-b*e := by linarith [mul_nonneg hb0 hp]
  unfold env
  rw [← mul_div_assoc,div_lt_iff₀ hd]
  linarith only [h,mul_nonneg (mul_nonneg hp hb0) he]

theorem transform_env (hb : 2 ≤ b) (he : 0 ≤ e) (hp : 0 ≤ p) (h : 2*b*(e+p) ≤ 1) :
    transform p (env b e) ≤ env b (e+p) := by
  have hb0 : 0 ≤ b := by linarith
  have hd : 0 < 1-b*e := by linarith [mul_nonneg hb0 hp]
  have hd' : 0 < 1-p*env b e := sub_pos.mpr (env_small hb he hp h)
  have hl : e+p-e*p ≤ e+p := sub_le_self _ (mul_nonneg he hp)
  have hd'' : 0 < 1-b*(e+p-e*p) := by linarith [mul_le_mul_of_nonneg_left hl hb0]
  apply le_trans _ (env_mono hb hl h)
  apply le_of_eq
  unfold transform
  rw [div_eq_iff hd'.ne']
  unfold env
  rw [div_mul_eq_mul_div,eq_div_iff hd''.ne']
  field_simp
  ring

end
end Rips
