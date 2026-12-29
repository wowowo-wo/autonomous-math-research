import LevelTrees.RatioBase
import Mathlib.Analysis.Complex.ExponentialBounds

/-! # Size and cost of the iterated construction -/

namespace LevelTrees
open Finset
noncomputable section

variable {h n p : ℕ} {cheap full : ℝ}

/-- Count the vertices in the geometric series before passing to a
bound of the form used for selecting the number of bands. -/
theorem card_geom (hh : 4 ≤ h)
    (hn : n ≤ 2 + 2*(h^2+h-1)*(∑ i ∈ range h, (h^2)^i)) :
    n ≤ 4*(h^2)^h := by
  have one : 1 ≤ h^2 := by nlinarith
  have geo := geom_sum_mul_add (h^2-1) h
  rw [Nat.sub_add_cancel one] at geo
  have a : h+1 ≤ h^2 := by nlinarith
  have b : 2*(h^2+h-1) ≤ 4*(h^2-1) := by omega
  apply hn.trans
  calc
    _ ≤ 2 + 4*(h^2-1)*(∑ i ∈ range h, (h^2)^i) :=
      Nat.add_le_add_left (Nat.mul_le_mul_right _ b) _
    _ ≤ 4*(h^2)^h := by
      rw [mul_assoc, mul_comm (h^2-1), ← geo]
      omega

theorem card_lower (hh : 4 ≤ h)
    (hn : 2 + 2*(h^2+h-1)*(∑ i ∈ range h, (h^2)^i) ≤ n) : (h^2)^h ≤ n := by
  have one : 1 ≤ h^2 := by nlinarith
  have geo := geom_sum_mul_add (h^2-1) h
  rw [Nat.sub_add_cancel one, mul_comm] at geo
  have a : h^2-1 ≤ 2*(h^2+h-1) := by omega
  have aux := Nat.mul_le_mul_right (∑ i ∈ range h, (h^2)^i) a
  omega

theorem card_upper (hh : 4 ≤ h)
    (hn : n ≤ 2 + 2*(h^2+h-1)*(∑ i ∈ range h, (h^2)^i)) :
    n ≤ (3*h)^(3*h) := by
  have a : 4 ≤ (3*h)^h := by
    have u := Nat.pow_le_pow_right (show 0 < 3*h by omega) (show 1 ≤ h by omega)
    rw [pow_one] at u
    omega
  calc
    n ≤ 4*(h^2)^h := card_geom hh hn
    _ ≤ (3*h)^h*(3*h)^(2*h) := by
      rw [← pow_mul]
      exact Nat.mul_le_mul a (Nat.pow_le_pow_left (by omega) _)
    _ = (3*h)^(3*h) := by rw [← pow_add,show h+2*h = 3*h by omega]

theorem base_power (hh : 4 ≤ h) : (base h)^h ≤ 8*((h:ℝ)^2)^h := by
  have hp : 0 < (h:ℝ) := by exact_mod_cast (show 0 < h by omega)
  have top : Real.exp 2 ≤ 8 := by
    rw [show (2:ℝ) = 1 + 1 by norm_num, Real.exp_add]
    nlinarith only [Real.exp_one_lt_d9, Real.exp_pos 1]
  have step : base h ≤ Real.exp (2/h) * (h:ℝ)^2 := by
    apply le_trans _ (mul_le_mul_of_nonneg_right (Real.add_one_le_exp _) (sq_nonneg _))
    have eq : (2/(h:ℝ)+1)*h^2 = (h:ℝ)^2+2*h := by field_simp; ring
    rw [eq]
    exact sub_le_self _ zero_le_one
  calc
    _ ≤ (Real.exp (2/h) * (h:ℝ)^2)^h :=
      pow_le_pow_left₀ (zero_le_one.trans (base_gt_one hh).le) step _
    _ = Real.exp 2 * ((h:ℝ)^2)^h := by
      rw [mul_pow, ← Real.exp_nat_mul, mul_div_cancel₀ _ hp.ne']
    _ ≤ _ := mul_le_mul_of_nonneg_right top (by positivity)

theorem compare_cost (hh : 4 ≤ h) (hc : cheap ≤ 2*(base h)^h)
    (hf : ((h:ℝ)+1)*((h:ℝ)^2)^h ≤ full) : (h:ℝ)*cheap ≤ 16*full := by
  have a := mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg (α := ℝ) h)
  have b := mul_le_mul_of_nonneg_left (base_power hh) (Nat.cast_nonneg (α := ℝ) h)
  have z : 0 ≤ ((h:ℝ)^2)^h := by positivity
  linarith only [a,b,hf,z]

theorem rounds_exist (n : ℕ) : ∃ p : ℕ, 2 ≤ p ∧ n ≤ p^p := by
  refine ⟨n+2,by omega,?_⟩
  have h := Nat.pow_le_pow_right (show 0 < n+2 by omega) (show 1 ≤ n+2 by omega)
  rw [pow_one] at h
  omega

/-- Least number of bands whose ratio can equal the number of bands. -/
def rounds (n : ℕ) : ℕ := Nat.find (rounds_exist n)

theorem rounds_ge (n : ℕ) : 2 ≤ rounds n := (Nat.find_spec (rounds_exist n)).1

theorem rounds_cover (n : ℕ) : n ≤ rounds n ^ rounds n := (Nat.find_spec (rounds_exist n)).2

theorem rounds_le (hp : 2 ≤ p) (hn : n ≤ p^p) : rounds n ≤ p :=
  Nat.find_min' (rounds_exist n) ⟨hp,hn⟩

theorem rounds_mono : Monotone rounds :=
  fun _ n h => rounds_le (rounds_ge n) (h.trans (rounds_cover n))

theorem rounds_minimal (hp : 2 ≤ p) (hn : n ≤ p^p)
    (best : ∀ q : ℕ, 2 ≤ q → n ≤ q^q → p ≤ q) : p = rounds n :=
  le_antisymm (best _ (rounds_ge n) (rounds_cover n)) (rounds_le hp hn)

theorem rounds_card (hh : 4 ≤ h)
    (hn : n ≤ 2 + 2*(h^2+h-1)*(∑ i ∈ range h, (h^2)^i)) :
    rounds n ≤ 3*h :=
  rounds_le (by omega) (card_upper hh hn)

theorem rounds_next (hh : 4 ≤ h) (hn : n ≤ (3*(h+1))^(3*(h+1))) :
    rounds n ≤ 3*(h+1) :=
  rounds_le (by omega) hn

theorem compare_parameter (hh : 4 ≤ h) (hp : p ≤ 3*(h+1))
    (hc : cheap ≤ 2*(base h)^h) (hf : ((h:ℝ)+1)*((h:ℝ)^2)^h ≤ full) :
    (p:ℝ)*cheap ≤ 60*full := by
  have a : (p:ℝ) ≤ 3*((h:ℝ)+1) := by exact_mod_cast hp
  have c := mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg (α := ℝ) p)
  have b := mul_le_mul_of_nonneg_right a
    (pow_nonneg (zero_le_one.trans (base_gt_one hh).le) h)
  have d := mul_le_mul_of_nonneg_left (base_power hh) (show 0 ≤ (h:ℝ)+1 by positivity)
  have z : 0 ≤ full := le_trans (by positivity) hf
  linarith only [c,b,d,hf,z]

theorem rounds_compare (hh : 4 ≤ h) (hn : n ≤ (3*(h+1))^(3*(h+1)))
    (hc : cheap ≤ 2*(base h)^h) (hf : ((h:ℝ)+1)*((h:ℝ)^2)^h ≤ full) :
    (rounds n:ℝ)*cheap ≤ 60*full :=
  compare_parameter hh (rounds_next hh hn) hc hf

end
end LevelTrees
