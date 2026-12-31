import Rips.Cost
import Rips.Moment
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.BigOperators.Field

namespace Rips
open Finset
noncomputable section
variable {m L : ℕ} {r : Fin m → ℝ}

def total (L : ℕ) (r : Fin m → ℝ) (i t : Fin m) :=
  ∑ j ∈ univ.filter (fun j => t ≤ j), prob L (r j) (r i)

variable (pos : ∀ i, 0 < r i) (grow : ∀ i j, i < j → 2*r i ≤ r j)
  (hl : 1 ≤ L) (hm : m^2 ≤ L)

include pos grow in
private theorem ratio_bound (i : Fin m) (S : Finset (Fin m))
    (t : Fin m) (low : ∀ j ∈ S, t ≤ j) :
    ∑ j ∈ S, r i / r j ≤ 2 * (r i / r t) := by
  induction S using Finset.strongInductionOn generalizing t with
  | _ S ih =>
    have pi := pos i
    have pt := pos t
    by_cases ne : S.Nonempty
    · let a := S.min' ne
      have ha : a ∈ S := S.min'_mem ne
      have pa := pos a
      have le : r t ≤ r a := by
        rcases (low a ha).eq_or_lt with e|e
        · rw [e]
        linarith [grow t a e]
      have ra := div_le_div_of_nonneg_left pi.le pt le
      rw [← add_sum_erase S _ ha]
      by_cases rest : (S.erase a).Nonempty
      · let b := (S.erase a).min' rest
        have hb : b ∈ S.erase a := (S.erase a).min'_mem rest
        obtain ⟨hne,hmem⟩ := mem_erase.mp hb
        have ab : a < b := lt_of_le_of_ne (S.min'_le b hmem) (Ne.symm hne)
        have recb := ih _ (erase_ssubset ha) b (fun j hj => (S.erase a).min'_le j hj)
        have half : 2 * (r i / r b) ≤ r i / r a := by
          rw [← mul_div_assoc,div_le_div_iff₀ (pos b) pa]
          linarith only [mul_le_mul_of_nonneg_left (grow a b ab) pi.le]
        linarith
      rw [not_nonempty_iff_eq_empty.mp rest,sum_empty]
      linarith [div_pos pi pa]
    rw [not_nonempty_iff_eq_empty.mp ne,sum_empty]
    positivity

include pos in
theorem total_nonneg (L : ℕ) (i t : Fin m) : 0 ≤ total L r i t := by
  apply sum_nonneg
  intro j _
  unfold prob
  have := pos j
  have := pos i
  positivity

include pos grow hl in
theorem total_le (i t : Fin m) :
    total L r i t ≤ (2*(r i/r t) + (m:ℝ)/L)/128 := by
  have pl : (0:ℝ) < L := by exact_mod_cast hl
  let S := univ.filter (fun j => t ≤ j)
  have hs : (S.card : ℝ) ≤ m := by exact_mod_cast (show S.card ≤ m by
    simpa using card_le_univ S)
  have hr := ratio_bound pos grow i S t (fun j hj => (mem_filter.mp hj).2)
  unfold total prob
  rw [← sum_div,sum_add_distrib,sum_const,nsmul_eq_mul,← mul_div_assoc,mul_one]
  exact div_le_div_of_nonneg_right (add_le_add hr (div_le_div_of_nonneg_right hs pl.le))
    (by norm_num)

include pos grow hl hm in
theorem sum_total_le (i : Fin m) :
    (∑ t ∈ univ.filter (fun t => i ≤ t), total L r i t) ≤ 5/128 := by
  have pl : (0:ℝ) < L := by exact_mod_cast hl
  let S := univ.filter (fun t => i ≤ t)
  have hs : (S.card : ℝ) ≤ m := by exact_mod_cast (show S.card ≤ m by
    simpa using card_le_univ S)
  have hr := ratio_bound pos grow i S i (fun j hj => (mem_filter.mp hj).2)
  rw [div_self (pos i).ne'] at hr
  have c : (S.card:ℝ) * (m/L : ℝ) ≤ 1 := by
    rw [← mul_div_assoc,div_le_iff₀ pl,one_mul]
    apply le_trans (mul_le_mul_of_nonneg_right hs (Nat.cast_nonneg m))
    rw [← sq]
    exact_mod_cast hm
  apply le_trans (sum_le_sum (s := S) (fun t _ => total_le pos grow hl i t))
  rw [← sum_div,sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul]
  linarith

include pos grow hl hm in
theorem total_small {i t : Fin m} (hit : i ≤ t) : 2*8*total L r i t ≤ 1 := by
  have h := single_le_sum (f := total L r i) (fun j _ => total_nonneg pos L i j)
    (show t ∈ univ.filter (fun j => i ≤ j) from mem_filter.mpr ⟨mem_univ _,hit⟩)
  linarith [sum_total_le pos grow hl hm i]

include pos grow hl hm in
theorem sum_env_le (i : Fin m) :
    (∑ t ∈ univ.filter (fun t => i ≤ t), (env 8 (total L r i t) - 8)) ≤ 5 := by
  apply le_trans (sum_le_sum (s := univ.filter (fun t => i ≤ t)) (fun t ht =>
    env_excess (by norm_num : (2:ℝ) ≤ 8) (total_nonneg pos L i t)
      (total_small pos grow hl hm (mem_filter.mp ht).2)))
  rw [← mul_sum]
  linarith [sum_total_le pos grow hl hm i]

end
end Rips
