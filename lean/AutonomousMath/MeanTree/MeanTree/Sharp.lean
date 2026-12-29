import MeanTree.Basic

/-! # Sharpness for bounded similarities

For the zero-diagonal matching example the best possible loss is exactly
the square root of the product of the range bound and the mean defect.
-/

namespace MeanTree.Examples

open Finset
open scoped Classical
noncomputable section

def uniform (X : Type) [Fintype X] (_ : X) : ℝ := 1 / Fintype.card X

variable {X : Type} [Fintype X]

theorem uniform_prob (pos : 0 < Fintype.card X) : Prob (uniform X) where
  nn _ := by unfold uniform; positivity
  total := by simp [uniform, show (Fintype.card X : ℝ) ≠ 0 by positivity]

theorem uniform_loss (s t : Kernel X) :
    loss (uniform X) s t = (∑ x, ∑ y, |s x y - t x y|) / (Fintype.card X:ℝ)^2 := by
  simp only [loss, uniform, ← mul_sum]
  ring

theorem uniform_hyp (s : Kernel X) :
    Hyp (uniform X) s =
    (∑ x, ∑ y, ∑ z, defect s x y z) / (Fintype.card X:ℝ)^3 := by
  simp only [Hyp, uniform, ← mul_sum]
  ring

variable {m : ℕ} {b : ℝ}

abbrev Paired (m : ℕ) := Fin m × Bool

def mate (x : Paired m) : Paired m := (x.1, !x.2)

private theorem invol (x : Paired m) : mate (mate x) = x := by simp [mate]

private theorem apart (x : Paired m) : x ≠ mate x := by
  rcases x with ⟨i, c⟩
  cases c <;> simp [mate]

def matching (b : ℝ) : Kernel (Paired m) :=
  fun x y => if y = mate x then b else 0

theorem matching_similar (hb : 0 ≤ b) :
    Similar (matching (m := m) b) b where
  symm x y := by
    have p : y = mate x ↔ x = mate y := by
      constructor <;> rintro rfl <;> simp [invol]
    simp only [matching, p]
  nn _ _ := by unfold matching; split <;> trivial
  le _ _ := by unfold matching; split <;> trivial

private theorem matching_defect (hb : 0 ≤ b) (x y z : Paired m) :
    defect (matching b) x y z =
      if y = x then (if z = mate x then b else 0) else 0 := by
  have nn := (matching_similar (m := m) hb).nn
  by_cases h : y = x
  · subst y
    rw [defect, min_self, matching, matching, ite_eq_right (apart x), sub_zero]
    exact (max_eq_left (nn x z)).trans (by simp [matching])
  rw [ite_eq_right h, defect]
  apply max_eq_right
  apply sub_nonpos.mpr
  apply le_trans _ (nn x y)
  by_cases eq : z = mate x
  · have ne : z ≠ mate y := by
      intro bad
      have e := congrArg mate (bad.symm.trans eq)
      exact h (by simpa only [invol] using e)
    exact (min_le_right _ _).trans_eq (ite_eq_right ne)
  exact (min_le_left _ _).trans_eq (ite_eq_right eq)

theorem matching_hyp (m : ℕ) (hm : 0 < m) (hb : 0 ≤ b) :
    Hyp (uniform (Paired m)) (matching b) = b / (4*(m:ℝ)^2) := by
  rw [uniform_hyp]
  have row (x y : Paired m) : ∑ z, defect (matching b) x y z = if y = x then b else 0 := by
    by_cases h : y = x <;> simp [matching_defect hb, h]
  simp only [row, sum_ite_eq', mem_univ, ite_true,
    sum_const, card_univ, nsmul_eq_mul, Paired, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_bool, Nat.cast_mul, Nat.cast_ofNat]
  field_simp
  ring

theorem matching_zero (m : ℕ) (hm : 0 < m) (hb : 0 ≤ b) :
    loss (uniform (Paired m)) (matching b) (fun _ _ => 0) = b / (2*(m:ℝ)) := by
  rw [uniform_loss]
  simp only [matching, sub_zero, abs_ite, abs_zero, abs_of_nonneg hb,
    sum_ite_eq', mem_univ, ite_true, sum_const, card_univ, nsmul_eq_mul, Paired,
    Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, Nat.cast_mul, Nat.cast_ofNat]
  field_simp

theorem matching_lower (hm : 0 < m) (b : ℝ) {t : Kernel (Paired m)} (ht : Ultra t) :
    b / (2*(m:ℝ)) ≤ loss (uniform (Paired m)) (matching b) t := by
  have row (x : Paired m) : b ≤ ∑ y, |matching b x y - t x y| := by
    calc
      b ≤ ∑ y ∈ ({x,mate x} : Finset (Paired m)), |matching b x y - t x y| := by
        rw [sum_pair (apart x)]
        simp only [matching, ite_eq_right (apart x), ite_true]
        have h := ht x x (mate x)
        rw [min_self] at h
        linarith only [h, neg_le_abs (0 - t x x), le_abs_self (b - t x (mate x))]
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => abs_nonneg _)
  rw [uniform_loss]
  apply le_trans _ (div_le_div_of_nonneg_right
    (sum_le_sum (fun x _ => row x)) (sq_nonneg _))
  simp only [sum_const, card_univ, nsmul_eq_mul, Paired, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_bool, Nat.cast_mul, Nat.cast_ofNat]
  exact le_of_eq (by field_simp)

theorem matching_sharp (m : ℕ) (hm : 0 < m) (hb : 0 ≤ b) :
    Prob (uniform (Paired m)) ∧ Similar (matching (m := m) b) b ∧
    Hyp (uniform (Paired m)) (matching b) = b / (4*(m:ℝ)^2) ∧
    loss (uniform (Paired m)) (matching b) (fun _ _ => 0) =
      Real.sqrt (b * Hyp (uniform (Paired m)) (matching b)) ∧
    ∀ t, Ultra t → Real.sqrt (b * Hyp (uniform (Paired m)) (matching b)) ≤
      loss (uniform (Paired m)) (matching b) t := by
  have sq : Real.sqrt (b * Hyp (uniform (Paired m)) (matching b)) = b / (2*(m:ℝ)) := by
    rw [matching_hyp m hm hb, show b * (b/(4*(m:ℝ)^2)) = (b/(2*(m:ℝ)))^2 by ring,
      Real.sqrt_sq (by positivity)]
  rw [sq]
  exact ⟨uniform_prob (by simp [Paired, hm]), matching_similar hb, matching_hyp m hm hb,
    matching_zero m hm hb, fun _ => matching_lower hm b⟩

end
end MeanTree.Examples
