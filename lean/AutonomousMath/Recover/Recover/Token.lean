import Recover.TokenDrop

/-! # Bounding initial token counts by row errors -/

namespace Recover
open Finset
open scoped Classical
noncomputable section

variable {X : Type} [Fintype X]

/-- Number of directed certificate pairs ending at z. -/
def incoming (F : Finset (X × X)) (z : X) : ℝ :=
  ∑ x, if (x,z) ∈ F then (1 : ℝ) else 0

theorem incoming_nonneg (F : Finset (X × X)) (z : X) : 0 ≤ incoming F z := by
  apply sum_nonneg
  intro x _
  split <;> simp

private theorem sum_members (F : Finset (X × X)) :
    (∑ x, ∑ y, if (x,y) ∈ F then (1 : ℝ) else 0) = F.card := by
  rw [← Fintype.sum_prod_type (fun p : X × X => if p ∈ F then (1 : ℝ) else 0)]
  rw [sum_boole, filter_mem_eq_inter, univ_inter]

theorem sum_incoming (F : Finset (X × X)) : ∑ z, incoming F z = F.card := by
  unfold incoming
  rw [sum_comm]
  exact sum_members F

private def mistake (B d : Table X) (x y : X) : ℝ :=
  if B x y = d x y then 0 else 1

omit [Fintype X] in
private theorem mistake_nonneg (B d : Table X) (x y : X) : 0 ≤ mistake B d x y := by
  unfold mistake
  split <;> simp

private theorem charge_pair (B d : Table X) (F : Finset (X × X)) (S : Domain X) (x y : X) :
    (if token B d F x y ∧ ¬ Known S x y then (1 : ℝ) else 0) ≤
    (if (x,y) ∈ F then (1 : ℝ) else 0) + mistake B d x y + mistake B d y x +
      ∑ z, (if (x,z) ∈ F then (1 : ℝ) else 0) * mistake B d z y := by
  have paid : 0 ≤ (if (x,y) ∈ F then (1 : ℝ) else 0) := by split <;> simp
  have forward := mistake_nonneg B d x y
  have backward := mistake_nonneg B d y x
  have leg (z : X) (_ : z ∈ univ) :
      0 ≤ (if (x,z) ∈ F then (1 : ℝ) else 0) * mistake B d z y :=
    mul_nonneg (by split <;> simp) (mistake_nonneg _ _ _ _)
  have legs := sum_nonneg leg
  by_cases charged : token B d F x y ∧ ¬ Known S x y
  · rw [ite_eq_left charged]
    rcases charged.1 with inF | wrong | wrong | ⟨z,hz,bad⟩
    · exact le_add_of_le_of_nonneg (le_add_of_le_of_nonneg
        (le_add_of_le_of_nonneg (by rw [ite_eq_left inF]) forward) backward) legs
    · have one : 1 ≤ mistake B d x y := by simp [mistake, wrong]
      exact le_add_of_le_of_nonneg
        (le_add_of_le_of_nonneg (le_add_of_nonneg_of_le paid one) backward) legs
    · have one : 1 ≤ mistake B d y x := by simp [mistake, wrong]
      exact le_add_of_le_of_nonneg (le_add_of_nonneg_of_le (add_nonneg paid forward) one) legs
    · have one := single_le_sum leg (mem_univ z)
      rw [ite_eq_left hz, one_mul, show mistake B d z y = 1 by simp [mistake, bad]] at one
      exact le_add_of_nonneg_of_le (add_nonneg (add_nonneg paid forward) backward) one
  · rw [ite_eq_right charged]
    exact add_nonneg (add_nonneg (add_nonneg paid forward) backward) legs

private theorem sum_legs (B d : Table X) (F : Finset (X × X)) :
    (∑ x, ∑ y, ∑ z, (if (x,z) ∈ F then (1 : ℝ) else 0) * mistake B d z y) =
      ∑ z, incoming F z * err d z (B z) := by
  calc
    _ = ∑ x, ∑ z, (if (x,z) ∈ F then (1 : ℝ) else 0) * err d z (B z) := by
      refine sum_congr rfl fun x _ => ?_
      rw [sum_comm]
      simp only [← mul_sum]
      rfl
    _ = _ := by
      rw [sum_comm]
      simp only [incoming, sum_mul]

/-- Each row error can produce a token in either orientation and one for
each certificate pair ending in that row. -/
theorem ordinary_le (B d : Table X) (F : Finset (X × X)) (S : Domain X) :
    ordinary B d F S ≤ F.card + ∑ z, (2 + incoming F z) * err d z (B z) := by
  unfold ordinary
  rw [← sum_boole, Fintype.sum_prod_type]
  refine (sum_le_sum fun x _ => sum_le_sum fun y _ => charge_pair B d F S x y).trans ?_
  have rev : (∑ x, ∑ y, mistake B d y x) = ∑ z, err d z (B z) := by
    rw [sum_comm]
    rfl
  have direct : (∑ x, ∑ y, mistake B d x y) = ∑ z, err d z (B z) := rfl
  simp only [sum_add_distrib, sum_members, sum_legs, rev, direct, add_mul,
    two_mul, add_assoc, le_refl]

end
end Recover
