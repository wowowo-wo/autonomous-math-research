import MeanTree.Draw
import MeanTree.Greedy
import MeanTree.Radius

/-! # Averaging the greedy bound over independent samples -/

namespace MeanTree.Greedy
open Finset
open scoped Classical
noncomputable section

variable {X : Type} [Fintype X] {w R : X → ℝ} {s : Kernel X} {b : ℝ} {k : ℕ}

private theorem average_charge (w : X → ℝ) (s : Kernel X) :
    (∑ x, w x * ∑ y, w y * ∑ z, w z * charge s x y z) = 3 * Hyp w s := by
  have swap (x) : (∑ y, w y * ∑ z, w z * defect s x z y) =
      ∑ y, w y * ∑ z, w z * defect s x y z := by
    simp only [mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm _ _ _
  have step (x) :
      (∑ y, w y * ∑ z, w z * charge s x y z) =
        3 * ∑ y, w y * ∑ z, w z * defect s x y z := by
    have split : (∑ y, w y * ∑ z, w z * charge s x y z) =
        2 * (∑ y, w y * ∑ z, w z * defect s x z y) +
          ∑ y, w y * ∑ z, w z * defect s x y z := by
      simp only [charge, mul_add, mul_left_comm _ (2 : ℝ), sum_add_distrib, ← mul_sum]
    rw [split, swap]
    ring
  unfold Hyp
  simp only [step, mul_left_comm _ (3 : ℝ), ← mul_sum]

private theorem average_bonus (hw : Prob w) (r : Radii w s b k R) :
    2 * (k : ℝ) * (∑ x, w x * ∑ y, w y * bonus w s R x y) ≤ ∑ x, w x * R x := by
  rw [mul_sum]
  refine sum_le_sum fun x _ => ?_
  have value : (∑ y, w y * bonus w s R x y) =
      (∑ y, if Q w s x y < R x then w y else 0) * R x := by
    rw [sum_mul]
    refine sum_congr rfl fun y _ => ?_
    unfold bonus
    split <;> simp
  rw [value, mul_left_comm, ← mul_assoc (2 * _)]
  exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (r.nn x) (r.light x)) (hw.nn x)

private theorem single_mean (hw : Prob w) (k : ℕ) (R : X → ℝ) :
    (∑ a, law (fun _ : Fin (k+1) => w) a * ∑ i, R (a i)) =
      ((k : ℝ) + 1) * ∑ x, w x * R x := by
  simp_rw [mul_sum]
  rw [sum_comm]
  simp_rw [marginal_one (q := fun _ : Fin (k+1) => w) (fun _ => hw) _ R]
  simp [← mul_sum]

private theorem double_mean (hw : Prob w) (k : ℕ) (g : X → X → ℝ) :
    (∑ a, law (fun _ : Fin (k+1) => w) a * pairs univ (fun i j => g (a i) (a j))) =
      ((k : ℝ) + 1) * ((k : ℝ) * ∑ x, w x * ∑ y, w y * g x y) := by
  let q := fun _ : Fin (k+1) => w
  let t := ∑ x, w x * ∑ y, w y * g x y
  have inner (i : Fin (k+1)) :
      (∑ a, law q a * ∑ j ∈ univ.erase i, g (a i) (a j)) = (k : ℝ) * t := by
    have calcMean : (∑ j ∈ univ.erase i, ∑ a, law q a * g (a i) (a j)) =
        ∑ _j ∈ univ.erase i, t := by
      exact sum_congr rfl fun j hj =>
        marginal_two (q := q) (fun _ => hw) (mem_erase.mp hj).1.symm g
    simp_rw [mul_sum]
    rw [sum_comm, calcMean, sum_const, nsmul_eq_mul, card_erase_of_mem (mem_univ _)]
    simp
  have form : (∑ a, law q a * pairs univ (fun i j => g (a i) (a j))) =
      ∑ i : Fin (k+1), (k : ℝ) * t := by
    unfold pairs
    simp only [mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun i _ => ?_
    simpa only [mul_sum] using inner i
  rw [form, sum_const, nsmul_eq_mul]
  simp only [card_univ, Fintype.card_fin, Nat.cast_add, Nat.cast_one]
  rfl

private theorem average_cost (w : X → ℝ) (s : Kernel X) (R : X → ℝ) :
    (∑ x, w x * ∑ y, w y * cost w s R x y) =
      3 * Hyp w s + ∑ x, w x * ∑ y, w y * bonus w s R x y := by
  simp only [cost, mul_add, sum_add_distrib, average_charge]

/-- The open balls account for at most half the average radius. -/
theorem mean_radius (hw : Prob w) (hs : Similar s b) (r : Radii w s b k R) :
    (∑ x, w x * R x) ≤ 6 * b / ((k : ℝ) + 1) + 6 * k * Hyp w s := by
  let q := fun _ : Fin (k+1) => w
  have hl := law_prob (q := q) (fun _ => hw)
  have hb : 0 ≤ b := by
    obtain ⟨x⟩ : Nonempty X := by
      by_contra no
      let : IsEmpty X := not_nonempty_iff.mp no
      have h := hw.total
      simp at h
    exact (r.nn x).trans (r.le x)
  have h := sum_le_sum (s := univ) fun a _ =>
    mul_le_mul_of_nonneg_left (radii_bound hw hs hb r.nn r.le a univ) (hl.nn a)
  simp only [mul_add, sum_add_distrib, ← sum_mul, hl.total, one_mul] at h
  unfold q at h
  rw [single_mean hw k R, double_mean hw k (cost w s R), average_cost] at h
  have bnd := mul_le_mul_of_nonneg_left (average_bonus hw r) (show (0 : ℝ) ≤ k + 1 by positivity)
  rw [← sub_le_iff_le_add, le_div_iff₀ (show 0 < (k : ℝ) + 1 by positivity)]
  linarith only [h,bnd]

end
end MeanTree.Greedy
