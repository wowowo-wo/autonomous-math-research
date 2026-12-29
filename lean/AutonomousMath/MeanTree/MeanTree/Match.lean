import MeanTree.Basic

/-! # Pairing two occurrences of maximum similarity

We compare their rows at an arbitrary external point. When the two labels
are removed, the decrease in the largest entry of the column pays part of
the difference. The remaining charges involve one of the two labels, so no
later step can use the same pair of labels.
-/

namespace MeanTree.Greedy
open Finset
open scoped Classical
noncomputable section

variable {I X : Type} {A T : Finset I} {s : Kernel X} {b : ℝ} {a : I → X}
  {i j : I}

def peak (s : Kernel X) (a : I → X) (A : Finset I) (z : X) : ℝ :=
  (insert 0 (A.image (fun i => s (a i) z))).max' (insert_nonempty _ _)

theorem peak_nn (s : Kernel X) (a : I → X) (A : Finset I) (z : X) :
    0 ≤ peak s a A z := le_max' _ _ (mem_insert_self _ _)

private theorem le_peak (s : Kernel X) (a : I → X) (hi : i ∈ A) (z : X) :
    s (a i) z ≤ peak s a A z :=
  le_max' _ _ (mem_insert_of_mem (mem_image_of_mem (fun i => s (a i) z) hi))

private theorem peak_cases (s : Kernel X) (a : I → X) (A : Finset I) (z : X) :
    peak s a A z = 0 ∨ ∃ i ∈ A, s (a i) z = peak s a A z := by
  rcases mem_insert.mp (max'_mem (insert 0 (A.image fun i => s (a i) z))
    (insert_nonempty _ _)) with eq | mem
  · exact .inl eq
  · exact .inr (mem_image.mp mem)

theorem peak_le (hs : Similar s b) (a : I → X) (A : Finset I) (z : X) :
    peak s a A z ≤ b := by
  rcases peak_cases s a A z with e | ⟨i,_,e⟩
  · rw [e]
    exact (hs.nn z z).trans (hs.le z z)
  · rw [← e]
    exact hs.le _ _

/-- An ordered charge. Each of its three summands has the same expectation
under three independent draws. -/
def charge (s : Kernel X) (x y z : X) : ℝ :=
  2 * defect s x z y + defect s x y z

theorem charge_nn (s : Kernel X) (x y z : X) : 0 ≤ charge s x y z :=
  add_nonneg (mul_nonneg (by norm_num) (defect_nn _ _ _ _)) (defect_nn _ _ _ _)

private theorem diff (hs : Similar s b) (sub : T ⊆ A) (hi : i ∈ A) (j : I)
    (best : ∀ k ∈ T, s (a i) (a k) ≤ s (a i) (a j)) (z : X) :
    s (a i) z - s (a j) z + peak s a T z ≤
      peak s a A z + defect s (a j) z (a i) + ∑ k ∈ T, defect s (a i) (a k) z := by
  have nn (k) (_ : k ∈ T) := defect_nn s (a i) (a k) z
  have cap : min (s (a i) z) (peak s a T z) ≤
      s (a i) (a j) + ∑ k ∈ T, defect s (a i) (a k) z := by
    rcases peak_cases s a T z with e | ⟨k,hk,e⟩
    · rw [e]
      exact (min_le_right _ _).trans (add_nonneg (hs.nn _ _) (sum_nonneg nn))
    · rw [← e]
      have hk' : min (s (a i) z) (s (a k) z) - s (a i) (a k) ≤ defect s (a i) (a k) z :=
        le_max_left _ _
      linarith only [hk', best k hk, single_le_sum nn hk]
  have mid : min (s (a i) (a j)) (s (a i) z) - s (a j) z ≤ defect s (a j) z (a i) := by
    rw [hs.symm (a i) (a j), hs.symm (a i) z]
    exact le_max_left _ _
  have small : min (s (a i) z) (peak s a T z) ≤ min (s (a i) (a j)) (s (a i) z) +
      ∑ k ∈ T, defect s (a i) (a k) z := by
    rw [← min_add_add_right]
    exact le_min cap ((min_le_left _ _).trans (le_add_of_nonneg_right (sum_nonneg nn)))
  have top : max (s (a i) z) (peak s a T z) ≤ peak s a A z := by
    refine max_le (le_peak s a hi z) ?_
    rcases peak_cases s a T z with e | ⟨k,hk,e⟩
    · rw [e]
      exact peak_nn _ _ _ _
    · rw [← e]
      exact le_peak s a (sub hk) z
  linarith only [small, mid, top, max_add_min (s (a i) z) (peak s a T z)]

private theorem double_defect (hs : Similar s b) (x y z : X) :
    2 * defect s x y z ≤ charge s x y z + charge s y x z := by
  have e : defect s y x z = defect s x y z := by
    unfold defect
    rw [hs.symm y x, min_comm]
  unfold charge
  rw [e]
  linarith only [defect_nn s x z y, defect_nn s y z x]

theorem pair_bound (hs : Similar s b) (sub : T ⊆ A) (hi : i ∈ A) (hj : j ∈ A)
    (bi : ∀ k ∈ T, s (a i) (a k) ≤ s (a i) (a j))
    (bj : ∀ k ∈ T, s (a j) (a k) ≤ s (a j) (a i)) (z : X) :
    2 * (|s (a i) z - s (a j) z| + peak s a T z) ≤
      2 * peak s a A z + charge s (a i) (a j) z + charge s (a j) (a i) z +
      ∑ k ∈ T, ((charge s (a i) (a k) z + charge s (a k) (a i) z) +
        (charge s (a j) (a k) z + charge s (a k) (a j) z)) := by
  have rem := sum_le_sum (s := T) fun k _ =>
    add_le_add (double_defect hs (a i) (a k) z) (double_defect hs (a j) (a k) z)
  simp only [sum_add_distrib, ← mul_sum] at rem ⊢
  have ri := sum_nonneg (s := T) fun k _ => defect_nn s (a i) (a k) z
  have rj := sum_nonneg (s := T) fun k _ => defect_nn s (a j) (a k) z
  have ci : 2 * defect s (a i) z (a j) ≤ charge s (a i) (a j) z :=
    le_add_of_nonneg_right (defect_nn _ _ _ _)
  have cj : 2 * defect s (a j) z (a i) ≤ charge s (a j) (a i) z :=
    le_add_of_nonneg_right (defect_nn _ _ _ _)
  rcases le_total (s (a j) z) (s (a i) z) with h|h
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]
    linarith only [rem, rj, cj, charge_nn s (a i) (a j) z, diff hs sub hi j bi z]
  · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr h)]
    linarith only [rem, ri, ci, charge_nn s (a j) (a i) z, diff hs sub hj i bj z]

end
end MeanTree.Greedy
