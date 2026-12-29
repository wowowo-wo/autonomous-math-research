import Hierarchy.Loss
import Hierarchy.Sampling

/-! Bounds for the two exceptional events in the pair test. -/
namespace Hierarchy
open Finset
open scoped Classical
variable {V : Type*} [DecidableEq V]
variable (G : SimpleGraph V) (L : V → Finset V) (w c : V → ℝ) {N W : Finset V}

private theorem add_cost (hc : ∀ i, 0 ≤ c i) (A B : Finset V) :
    price c (A ∪ B) ≤ price c A + price c B :=
  (le_add_of_nonneg_right (price_nn hc (A ∩ B))).trans_eq
    (show price c (A ∪ B) + price c (A ∩ B) = _ from sum_union_inter)

omit [DecidableEq V] in
private theorem flip_sum (f : V → V → ℝ) (N : Finset V) :
    (∑ y ∈ N, w y * ∑ z ∈ N, w z * f y z) = ∑ z ∈ N, w z * ∑ y ∈ N, w y * f y z := by
  simp only [Finset.mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun z _ => sum_congr rfl fun y _ => mul_left_comm _ _ _

theorem cut_cost (hs : Stable G L w c N W) (s : W ⊆ N)
    (hw : ∀ i, 0 ≤ w i) (hc : ∀ i, 0 ≤ c i) :
    (∑ y ∈ N, w y * ∑ z ∈ N, w z * price c (cut G L N W y z)) ≤
      4 * price w N * (mass G L w c N - mass G L w c W) := by
  let a := fun y => price c (lost G L N W y)
  let b := fun y z => price c (second G L N W y z)
  let D := mass G L w c N - mass G L w c W
  let f (y z : V) := a z + b y z
  have bd : (∑ z ∈ N, w z * ∑ y ∈ N, w y * f y z) ≤ 2 * price w N * D := by
    calc
      _ ≤ ∑ z ∈ N, w z * (2 * price w N * a z) := by
        refine sum_le_sum fun z _ => mul_le_mul_of_nonneg_left ?_ (hw z)
        simp only [f, mul_add, sum_add_distrib, ← sum_mul]
        have h : (∑ y ∈ N, w y * b y z) ≤ price w N * a z :=
          test_loss G L w c hs s hw hc z
        unfold price at *
        linarith only [h]
      _ = 2 * price w N * D := by
        have ha : ∑ i ∈ N, w i * a i = D := sum_lost G L w c s (Subset.refl _)
        rw [← ha, Finset.mul_sum]
        exact sum_congr rfl fun _ _ => mul_left_comm _ _ _
  calc
    _ ≤ ∑ y ∈ N, w y * ∑ z ∈ N, w z * (f z y + f y z) := by
      refine sum_le_sum fun y _ => mul_le_mul_of_nonneg_left
        (sum_le_sum fun z _ => mul_le_mul_of_nonneg_left ?_ (hw z)) (hw y)
      change price c ((_ ∪ _) ∪ (_ ∪ _)) ≤ _
      refine (add_cost c hc _ _).trans ((add_le_add (add_cost c hc _ _) (add_cost c hc _ _)).trans ?_)
      change a y + b y z + (a z + b z y) ≤ a y + b z y + (a z + b y z)
      exact le_of_eq (by ring)
    _ ≤ _ := by
      simp only [mul_add, sum_add_distrib]
      rw [flip_sum w f N]
      change _ ≤ 4 * price w N * D
      linarith only [bd]

theorem conflict_cost (hw : ∀ i, 0 ≤ w i) (hl : Light G w W (price w N / 24)) :
    (∑ y ∈ N, w y * ∑ z ∈ N, w z *
      (if ¬Disjoint (cell G W y) (cell G W z) then (1 : ℝ) else 0)) ≤
        (price w N)^2 / 24 := by
  calc
    _ ≤ ∑ y ∈ N, w y * (price w N / 24) := by
      refine sum_le_sum fun y _ => mul_le_mul_of_nonneg_left ?_ (hw y)
      simp only [mul_ite, mul_one, mul_zero, ← sum_filter]
      have hin : N.filter (fun z => ¬Disjoint (cell G W y) (cell G W z)) ⊆ cell G W y :=
        fun _ hz => cell_conflict (mem_filter.mp hz).2
      apply (price_mono hw hin).trans
      by_cases h : y ∈ W
      · exact hl _ (cell_piece G h)
      · rw [cell_off G h, show price w ∅ = 0 from sum_empty]
        exact div_nonneg (price_nn hw N) (by norm_num)
    _ = _ := by rw [← sum_mul]; unfold price; ring

end Hierarchy
