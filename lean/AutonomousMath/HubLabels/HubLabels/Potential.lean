import HubLabels.Pay
import Mathlib.Tactic.Positivity

/-! A price potential capped by twice each vertex's demand. -/
namespace HubLabels
open Finset
variable {V : Type*} {c w d : V → ℝ} {N A B S : Finset V}

theorem price_nonneg (hc : ∀ x, 0 < c x) (U : Finset V) : 0 ≤ price c U :=
  sum_nonneg fun v _ => (hc v).le

noncomputable def potential (c w d : V → ℝ) (N : Finset V) :=
  ∑ v ∈ N,c v * min (price w N) (2*d v)

variable [DecidableEq V]

private theorem side_save (hc : ∀ x, 0 < c x) (hw : ∀ x, 0 < w x)
    (u : B ⊆ N) (a : price w B ≤ price w A) :
    (price w N - price w A) * price c (B ∩ heavy d w N) + potential c w d B ≤
    ∑ v ∈ B, c v * min (price w N) (2*d v) := by
  have filter_eq : B ∩ heavy d w N = B.filter fun x => price w N ≤ 2*d x := by
    ext v
    simp only [mem_inter,heavy,mem_filter]
    exact ⟨fun h => ⟨h.1,h.2.2⟩,fun h => ⟨h.1,u h.1,h.2⟩⟩
  rw [filter_eq]
  unfold price potential
  rw [sum_filter,mul_sum,← sum_add_distrib]
  apply sum_le_sum
  intro v _
  change (price w N - price w A) * (if price w N ≤ 2*d v then c v else 0) +
    c v * min (price w B) (2*d v) ≤ c v * min (price w N) (2*d v)
  split
  next h =>
    rw [min_eq_left h]
    have t := mul_le_mul_of_nonneg_left ((min_le_left (price w B) (2*d v)).trans a) (hc v).le
    linarith
  next =>
    rw [mul_zero,zero_add]
    exact mul_le_mul_of_nonneg_left (min_le_min_right _ (price_mono hw u)) (hc v).le

private theorem cut_save (hc : ∀ x, 0 < c x) (hw : ∀ x, 0 < w x)
    (hd : ∀ x, 0 ≤ d x) (S N A : Finset V) :
    (price w N - price w A) * price c (S ∩ heavy d w N) ≤
    ∑ v ∈ S, c v * min (price w N) (2*d v) := by
  let Y := heavy d w N
  have le : (price w N - price w A) * price c (S ∩ Y) ≤
      ∑ v ∈ S ∩ Y, c v * min (price w N) (2*d v) := by
    rw [mul_comm]
    unfold price
    rw [sum_mul]
    refine sum_le_sum fun v hv => ?_
    change c v * (price w N - price w A) ≤ c v * min (price w N) (2*d v)
    rw [min_eq_left (mem_filter.mp (mem_inter.mp hv).2).2]
    exact mul_le_mul_of_nonneg_left (sub_le_self _ (price_nonneg hw _)) (hc _).le
  exact le.trans (sum_le_sum_of_subset_of_nonneg inter_subset_left fun v _ _ =>
    mul_nonneg (hc v).le (le_min (price_nonneg hw _) (mul_nonneg (by norm_num) (hd v))))

theorem Split.save {G : SimpleGraph V} {r : Rank V} (h : Split G r N A B S)
    (hc : ∀ x, 0 < c x) (hw : ∀ x, 0 < w x) (hd : ∀ x, 0 ≤ d x)
    (big : price w B ≤ price w A) :
    (price w N - price w A) * price c (heavy d w N) +
      potential c w d A + potential c w d B ≤ potential c w d N := by
  let Y := heavy d w N
  have sub : Y ⊆ N := filter_subset _ _
  have cover : Y = S ∩ Y ∪ (A ∩ Y ∪ B ∩ Y) := by
    rw [← union_inter_distrib_right,← union_inter_distrib_right,← h.cover,inter_eq_right.mpr sub]
  have da : Disjoint (S ∩ Y) (A ∩ Y ∪ B ∩ Y) :=
    h.ds.mono inter_subset_left (union_subset_union inter_subset_left inter_subset_left)
  have db : Disjoint (A ∩ Y) (B ∩ Y) := h.sides.mono inter_subset_left inter_subset_left
  have add : price c (heavy d w N) =
      price c (S ∩ Y) + (price c (A ∩ Y) + price c (B ∩ Y)) := by
    change price c Y = _
    conv => lhs; rw [cover]
    unfold price
    rw [sum_union da,sum_union db]
  have dec : potential c w d N = (∑ v ∈ S, c v * min (price w N) (2*d v)) +
      ((∑ v ∈ A, c v * min (price w N) (2*d v)) +
       (∑ v ∈ B, c v * min (price w N) (2*d v))) := by
    rw [← sum_union h.sides,← sum_union h.ds,← h.cover]
    rfl
  have left : A ⊆ N := subset_union_left.trans (h.inside.2.trans sdiff_subset)
  have right : B ⊆ N := subset_union_right.trans (h.inside.2.trans sdiff_subset)
  rw [dec,add]
  unfold Y
  linarith only [cut_save hc hw hd S N A,
    side_save (d := d) hc hw left (le_refl _),side_save (d := d) hc hw right big]

end HubLabels
