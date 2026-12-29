import ComponentCosts.Vertex
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! A metric independent of the side information. No path subdivision
or shortest-path completion is needed. -/
namespace ComponentCosts.Gadget
open Vertex
open scoped Classical

variable {ι : Type} {q : ℝ}

theorem length_sym (x y : Vertex ι) :
    length q x y = length q y x := by
  simp only [length,eq_comm (a := x) (b := y),or_comm (a := x = hub),
    or_comm (a := arrow x y)]

theorem length_lb (hq : 1 < q) {x y : Vertex ι} (hne : x ≠ y) :
    1 ≤ length q x y := by
  have ha : 1 ≤ min q 2 := le_min hq.le (by norm_num)
  unfold length
  rw [ite_eq_right hne]
  split
  · exact one_le_mul_of_one_le_of_one_le hq.le ha
  · split
    · exact le_rfl
    · exact ha

theorem length_nn (hq : 1 < q) (x y : Vertex ι) :
    0 ≤ length q x y := by
  by_cases h : x = y
  · simp [length,h]
  · exact zero_le_one.trans (length_lb hq h)

/-- This family uses at most three positive distances. -/
theorem spectrum_three (x y : Vertex ι) (h : x ≠ y) :
    length q x y ∈ ({1,min q 2,q*min q 2} : Set ℝ) := by
  unfold length
  rw [ite_eq_right h]
  split
  · simp
  · split <;> simp

theorem length_triangle (hq : 1 < q) (x y z : Vertex ι) :
    length q x z ≤ length q x y + length q y z := by
  by_cases a : x = y
  · subst y
    simp [length]
  by_cases b : y = z
  · subst y
    simp [length]
  by_cases e : x = z
  · rw [e]
    have h : length q z z = 0 := by simp [length]
    rw [h]
    exact add_nonneg (length_nn hq _ _) (length_nn hq _ _)
  by_cases h : x = hub ∨ z = hub
  · rw [length,ite_eq_right e,ite_eq_left h]
    rcases h with hx|hz
    · have g : length q x y = q * min q 2 := by
        rw [length,ite_eq_right a,ite_eq_left (Or.inl hx)]
      rw [g]
      exact le_add_of_nonneg_right (length_nn hq _ _)
    · have g : length q y z = q * min q 2 := by
        rw [length,ite_eq_right b,ite_eq_left (Or.inr hz)]
      rw [g]
      exact le_add_of_nonneg_left (length_nn hq _ _)
  · have u : length q x z ≤ 2 := by
      rw [length,ite_eq_right e,ite_eq_right h]
      split
      · norm_num
      · exact min_le_right _ _
    linarith [length_lb hq a,length_lb hq b]

@[instance_reducible] noncomputable def starMetric (hq : 1 < q) : MetricSpace (Vertex ι) where
  dist := length q
  dist_self x := by simp [length]
  dist_comm := length_sym
  dist_triangle := length_triangle hq
  eq_of_dist_eq_zero := by
    intro x y h
    by_contra e
    have b := length_lb hq e
    change length q x y = 0 at h
    linarith

/-- The star has one fan edge per non-hub vertex and three
additional pairs per message. -/
theorem gadget_sizes (ι : Type) [Fintype ι] [DecidableEq ι] :
    Fintype.card (Vertex ι) = 3 * Fintype.card ι + 2 ∧
    Fintype.card (Pair ι) = 6 * Fintype.card ι + 1 := by
  have hv : Fintype.card (Vertex ι) = 3 * Fintype.card ι + 2 := by
    rw [← Fintype.card_congr (Vertex.proxyTypeEquiv ι)]
    simp only [Fintype.card_sum, Fintype.card_unit]
    omega
  refine ⟨hv, ?_⟩
  have hf : Fintype.card {x : Vertex ι // x ≠ hub} = Fintype.card (Vertex ι) - 1 := by
    simpa only [Fintype.card_subtype_eq] using
      Fintype.card_subtype_compl (fun x : Vertex ι => x = hub)
  rw [← Fintype.card_congr (Pair.proxyTypeEquiv ι)]
  simp only [Fintype.card_sum, hf, hv]
  omega

end ComponentCosts.Gadget
