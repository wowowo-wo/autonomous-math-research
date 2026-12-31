import Rips.Contiguous
import Mathlib.Topology.Homotopy.Basic
import Mathlib.Topology.Algebra.Monoid

namespace Rips
open Classical Finset
noncomputable section
variable {X : Type} [Fintype X]

def Space (K : Finset (Finset X)) : Set (X → ℝ) :=
  {w | (∀ x, 0 ≤ w x) ∧ (∑ x, w x) = 1 ∧ ∃ s ∈ K, ∀ x ∉ s, w x = 0}

def push (f : X → X) (w : X → ℝ) (y : X) : ℝ :=
  ∑ x, if f x = y then w x else 0

theorem push_id (w : X → ℝ) : push id w = w := by
  ext y
  simp [push]

theorem continuous_push (f : X → X) : Continuous (push f) := by
  apply continuous_pi
  intro y
  apply continuous_finsetSum
  intro x _
  by_cases h : f x = y
  · simpa only [ite_eq_left h] using (continuous_apply x : Continuous fun w : X → ℝ => w x)
  · simp only [ite_eq_right h]
    exact continuous_const

theorem push_sum (f : X → X) (w : X → ℝ) : ∑ y, push f w y = ∑ x, w x := by
  unfold push
  rw [sum_comm]
  simp

theorem push_nonneg (f : X → X) {w : X → ℝ} (hw : ∀ x, 0 ≤ w x) (y : X) :
    0 ≤ push f w y := by
  apply sum_nonneg
  intro x _
  split
  · exact hw _
  · exact le_rfl

theorem push_zero (f : X → X) {w : X → ℝ} {s : Finset X}
    (hw : ∀ x ∉ s, w x = 0) {y : X} (hy : y ∉ s.image f) : push f w y = 0 := by
  apply sum_eq_zero
  intro x _
  split
  · rename_i h
    exact hw x fun hx => hy (mem_image.mpr ⟨x,hx,h⟩)
  · rfl

end
end Rips
