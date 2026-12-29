import MeanTree.Basic

/-! # Vanishing defect and exact agreement on the support -/

namespace MeanTree
open Finset
open scoped Classical

variable {X : Type} [Fintype X] {w : X → ℝ} {s : Kernel X} {b : ℝ}

private theorem supported_zero (hw : Prob w) {f : X → ℝ} (nn : ∀ x, 0 ≤ f x)
    (zero : ∑ x, w x * f x = 0) {x : X} (hx : w x ≠ 0) : f x = 0 := by
  have each := (sum_eq_zero_iff_of_nonneg (s := univ)
    (fun i _ => mul_nonneg (hw.nn i) (nn i))).mp zero
  exact (mul_eq_zero_iff_left hx).mp (each x (mem_univ _))

private theorem supported_ultra (hw : Prob w) (h : Hyp w s = 0)
    {x y z : X} (hx : w x ≠ 0) (hy : w y ≠ 0) (hz : w z ≠ 0) :
    min (s x z) (s y z) ≤ s x y := by
  have nn (a b : X) : 0 ≤ ∑ c, w c * defect s a b c :=
    sum_nonneg fun c _ => mul_nonneg (hw.nn c) (defect_nn _ _ _ _)
  have first := supported_zero hw
    (fun a => sum_nonneg (s := univ) fun b _ => mul_nonneg (hw.nn b) (nn a b)) h hx
  have second := supported_zero hw (nn x) first hy
  have third := supported_zero hw (defect_nn s x y) second hz
  exact sub_nonpos.mp ((le_max_left _ _).trans_eq third)

/-- On triples of positive-mass points each individual defect vanishes.
All remaining entries can be set to zero without affecting the loss. -/
theorem zero_fit (hw : Prob w) (hs : Similar s b) (h : Hyp w s = 0) :
    ∃ u : Kernel X, Similar u b ∧ Ultra u ∧ loss w s u = 0 := by
  let u : Kernel X := fun x y => if w x = 0 ∨ w y = 0 then 0 else s x y
  have nonneg (x y) : 0 ≤ u x y := by
    unfold u
    split
    · exact le_rfl
    · exact hs.nn _ _
  refine ⟨u, ⟨?_, nonneg, ?_⟩, ?_, ?_⟩
  · intro x y
    simp only [u, or_comm (a := w x = 0) (b := w y = 0), hs.symm x y]
  · intro x y
    unfold u
    split
    · exact (hs.nn x y).trans (hs.le _ _)
    · exact hs.le _ _
  · intro x y z
    by_cases hx : w x = 0
    · exact (min_le_left _ _).trans (by simp [u, hx])
    by_cases hy : w y = 0
    · exact (min_le_right _ _).trans (by simp [u, hy])
    by_cases hz : w z = 0
    · exact (min_le_left _ _).trans (by simpa [u, hz] using nonneg x y)
    simpa [u, hx, hy, hz] using supported_ultra hw h hx hy hz
  · refine sum_eq_zero fun x _ => ?_
    by_cases hx : w x = 0
    · simp [hx]
    refine mul_eq_zero_of_right _ (sum_eq_zero fun y _ => ?_)
    by_cases hy : w y = 0 <;> simp [u, hx, hy]

end MeanTree
