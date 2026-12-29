import MeanTree.FitExpand

/-! # Paying for the dropped row

The representative can be chosen deterministically. Among the two
rows of a maximal pair, retain the one whose contribution to triples
with two other indices is smaller. Moving the mass to that row can
only decrease those contributions. The triples containing both
indices then suffice to pay for the copied row.
-/

namespace MeanTree.Merge
open Finset
open scoped Classical
noncomputable section

variable {I : Type} {A : Finset I} {x y : I} {w : I → ℝ}
variable {s t : Kernel I} {b K : ℝ}

def kept (w : I → ℝ) (x y : I) (i : I) := if i = x then w x + w y else w i

theorem le_kept (hw : ∀ i, 0 ≤ w i) (x y i : I) : w i ≤ kept w x y i := by
  unfold kept
  split
  · rename_i eq
    subst i
    exact le_add_of_nonneg_right (hw _)
  · exact le_rfl

theorem kept_at (w : I → ℝ) (x y : I) : kept w x y x = w x + w y := by simp [kept]

theorem kept_away (hx : x ∉ A) : avg A (kept w x y) = avg A w := by
  refine agree fun i hi => ?_
  have ne : i ≠ x := fun h => hx (h ▸ hi)
  simp [kept, ne]

private theorem row_bound (hw : ∀ i, 0 ≤ w i) (hs : Similar s b)
    (hx : x ∉ A) (hy : y ∉ A)
    (top : ∀ i ∈ A, s x i ≤ s x y ∧ s y i ≤ s x y)
    (ht : Shape t b (s x y)) :
    row (avg A w) s (expand x y b (s x y) t) y ≤
      both (avg A w) s x y + row (avg A w) s t x := by
  unfold row both avg
  rw [← sum_add_distrib]
  refine sum_le_sum fun i hi => ?_
  have ix : i ≠ x := fun h => hx (h ▸ hi)
  have iy : i ≠ y := fun h => hy (h ▸ hi)
  dsimp only
  rw [expand_copy ht ix iy, gap_max hs (top i hi).1 (top i hi).2,
    abs_sub_comm (s x i) (s y i), ← mul_add]
  exact mul_le_mul_of_nonneg_left (abs_sub_le _ _ _) (hw _)

private theorem error_away (ht : Shape t b (s x y)) (hy : y ∉ A) :
    error (avg A w) s (expand x y b (s x y) t) = error (avg A w) s t := by
  unfold error avg
  refine sum_congr rfl fun i hi => congrArg (w i * ·) (sum_congr rfl fun j hj => ?_)
  have iy : i ≠ y := fun h => hy (h ▸ hi)
  have jy : j ≠ y := fun h => hy (h ▸ hj)
  dsimp only
  rw [expand_fix ht iy jy]

/-- The new pair is exact. For every other pair involving y the
additional loss is bounded by the old row difference. -/
theorem error_expand (hw : ∀ i, 0 ≤ w i) (hs : Similar s b) (hd : ∀ i, s i i = b)
    (hx : x ∉ A) (hy : y ∉ A) (ne : x ≠ y)
    (top : ∀ i ∈ A, s x i ≤ s x y ∧ s y i ≤ s x y)
    (ht : Shape t b (s x y)) :
    error (avg (insert x (insert y A)) w) s (expand x y b (s x y) t) ≤
      error (avg (insert x A) (kept w x y)) s t + 2 * w y * both (avg A w) s x y := by
  have hy' : y ∉ insert x A := by simp [ne.symm, hy]
  have ex := expanded x y ht (hs.nn x y) (hs.le x y)
  have eq : s y x = expand x y b (s x y) t y x :=
    (hs.symm y x).trans (expand_pair ht ne (hs.le _ _)).symm
  have diag : s x x = t x x := (hd _).trans (ht.diag _).symm
  rw [insert_comm x y A, error_insert hy' hs ex.sim ((hd y).trans (ex.diag y).symm),
    error_away ht hy', row_insert hx, eq, sub_self, abs_zero, mul_zero, add_zero,
    error_insert hx hs ht.sim diag, error_insert hx hs ht.sim diag, kept_away hx, kept_at]
  have le := mul_le_mul_of_nonneg_left (row_bound hw hs hx hy top ht)
    (show 0 ≤ 2 * w y by exact mul_nonneg zero_le_two (hw _))
  linarith only [le]

/-- The one-index contributions do not increase. Among triples containing
both indices, the condition on the retained mass pays for the copy. -/
theorem budget (hK : 0 ≤ K) (hw : ∀ i, 0 ≤ w i) (hxw : 1 ≤ K * w x)
    (hs : Similar s b) (hd : ∀ i, s i i = b)
    (hx : x ∉ A) (hy : y ∉ A) (ne : x ≠ y)
    (prefer : through (avg A w) s x ≤ through (avg A w) s y) :
    K * triples (avg (insert x A) (kept w x y)) s + 2 * w y * both (avg A w) s x y ≤
      K * triples (avg (insert x (insert y A)) w) s := by
  have hx' : x ∉ insert y A := by simp [ne, hx]
  rw [triples_insert hx hs hd, kept_away hx, kept_at, triples_insert hx' hs hd,
    triples_insert hy hs hd, through_insert hy hs hd]
  have pos : 0 ≤ both (avg A w) s x y := both_nn fun i _ => hw i
  have first := mul_le_mul_of_nonneg_left prefer (mul_nonneg hK (hw y))
  have second := mul_le_mul_of_nonneg_right hxw
    (mul_nonneg (mul_nonneg zero_le_two (hw y)) pos)
  linarith only [first, second]

end
end MeanTree.Merge
