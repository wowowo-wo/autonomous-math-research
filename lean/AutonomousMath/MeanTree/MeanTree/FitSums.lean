import MeanTree.Basic

/-! # Accounting for a merge

We use unnormalized weighted sums on a set of active indices. Inserting
one index exposes its row contribution to the loss and its contribution
to the ordered triple defect. Inserting a second index isolates the
triples containing both.
-/

namespace MeanTree.Merge
open Finset
open scoped Classical
noncomputable section

variable {I : Type} {A : Finset I} {w : I → ℝ} {x y : I}
variable {s t : Kernel I} {b : ℝ}

abbrev Average (I : Type) := (I → ℝ) → ℝ

def avg (A : Finset I) (w : I → ℝ) : Average I :=
  fun f => ∑ i ∈ A, w i * f i

theorem agree {v : I → ℝ} (h : ∀ i ∈ A, w i = v i) : avg A w = avg A v := by
  funext f
  exact sum_congr rfl fun i hi => congrArg (· * f i) (h i hi)

theorem avg_insert (hx : x ∉ A) (f : I → ℝ) :
    avg (insert x A) w f = avg A w f + w x * f x := by
  rw [avg, sum_insert hx, add_comm]
  rfl

theorem avg_zero : avg A w (fun _ => 0) = 0 := by simp [avg]

private theorem avg_add (f g : I → ℝ) :
    avg A w (fun i => f i + g i) = avg A w f + avg A w g := by
  simp [avg, mul_add, sum_add_distrib]

private theorem avg_mul (c : ℝ) (f : I → ℝ) :
    avg A w (fun i => c * f i) = c * avg A w f := by
  simp only [avg, mul_sum]
  exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

private theorem avg_swap (f : Kernel I) :
    avg A w (fun i => avg A w (fun j => f i j)) =
      avg A w (fun i => avg A w (fun j => f j i)) := by
  simp only [avg, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => ?_
  exact mul_left_comm _ _ _

/-- The total of the three choices of distinguished pair. -/
def gap (s : Kernel I) (x y z : I) : ℝ :=
  defect s x y z + defect s z x y + defect s y z x

def triples (μ : Average I) (s : Kernel I) :=
  μ fun i => μ fun j => μ fun l => defect s i j l

def through (μ : Average I) (s : Kernel I) (x : I) :=
  μ fun i => μ fun j => gap s x i j

def both (μ : Average I) (s : Kernel I) (x y : I) :=
  μ fun z => gap s x y z

def error (μ : Average I) (s t : Kernel I) :=
  μ fun i => μ fun j => |s i j - t i j|

def row (μ : Average I) (s t : Kernel I) (x : I) :=
  μ fun i => |s x i - t x i|

private theorem defect_swap (hs : Similar s b) (x y z : I) :
    defect s x y z = defect s y x z := by
  rw [defect, defect, min_comm, hs.symm x y]

private theorem rep₁ (hs : Similar s b) (hd : ∀ i, s i i = b) (x y : I) :
    defect s x x y = 0 := by
  rw [defect, min_self, hd, max_eq_right (sub_nonpos.mpr (hs.le _ _))]

private theorem rep₂ (hs : Similar s b) (x y : I) : defect s x y x = 0 := by
  rw [defect, max_eq_right (sub_nonpos.mpr ((min_le_right _ _).trans_eq (hs.symm y x)))]

private theorem rep₃ (s : Kernel I) (x y : I) : defect s x y y = 0 := by
  rw [defect, max_eq_right (sub_nonpos.mpr (min_le_left _ _))]

theorem gap_swap (hs : Similar s b) (x y z : I) : gap s x y z = gap s y x z := by
  rw [gap, gap, defect_swap hs x y, defect_swap hs z x, defect_swap hs y z]
  ring

private theorem gap_right (hs : Similar s b) (x y z : I) : gap s x y z = gap s x z y := by
  rw [gap, gap, defect_swap hs x y, defect_swap hs z x, defect_swap hs y z]
  ring

theorem gap_nn (s : Kernel I) (x y z : I) : 0 ≤ gap s x y z :=
  add_nonneg (add_nonneg (defect_nn _ _ _ _) (defect_nn _ _ _ _)) (defect_nn _ _ _ _)

/-- At a maximal pair the gap equals the absolute row difference. -/
theorem gap_max (hs : Similar s b) {z : I} (a : s x z ≤ s x y) (c : s y z ≤ s x y) :
    gap s x y z = |s x z - s y z| := by
  unfold gap defect
  rw [hs.symm z y, hs.symm y x, hs.symm z x, min_eq_left c, min_eq_right a]
  rw [max_eq_right (sub_nonpos.mpr ((min_le_left _ _).trans a))]
  rcases le_total (s x z) (s y z) with h | h
  · rw [max_eq_left (sub_nonneg.mpr h), max_eq_right (sub_nonpos.mpr h),
      abs_of_nonpos (sub_nonpos.mpr h)]
    ring
  · rw [max_eq_right (sub_nonpos.mpr h), max_eq_left (sub_nonneg.mpr h),
      abs_of_nonneg (sub_nonneg.mpr h)]
    ring

theorem triples_insert (hx : x ∉ A) (hs : Similar s b) (hd : ∀ i, s i i = b) :
    triples (avg (insert x A) w) s =
      triples (avg A w) s + w x * through (avg A w) s x := by
  have flip := avg_swap (A := A) (w := w) (fun i j => defect s i x j)
  simp only [triples, avg_insert hx, rep₁ hs hd, rep₂ hs, rep₃, mul_zero, add_zero,
    through, gap, avg_add, avg_mul, avg_zero]
  rw [flip]
  ring

theorem through_insert (hy : y ∉ A) (hs : Similar s b) (hd : ∀ i, s i i = b) :
    through (avg (insert y A) w) s x =
      through (avg A w) s x + 2 * w y * both (avg A w) s x y := by
  have same : gap s x y y = 0 := by
    simp only [gap, rep₁ hs hd, rep₂ hs, rep₃, add_zero]
  simp only [through, avg_insert hy, same, mul_zero, add_zero, both, avg_add, avg_mul,
    gap_right hs x y]
  ring

theorem row_insert (hy : y ∉ A) :
    row (avg (insert y A) w) s t x =
      row (avg A w) s t x + w y * |s x y - t x y| :=
  avg_insert hy _

theorem error_insert (hx : x ∉ A) (hs : Similar s b) (ht : Similar t b)
    (hd : s x x = t x x) :
    error (avg (insert x A) w) s t =
      error (avg A w) s t + 2 * w x * row (avg A w) s t x := by
  have rev (i : I) : |s i x - t i x| = |s x i - t x i| := by rw [hs.symm i x, ht.symm i x]
  simp only [error, row, avg_insert hx, hd, sub_self, abs_zero, mul_zero, add_zero,
    avg_add, avg_mul, rev]
  ring

theorem both_swap (hs : Similar s b) :
    both (avg A w) s x y = both (avg A w) s y x := by
  simp only [both, gap_swap hs x y]

theorem both_nn (hw : ∀ i ∈ A, 0 ≤ w i) :
    0 ≤ both (avg A w) s x y :=
  sum_nonneg fun i hi => mul_nonneg (hw i hi) (gap_nn _ _ _ _)

theorem triples_nn (hw : ∀ i ∈ A, 0 ≤ w i) :
    0 ≤ triples (avg A w) s :=
  sum_nonneg fun i hi => mul_nonneg (hw i hi)
    (sum_nonneg fun j hj => mul_nonneg (hw j hj)
      (sum_nonneg fun l hl => mul_nonneg (hw l hl) (defect_nn _ _ _ _)))

end
end MeanTree.Merge
