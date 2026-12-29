import MeanTree.ClipSample
import MeanTree.Fit
import MeanTree.MetricCore

/-! # Fitting a representative table with prescribed heights

The off-diagonal entries come from a single draw R. The height at i
uses a second representative T at i. An excess above either endpoint
height is charged to that endpoint, and the diagonal is fitted exactly.
-/

namespace MeanTree
open Finset
open scoped Classical

private theorem cap_error (a t h g : ℝ) :
    |a - min (min h g) t| ≤ |a - t| + max (a - h) 0 + max (a - g) 0 := by
  have x := le_max_right (a - h) 0
  have y := le_max_right (a - g) 0
  have z := abs_nonneg (a - t)
  rw [abs_le]
  constructor
  · linarith [neg_le_abs (a - t), min_le_right (min h g) t]
  · rw [sub_le_comm]
    refine le_min (le_min ?_ ?_) ?_
    · linarith [le_max_left (a - h) 0]
    · linarith [le_max_left (a - g) 0]
    · linarith [le_abs_self (a - t)]

variable {X I : Type} [DecidableEq I] {s : Kernel X} {b : ℝ}

private theorem clip_entry (hs : Similar s b) (R T : I → X) (t : Kernel I) (i j : I) :
    |table s R T i j - clip (table s R T) t i j| ≤
      |sampled s b R i j - t i j| + over s R T i j + over s R T j i := by
  by_cases eq : i = j
  · subst j
    rw [clip_diag, sub_self, abs_zero]
    simp [over]
  simp only [clip, table, over, sampled, eq, Ne.symm eq, ↓reduceIte, hs.symm (R j) (R i)]
  exact cap_error _ _ _ _

variable [Fintype I] {m : I → ℝ}

private theorem clip_loss (hm : Prob m) (hs : Similar s b) (R T : I → X) (t : Kernel I) :
    loss m (table s R T) (clip (table s R T) t) ≤
      loss m (sampled s b R) t + 2 * (∑ i, m i * ∑ j, m j * over s R T i j) := by
  have same : (∑ i, m i * ∑ j, m j * over s R T j i) =
      ∑ i, m i * ∑ j, m j * over s R T i j := by
    simp only [mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm _ _ _
  calc
    _ ≤ ∑ i, m i * ∑ j, m j *
        (|sampled s b R i j - t i j| + over s R T i j + over s R T j i) :=
      sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
        (sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (clip_entry hs R T t i j) (hm.nn j))
        (hm.nn i)
    _ = _ := by
      simp only [loss, mul_add, sum_add_distrib]
      rw [same]
      ring

/-- Fit the table with constant diagonal and then restore the actual
heights. The two endpoint charges have equal weighted sums. -/
theorem clip_fit {k : ℕ} (hm : Prob m) (hs : Similar s b)
    (heavy : ∀ i, 1 ≤ 2 * (k : ℝ) * m i) (R T : I → X) :
    ∃ v : Kernel I, Similar v b ∧ Ultra v ∧
      loss m (table s R T) v ≤ 2 * (k : ℝ) * Hyp m (sampled s b R) +
        2 * (∑ i, m i * ∑ j, m j * over s R T i j) := by
  obtain ⟨t, ht, ul, _, err⟩ := fit hm (sampled_similar hs R) (sampled_diag s b R) heavy
  have ha := table_similar hs R T
  exact ⟨clip (table s R T) t, clip_similar ha ht, clip_ultra ha ht ul,
    (clip_loss hm hs R T t).trans (add_le_add err le_rfl)⟩

end MeanTree
