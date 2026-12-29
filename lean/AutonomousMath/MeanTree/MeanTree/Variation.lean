import MeanTree.Average

/-! # Variation of two representatives of the same cell -/

namespace MeanTree
noncomputable section
open scoped Classical
open Finset

variable {X I : Type} [Fintype X] [Fintype I]
  {w : X → ℝ} {s : Kernel X} {b : ℝ} {f : X → I}
  {m : I → ℝ} {q : I → X → ℝ}

def variation (w : X → ℝ) (s : Kernel X) (m : I → ℝ) (q : I → X → ℝ) : ℝ :=
  av m fun i => av (q i) fun x => av (q i) fun y => Q w s x y

theorem variation_le (hw : Prob w) (s : Kernel X) (hm : ∀ i, 0 < mass w f i) (c : I → X) :
    variation w s (mass w f) (condLaw w f) ≤ 2 * av w (fun x => Q w s x (c (f x))) := by
  let q := condLaw w f
  have hq := cond_prob hw hm
  have h : ∀ i, av (q i) (fun x => av (q i) fun y => Q w s x y) ≤
      2 * av (q i) (fun x => Q w s x (c i)) := by
    intro i
    calc
      _ ≤ av (q i) (fun x => av (q i) fun y => Q w s x (c i) + Q w s y (c i)) := by
        refine av_le (hq i) fun x => av_le (hq i) fun y => ?_
        unfold Q
        rw [← sum_add_distrib]
        refine sum_le_sum fun z _ => ?_
        rw [← mul_add, abs_sub_comm (s y z) (s (c i) z)]
        exact mul_le_mul_of_nonneg_left (abs_sub_le _ _ _) (hw.nn z)
      _ = _ := by
        simp only [av_add, av_const (hq i), q, two_mul]
  refine (av_le (mass_law hw f) h).trans_eq ?_
  rw [av_mul]
  exact congrArg (2 * ·) (disintegrate hm (fun i x => Q w s x (c i)))

end
end MeanTree
