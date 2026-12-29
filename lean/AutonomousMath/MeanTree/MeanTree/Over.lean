import MeanTree.Replace

/-! # Expected cost of lowering the diagonal heights -/

namespace MeanTree
noncomputable section
open scoped Classical
open Finset

variable {X I : Type} [Fintype X] [Fintype I]
  {w : X → ℝ} {s : Kernel X} {b : ℝ} {f : X → I}
  {m : I → ℝ} {q : I → X → ℝ}

variable [DecidableEq I]

theorem over_pair (hq : ∀ i, Prob (q i)) (s : Kernel X) (i j : I) :
    draw q (fun R T => over s R T i j) ≤
    av (q i) fun x => av (q i) fun z => av (q j) fun y =>
      defect s x z y + |s x y - s z y| := by
  by_cases h : i = j
  · simp only [draw, over, h, ↓reduceIte, av_const (law_prob hq)]
    exact av_nn (hq j) fun x => av_nn (hq j) fun z => av_nn (hq j) fun y =>
      add_nonneg (defect_nn _ _ _ _) (abs_nonneg _)
  let G := fun x y z => max (s x y - s x z) 0
  calc
    _ = av (law q) (fun R => av (q i) (G (R i) (R j))) := by
      simp only [draw, over, h, ↓reduceIte]
      exact av_eq _ fun R => marginal_one hq i (G (R i) (R j))
    _ = av (q i) (fun x => av (q j) fun y => av (q i) (G x y)) :=
      marginal_two hq h (fun x y => av (q i) (G x y))
    _ ≤ _ := by
      refine av_le (hq i) fun x => ?_
      rw [av_flip (q j) (q i)]
      refine av_le (hq i) fun z => av_le (hq j) fun y => ?_
      dsimp [G, defect]
      cases le_total (s x y) (s z y) with
      | inl h' =>
        rw [min_eq_left h']
        exact le_add_of_nonneg_right (abs_nonneg _)
      | inr h' =>
        rw [min_eq_right h', abs_of_nonneg (sub_nonneg.mpr h')]
        exact max_le (by linarith [le_max_left (s z y - s x z) 0])
          (add_nonneg (le_max_right _ _) (sub_nonneg.mpr h'))

omit [DecidableEq I] in
theorem single_cell {k : ℕ} (hm : Prob m) (he : ∀ i, 1 ≤ 2 * (k : ℝ) * m i)
    (hq : ∀ i, Prob (q i)) (mix : ∀ g : X → ℝ, av m (fun i => av (q i) g) = av w g)
    (i : I) (G : X → ℝ) (hG : ∀ z, 0 ≤ G z) :
    av (q i) G ≤ 2 * (k : ℝ) * av w G := by
  rw [← mix]
  calc
    _ ≤ (2 * (k : ℝ) * m i) * av (q i) G :=
      le_mul_of_one_le_left (av_nn (hq i) hG) (he i)
    _ ≤ _ := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left
        (single_le_sum (f := fun j => m j * av (q j) G)
          (fun j _ => mul_nonneg (hm.nn j) (av_nn (hq j) hG)) (mem_univ i)) (by positivity)

theorem over_cost {k : ℕ} (hw : Prob w) (hm : Prob m) (he : ∀ i, 1 ≤ 2 * (k : ℝ) * m i)
    (hq : ∀ i, Prob (q i)) (mix : ∀ g : X → ℝ, av m (fun i => av (q i) g) = av w g)
    (s : Kernel X) :
    draw q (fun R T => av m fun i => av m fun j => over s R T i j) ≤
    2 * (k : ℝ) * Hyp w s + variation w s m q := by
  let F := fun x z y => defect s x z y + |s x y - s z y|
  calc
    _ ≤ av m (fun i => av m fun j => av (q i) fun x => av (q i) fun z => av (q j) (F x z)) := by
      rw [draw_flip]
      refine av_le hm fun i => ?_
      rw [draw_flip]
      exact av_le hm fun j => over_pair hq s i j
    _ = av m (fun i => av (q i) fun x => av (q i) fun z => av w (F x z)) := by
      refine av_eq _ fun i => ?_
      rw [av_flip m (q i)]
      refine av_eq _ fun x => ?_
      rw [av_flip m (q i)]
      exact av_eq _ fun z => mix (F x z)
    _ ≤ av m (fun i => av (q i) fun x =>
          2 * (k : ℝ) * av w (fun z => av w (defect s x z)) + av (q i) (Q w s x)) := by
      refine av_le hm fun i => av_le (hq i) fun x => ?_
      simp only [F, av_add]
      exact add_le_add (single_cell hm he hq mix i (fun z => av w (defect s x z))
        (fun z => av_nn hw (defect_nn s x z))) le_rfl
    _ = _ := by
      simp only [av_add, av_mul, mix]
      rfl

end
end MeanTree
