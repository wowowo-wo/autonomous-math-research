import MeanTree.Metric
import MeanTree.ClipSample
import MeanTree.Fit

/-! # Linear bounds with arbitrary positive weights, including counting measure -/
namespace MeanTree
open Finset
open scoped Classical
noncomputable section
variable {X : Type} [Fintype X] {s d : Kernel X} {D K : ℝ} {w : X → ℝ}

theorem linear_ultra (hd : BoundedMetric d D) (hw : ∀ x, 0 ≤ w x)
    (hk : 0 ≤ K) (mass : ∀ x, 1 ≤ K * w x) :
    ∃ e, BoundedMetric e D ∧ IsUltrametric e ∧
      3 * loss w d e ≤ K * U w d := by
  have diag : ∀ x, complement D d x x = D := by
    intro x
    rw [complement, hd.diag, sub_zero]
  obtain ⟨t,ht,hu,_,bound⟩ := fit_bound hw hd.complement_similar diag hk mass
  obtain ⟨e,he,ue,err⟩ := make_positive hd hw ht hu
  refine ⟨e,he,ue,?_⟩
  rw [triangle_average hd.symm w D]
  change _ ≤ K * (3 * Hyp w (complement D d))
  linarith only [err,bound]

theorem linear_heights (hs : Similar s D) (dom : Dominated s) (hw : ∀ x, 0 ≤ w x)
    (hk : 0 ≤ K) (mass : ∀ x, 1 ≤ K * w x) :
    ∃ u, Similar u D ∧ Ultra u ∧ Dominated u ∧ (∀ x, u x x = s x x) ∧
      loss w s u ≤ K * Hyp w s := by
  let a := sampled s D id
  have ha : Similar a D := sampled_similar hs id
  have hdiag : ∀ x, a x x = D := sampled_diag s D id
  have le (x y z : X) : defect a x y z ≤ defect s x y z := by
    by_cases h : x = y ∨ x = z ∨ y = z
    · rw [zero_repeated ha hdiag h]
      exact defect_nn _ _ _ _
    push Not at h
    simp [defect, a, sampled, h.1, h.2.1, h.2.2]

  have H : Hyp w a ≤ Hyp w s :=
    sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (sum_le_sum fun y _ =>
      mul_le_mul_of_nonneg_left (sum_le_sum fun z _ =>
        mul_le_mul_of_nonneg_left (le x y z) (hw z)) (hw y)) (hw x)
  obtain ⟨t,ht,ut,_,cost⟩ := fit_bound hw ha hdiag hk mass
  refine ⟨clip s t,clip_similar hs ht,clip_ultra hs ht ut,clip_dom s t,clip_diag s t,
    le_trans ?_ (cost.trans (mul_le_mul_of_nonneg_left H hk))⟩
  refine sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (sum_le_sum fun y _ =>
    mul_le_mul_of_nonneg_left ?_ (hw y)) (hw x)
  by_cases h : x = y
  · subst y
    rw [clip_diag, sub_self, abs_zero]
    exact abs_nonneg _
  simpa only [a, sampled, id, h, ↓reduceIte] using clip_error hs dom t x y

theorem linear_tree (hd : BoundedMetric d D) (hw : ∀ x, 0 ≤ w x)
    (hk : 0 ≤ K) (mass : ∀ x, 1 ≤ K * w x) (r : X) :
    ∃ e, TreePseudo e ∧ (∀ x, e x r = d x r) ∧
      3 * loss w d e ≤ 2 * K * triMean w (quartetGap d r) := by
  obtain ⟨u,hu,ul,dom,diag,cost⟩ :=
    linear_heights (hd.product_similar r) (hd.product_dom r) hw hk mass
  obtain ⟨e,he,fix,_,_,eq⟩ := restore_root w hd r hu ul dom diag
  have h : triMean w (quartetGap d r) = 3 * Hyp w (productAt d r) := by
    rw [← cyclic_defect]
    congr 1
    funext x y z
    simp only [prod_defect d hd.symm, quartetGap, gap, add_div]
  refine ⟨e,he,fix,?_⟩
  rw [h,eq]
  linarith only [cost]

end
end MeanTree
