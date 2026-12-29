import MeanTree.Cap
import MeanTree.Zero
import MeanTree.Metric

/-! # Square root bounds for similarities and distances -/

namespace MeanTree
noncomputable section
open scoped Classical
open Finset

variable {X I : Type} [Fintype X] [Fintype I]
  {w : X → ℝ} {s : Kernel X} {b : ℝ} {f : X → I}
  {m : I → ℝ} {q : I → X → ℝ}

theorem fit_sqrt (hw : Prob w) (hs : Similar s b) :
    ∃ t, Similar t b ∧ Ultra t ∧ loss w s t ≤ 198 * Real.sqrt (b * Hyp w s) := by
  obtain ⟨nn,bd⟩ := hyp_bounds hw hs
  rcases nn.eq_or_lt with h|h
  · obtain ⟨t,ht,hu,e⟩ := zero_fit hw hs h.symm
    exact ⟨t,ht,hu,by simp [e, ← h]⟩
  obtain ⟨k,hk,_,cost⟩ := choose_size h bd
  obtain ⟨C,_,f,_,v,hv,hu,fit⟩ := fit_cells hw hs hk
  exact ⟨lifted f v, ⟨fun x y => hv.symm _ _, fun x y => hv.nn _ _, fun x y => hv.le _ _⟩,
    fun x y z => hu (f x) (f y) (f z), fit.trans cost⟩

variable {d : Kernel X} {D : ℝ}

theorem ultrametric (hw : Prob w) (hd : BoundedMetric d D) :
    ∃ e, BoundedMetric e D ∧ IsUltrametric e ∧
      loss w d e ≤ 198 * Real.sqrt (D * (U w d / 3)) :=
  ultrametric_fit hw hd (fit_sqrt hw hd.complement_similar)

theorem rooted (hw : Prob w) (hd : BoundedMetric d D) (r : X) :
    ∃ e, TreePseudo e ∧ (∀ x, e x r = d x r) ∧
      Similar (productAt e r) D ∧ Ultra (productAt e r) ∧
      loss w d e ≤ 396 * Real.sqrt (D * Hyp w (productAt d r)) :=
  tree_fit_at hw hd r (fit_sqrt hw (hd.product_similar r))

theorem four_point (hw : Prob w) (hd : BoundedMetric d D) :
    ∃ r e, TreePseudo e ∧ (∀ x, e x r = d x r) ∧
      Similar (productAt e r) D ∧ Ultra (productAt e r) ∧
      loss w d e ≤ 396 * Real.sqrt (D * (A w d / 3)) :=
  tree_fit hw hd (fun r => fit_sqrt hw (hd.product_similar r))

end
end MeanTree
