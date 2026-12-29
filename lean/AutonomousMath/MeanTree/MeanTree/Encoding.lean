import MeanTree.Hierarchy
import MeanTree.Bounds

/-! # Hierarchies with a prescribed size or prescribed heights -/

namespace MeanTree
noncomputable section
open scoped Classical
open Finset

variable {X I : Type} [Fintype X] [Fintype I]
  {w : X → ℝ} {s : Kernel X} {b : ℝ} {f : X → I}
  {m : I → ℝ} {q : I → X → ℝ}

theorem fit_hierarchy (hw : Prob w) (hs : Similar s b) {k : ℕ} (hk : 1 ≤ k) :
    ∃ C : Finset X, ∃ f : X → C, ∃ v : Kernel C, ∃ V : Finset (Set C × ℝ),
    V.card + 1 ≤ 4*k ∧ Represents v V ∧ Similar v b ∧ Ultra v ∧
      loss w s (lifted f v) ≤ 96*b / ((k : ℝ)+1) + 102*(k : ℝ)*Hyp w s := by
  obtain ⟨C,hc,f,_,v,hv,hu,good⟩ := fit_cells hw hs hk
  refine ⟨C,f,v,nodes v univ,?_,represented hv hu,hv,hu,good⟩
  obtain ⟨x,_⟩ := av_exists hw w
  have h := nodes_size hv hu univ ⟨f x,mem_univ _⟩
  rw [card_univ, Fintype.card_coe] at h
  omega

theorem prescribed (hw : Prob w) (hs : Similar s b) (dom : Dominated s) :
    ∃ u, Similar u b ∧ Ultra u ∧ Dominated u ∧ (∀ x, u x x = s x x) ∧
      loss w s u ≤ 198*Real.sqrt (b*Hyp w s) :=
  fit_heights hw hs dom (fit_sqrt hw hs)

end
end MeanTree
