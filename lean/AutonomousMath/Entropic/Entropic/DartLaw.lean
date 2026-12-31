import Entropic.Information
import Mathlib.Combinatorics.SimpleGraph.Dart

namespace Entropic
open Finset
noncomputable section

variable {X : Type} [Fintype X] (G : SimpleGraph X) [DecidableRel G.Adj]

/-- Express a law on directed edges in the ambient coordinates of the walk. -/
def dartLift (f : G.Dart → ℝ) (p : X × X) :=
  if h : G.Adj p.1 p.2 then f ⟨p,h⟩ else 0

theorem dartLift_sum (f : G.Dart → ℝ) :
    ∑ p, dartLift G f p = ∑ e, f e := by
  let S := univ.filter fun p : X × X => G.Adj p.1 p.2
  have h : ∀ p ∈ univ, p ∉ S → dartLift G f p = 0 := by
    intro p _ hp
    simp [S] at hp
    simp [dartLift, hp]
  rw [← sum_subset (subset_univ S) h]
  symm
  refine sum_bij (fun e _ => e.toProd) (fun e _ => mem_filter.mpr ⟨mem_univ _,e.adj⟩)
    (fun _ _ _ _ h => SimpleGraph.Dart.ext _ _ h) ?_ ?_
  · intro p hp
    exact ⟨⟨p,(mem_filter.mp hp).2⟩, mem_univ _, rfl⟩
  intro e _
  simp [dartLift]

theorem dartLift_information (f : G.Dart → ℝ) (q n u : ℝ) :
    informationTail (dartLift G f) q n u = informationTail f q n u := by
  unfold informationTail
  rw [← dartLift_sum G]
  refine sum_congr rfl fun p _ => ?_
  by_cases hp : G.Adj p.1 p.2 <;> simp [dartLift,hp]

end
end Entropic
