import ComponentCosts.Costs
import ComponentCosts.BallTree

namespace ComponentCosts.Observations

open Gadget Module
open scoped Classical

/-- Each tree edge needs only a basis of its coefficient block.
Differences along paths then supply the remaining demands. -/
theorem tree_upper {μ : ℝ} (P : Input 1) (hμ : 1 ≤ μ) (K : Type) [Field K] (d : ℕ)
    (tree : letI := P.metric; HasTree P.R (P.m - 1)) :
    P.cost hμ K d ≤ (P.m - 1)*d := by
  let := P.metric
  obtain ⟨L, fin, x, y, j, card, inside, cover⟩ := tree
  apply (P.cost_le hμ K d _).mpr
  apply (P.budget_iff_test hμ K d _).mpr
  let B := Pi.basisFun K (Fin d)
  refine ⟨L × Fin d, inferInstance, fun l => j l.1, fun l => dist (x l.1) (y l.1),
    fun l => delta (x l.1) (y l.1) (B l.2), ?_, fun _ => dist_nonneg, ?_, ?_⟩
  · rw [Fintype.card_prod, Fintype.card_fin]
    exact Nat.mul_le_mul_right d card
  · intro l Q h
    exact h _ (inside l.1).1 _ (inside l.1).2 le_rfl _
  · intro i a ha b hb w Q h
    let E (u v : P.X) := delta u v w ∈ Q
    have eq : Equivalence E := by
      constructor
      · intro u
        simp [E, delta]
      · intro u v hu
        simpa only [E, delta, neg_sub] using Q.neg_mem hu
      · intro u v z hu hv
        simpa only [E, delta, sub_add_sub_cancel] using Q.add_mem hu hv
    apply cover i a ha b hb E eq
    intro l hj ht
    let F := LinearMap.single K (fun _ : P.X => Fin d → K) (x l) -
      LinearMap.single K (fun _ : P.X => Fin d → K) (y l)
    have le : Submodule.span K (Set.range B) ≤ Q.comap F := by
      apply Submodule.span_le.mpr
      rintro _ ⟨k,rfl⟩
      exact h (l,k) hj (ht.trans (le_mul_of_one_le_left dist_nonneg
        (one_le_mul_of_one_le_of_one_le hμ hμ)))
    rw [B.span_eq] at le
    exact le (show w ∈ (⊤ : Submodule K (Fin d → K)) from trivial)

end ComponentCosts.Observations
