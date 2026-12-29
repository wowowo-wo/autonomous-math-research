import ComponentCosts.BudgetEquations
import ComponentCosts.Costs

/-! Independent copies of the birth and demand indices clear a rational
denominator while leaving the ambient block length unchanged. -/

namespace ComponentCosts.Observations

open Module Slots
open scoped Classical

private theorem copies {I J : Type} [Fintype I] {m : ℕ}
    (B : I → Set (Fin m × Fin m)) (T : J → Fin m × Fin m)
    (uses : J → Finset I) (K : Type) [Field K] (d n b r : ℕ)
    (opt : ∀ s, n ≤ s ↔ RelationBudget K d B T uses s) :
    b * n ≤ r ↔ RelationBudget K d
      (fun p : Fin b × I => B p.2) (fun p : Fin b × J => T p.2)
      (fun p => (uses p.2).map (Function.Embedding.sectR p.1 I)) r := by
  constructor
  · intro h
    obtain ⟨A, cost, valid, cover⟩ := (opt n).mp le_rfl
    refine ⟨fun p => A p.2, ?_, fun p => valid p.2, ?_⟩
    · rw [Fintype.sum_prod_type]
      simpa using (Nat.mul_le_mul_left b cost).trans h
    · rintro ⟨t,j⟩
      refine (cover j).trans (iSup_le fun i => iSup_le fun hi => ?_)
      have mem : (t,i) ∈ (uses j).map (Function.Embedding.sectR t I) :=
        Finset.mem_map.mpr ⟨i,hi,rfl⟩
      exact le_iSup₂_of_le (t,i) mem le_rfl
  · rintro ⟨A,cost,valid,cover⟩
    have bound (t : Fin b) : n ≤ ∑ i, (A (t,i)).card := by
      apply (opt _).mpr
      refine ⟨fun i => A (t,i), le_rfl, fun i => valid (t,i), ?_⟩
      intro j
      refine (cover (t,j)).trans (iSup_le fun p => iSup_le fun hp => ?_)
      obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp hp
      exact le_iSup₂_of_le i hi le_rfl
    rw [Fintype.sum_prod_type] at cost
    have tot := Finset.sum_le_sum (s := Finset.univ) (fun t _ => bound t)
    simpa using tot.trans cost

theorem rational_budget (P : Input 1) {μ : ℝ} (hμ : 1 ≤ μ) (a b : ℕ) (_hb : 0 < b) :
    ∃ (α β : Type) (_ : Finite α) (_ : Finite β) (L R : β → Expr α),
      ∀ (K : Type) [Field K] (d : ℕ), b * P.cost hμ K d ≤ a*d ↔
        ∃ v : α → End K (Fin d → K), ∀ i, (L i).eval v = (R i).eval v := by
  let := P.metric
  let := P.fin
  let I := Grade P.R P.loc
  let B := edges P.R P.loc
  let T := fun g : I => g.val.2
  let uses := active P.R P.loc (μ*μ)
  obtain ⟨α,β,fa,fb,L,R,eq⟩ := edge_equations
    (fun p : Fin b × I => B p.2) (fun p : Fin b × I => T p.2)
    (fun p => (uses p.2).map (Function.Embedding.sectR p.1 I)) a
  refine ⟨α,β,fa,fb,L,R,?_⟩
  intro K _ d
  have opt (s : ℕ) : P.cost hμ K d ≤ s ↔ RelationBudget K d B T uses s := by
    rw [P.cost_le]
    change QuotientBudget P.R (components P.R P.loc K d) hμ s ↔ _
    rw [component_budget P.R P.loc K d P.point P.singleton hμ,
      timed_iff P.R P.loc K d P.nonempty (by decide) (mul_self_nonneg μ)]
    rfl
  exact (copies B T uses K d _ b (a*d) opt).trans (eq K d)

end ComponentCosts.Observations
