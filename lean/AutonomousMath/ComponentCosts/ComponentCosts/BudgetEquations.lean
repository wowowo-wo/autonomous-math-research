import ComponentCosts.Input

namespace ComponentCosts.Observations

open Module Slots
open scoped Classical

theorem edge_equations {I J : Type} [Fintype I] [Fintype J] {m : ℕ}
    (B : I → Set (Fin m × Fin m)) (T : J → Fin m × Fin m)
    (uses : J → Finset I) (a : ℕ) :
    ∃ (α β : Type) (_ : Finite α) (_ : Finite β) (L R : β → Expr α),
      ∀ (K : Type) [Field K] (d : ℕ),
        RelationBudget K d B T uses (a*d) ↔
          ∃ v : α → End K (Fin d → K), ∀ i, (L i).eval v = (R i).eval v := by
  let p := Fintype.card (Fin m × Fin m)
  have birth (i : I) : ∃ H : Fin m → Fin p → ℤ, ∀ (K : Type) [Field K] (d : ℕ),
      LinearMap.range (repeated K (Fin d → K) H) = edgeSpan K (Fin d → K) (B i) :=
    ⟨_, fun K _ d => span_columns K (Fin d → K) (B i)⟩
  have target (j : J) : ∃ M : Fin m → Fin 1 → ℤ, ∀ (K : Type) [Field K] (d : ℕ),
      LinearMap.range (repeated K (Fin d → K) M) =
        LinearMap.range (difference K (Fin d → K) (T j).1 (T j).2) :=
    ⟨_, fun K _ d => target_columns K (Fin d → K) (T j)⟩
  choose H hH using birth
  choose M hM using target
  refine ⟨Entry I J m p 1 a, Slots.Test I J m 1 a, inferInstance, inferInstance,
    lhs H uses a 1, rhs M I p a, ?_⟩
  intro K _ d
  have dim : finrank K (Fin a → Fin d → K) = a*d := by
    rw [finrank_pi_fintype]
    simp
  rw [encode_iff H M uses a K (Fin d → K), dim, affordable_iff_generators]
  simp only [RelationBudget, hH, hM]

theorem budget_equations {b : ℕ} {μ : ℝ} (P : Input b) (hb : 0 < b)
    (hμ : 1 ≤ μ) (a : ℕ) :
    ∃ (α β : Type) (_ : Finite α) (_ : Finite β) (L R : β → Expr α),
      ∀ (K : Type) [Field K] (d : ℕ), P.Budget hμ K d (a*d) ↔
        ∃ v : α → End K (Fin d → K), ∀ i, (L i).eval v = (R i).eval v := by
  let := P.metric
  let := P.fin
  obtain ⟨α, β, ha, hb', L, R, eq⟩ :=
    edge_equations (edges P.R P.loc) (fun g : Grade P.R P.loc => g.val.2)
      (active P.R P.loc (μ*μ)) a
  refine ⟨α, β, ha, hb', L, R, ?_⟩
  intro K _ d
  change QuotientBudget P.R (components P.R P.loc K d) hμ (a*d) ↔ _
  rw [component_budget P.R P.loc K d P.point P.singleton hμ,
    timed_iff P.R P.loc K d P.nonempty hb (mul_self_nonneg μ)]
  exact eq K d

end ComponentCosts.Observations
