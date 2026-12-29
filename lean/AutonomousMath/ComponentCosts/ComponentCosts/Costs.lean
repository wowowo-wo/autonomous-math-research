import ComponentCosts.Dichotomy

namespace ComponentCosts.Observations.Input

open Gadget Module
open scoped Classical

variable {μ : ℝ}

theorem budget_iff_test (P : Input 1) (hμ : 1 ≤ μ) (K : Type) [Field K] (d r : ℕ) :
    letI := P.metric
    P.Budget hμ K d r ↔ Test P.R dist (μ*μ) K d r := by
  let := P.metric
  let := P.fin
  change QuotientBudget P.R (components P.R P.loc K d) hμ r ↔ _
  rw [component_budget P.R P.loc K d P.point P.singleton hμ r,
    test_iff_timed P.R P.loc K d r (one_le_mul_of_one_le_of_one_le hμ hμ)]

private theorem test_exists {X I : Type} [MetricSpace X] [Fintype I] [Fintype X]
    (R : I → Set X) {q : ℝ} (hq : 1 ≤ q) (K : Type) [Field K] (d : ℕ) :
    ∃ r, Test R dist q K d r := by
  let L := (i : I) × (↥(R i) × ↥(R i) × Fin (finrank K (Fin d → K)))
  let b := finBasis K (Fin d → K)
  let j : L → I := fun l => l.1
  let s : L → ℝ := fun l => dist l.2.1.val l.2.2.1.val
  let v : L → X → Fin d → K := fun l => delta l.2.1.val l.2.2.1.val (b l.2.2.2)
  refine ⟨Fintype.card L, L, inferInstance, j, s, v, le_rfl, fun _ => dist_nonneg, ?_, ?_⟩
  · intro l P h
    exact h _ l.2.1.property _ l.2.2.1.property le_rfl (b l.2.2.2)
  · intro i x hx y hy w P h
    let F := LinearMap.single K (fun _ : X => Fin d → K) x -
      LinearMap.single K (fun _ : X => Fin d → K) y
    have le : Submodule.span K (Set.range b) ≤ P.comap F := by
      apply Submodule.span_le.mpr
      rintro _ ⟨t, rfl⟩
      exact h ⟨i,⟨x,hx⟩,⟨y,hy⟩,t⟩ Set.Subset.rfl
        (le_mul_of_one_le_left dist_nonneg hq)
    rw [b.span_eq] at le
    exact le (show w ∈ (⊤ : Submodule K (Fin d → K)) from trivial)

theorem budget_exists (P : Input 1) (hμ : 1 ≤ μ) (K : Type) [Field K] (d : ℕ) :
    ∃ r, P.Budget hμ K d r := by
  let := P.metric
  let := P.fin
  let := Fintype.ofEquiv (Fin P.m) (P.loc.trans (Equiv.prodUnique P.X (Fin 1)))
  obtain ⟨r,h⟩ := test_exists P.R (one_le_mul_of_one_le_of_one_le hμ hμ) K d
  exact ⟨r, (budget_iff_test P hμ K d r).mpr h⟩

theorem budget_mono (P : Input 1) (hμ : 1 ≤ μ) (K : Type) [Field K] (d : ℕ)
    {r s : ℕ} (le : r ≤ s) (h : P.Budget hμ K d r) : P.Budget hμ K d s := by
  obtain ⟨L,fin,j,t,v,cost,rest⟩ := (budget_iff_test P hμ K d r).mp h
  exact (budget_iff_test P hμ K d s).mpr ⟨L,fin,j,t,v,cost.trans le,rest⟩

noncomputable def cost (P : Input 1) (hμ : 1 ≤ μ) (K : Type) [Field K] (d : ℕ) : ℕ :=
  Nat.find (budget_exists P hμ K d)

theorem cost_le (P : Input 1) (hμ : 1 ≤ μ) (K : Type) [Field K] (d r : ℕ) :
    P.cost hμ K d ≤ r ↔ P.Budget hμ K d r :=
  ⟨fun h => budget_mono P hμ K d h (Nat.find_spec (budget_exists P hμ K d)),
    fun h => Nat.find_min' (budget_exists P hμ K d) h⟩

end ComponentCosts.Observations.Input
