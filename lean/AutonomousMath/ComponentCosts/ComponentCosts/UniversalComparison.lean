import ComponentCosts.Comparison

namespace ComponentCosts.Observations

open Module Slots Systems

variable {μ ρ : ℝ} {S : Set ℝ} {K L : Type} [Field K] [Field L] {d e : ℕ}

private theorem linear_equal {P : Input 1} {hμ : 1 ≤ μ}
    (h : P.linearCost hμ) (K L : Type) [Field K] [Field L] (d e : ℕ) :
    e * P.cost hμ K d = d * P.cost hμ L e := by
  obtain ⟨n,h⟩ := h
  have eq (F : Type) [Field F] (a : ℕ) : P.cost hμ F a = n*a := by
    have iff (r : ℕ) := (P.cost_le hμ F a r).trans (h F a r)
    exact le_antisymm ((iff _).mpr le_rfl) ((iff _).mp le_rfl)
  rw [eq,eq]
  ac_rfl

/-- A geometric obstruction is necessary and sufficient for any failure
of matrix transfer to be detectable by a cost inequality. -/
theorem universal_comparison (hμ : 1 ≤ μ) (hρ : 1 ≤ ρ) (hd : 0 < d) (he : 0 < e) :
    (∀ P : Input 1, P.onScales S → P.resolved ρ →
      e * P.cost hμ K d ≤ d * P.cost hμ L e) ↔
      (¬LocalObstruction S (μ*μ) ρ) ∨ Transfers L e K d := by
  constructor
  · intro all
    by_cases bad : LocalObstruction S (μ*μ) ρ
    · exact Or.inr ((comparison_iff hμ hρ bad hd he).mp fun P a b _ _ => all P a b)
    exact Or.inl bad
  · rintro (no|tr) P a b
    · exact (linear_equal ((local_dichotomy S hμ hρ).mp no P a b) K L d e).le
    exact compare_of_transfer hμ he tr P

/-- All scalar systems transfer in both directions only if the
characteristics agree. Two fixed fields already test the geometric cutoff. -/
theorem local_field_test (hμ : 1 ≤ μ) (hρ : 1 ≤ ρ) (hd : 0 < d) :
    (¬ LocalObstruction S (μ*μ) ρ) ↔
      ∀ P : Input 1, P.onScales S → P.resolved ρ → P.strongTriangle →
        P.closedRanges → P.cost hμ ℚ d = P.cost hμ (ZMod 2) d := by
  constructor
  · intro no P a b _ _
    exact Nat.eq_of_mul_eq_mul_left hd
      (linear_equal ((local_dichotomy S hμ hρ).mp no P a b) ℚ (ZMod 2) d d)
  intro eq bad
  have tr : ScalarTransfer (ZMod 2) ℚ :=
    ((equality_iff hμ hρ bad hd hd).mp
      (fun P a b c g => congrArg (d * ·) (eq P a b c g))).2.1
  have sol : HasSolution (ZMod 2) (fun _ : Unit => Expr.const (α := Unit) 2)
      (fun _ => Expr.const 0) := ⟨fun _ => 0,fun _ => by
        change ((2 : ℤ) : ZMod 2) = ((0 : ℤ) : ZMod 2)
        decide⟩
  obtain ⟨v,h⟩ := tr _ _ _ _ sol
  have hr := h ()
  norm_num [value] at hr

/-- The general real-rate classification remains exact on the restricted
family, even with both geometric restrictions on the realizing space. -/
theorem local_common_rate_iff (hμ : 1 ≤ μ) (hρ : 1 ≤ ρ)
    (bad : LocalObstruction S (μ*μ) ρ)
    (D : ∀ (F : Type), [Field F] → ℕ → Prop) :
    (∃ (P : Input 1) (s : ℝ), P.onScales S ∧ P.resolved ρ ∧
      P.strongTriangle ∧ P.closedRanges ∧
      ∀ (F : Type) [Field F], P.rate hμ F = s ∧
        ∀ a : ℕ, 0 < a → (a ∈ P.attaining hμ F ↔ D F a)) ↔
    (∃ (α β : Type) (_ : Finite α) (_ : Finite β) (p q : β → Expr α),
      ∀ (F : Type) [Field F] (a : ℕ), 0 < a → (D F a ↔ Systems.Solves F a p q)) := by
  constructor
  · rintro ⟨P,s,within,_,_,_,law⟩
    obtain ⟨a,ha,b,hb,c,hc,t,_⟩ := bad
    exact (common_rate_iff hμ (S := S) ⟨a,ha,b,hb,c,hc,t⟩ D).mp ⟨P,s,within,law⟩
  · intro eq
    obtain ⟨P,n,within,res,tri,closed,_,law⟩ := (local_profile_iff hμ hρ bad D).mpr eq
    exact ⟨P,n,within,res,tri,closed,law⟩

end ComponentCosts.Observations
