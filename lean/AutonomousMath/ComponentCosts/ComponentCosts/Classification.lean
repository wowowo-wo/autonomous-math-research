import ComponentCosts.Arithmetic
import ComponentCosts.RatesMetric
import ComponentCosts.BudgetEquations

/-! Uniform classification of attainment across coefficient fields. -/

namespace ComponentCosts.Observations

open Module Slots
open scoped Classical

variable {μ : ℝ} {S : Set ℝ}

theorem rate_of_gap (P : Input 1) (hμ : 1 ≤ μ) (K : Type) [Field K] (n : ℕ)
    (bounds : ∀ d : ℕ, 0 < d → n*d ≤ P.cost hμ K d ∧ P.cost hμ K d ≤ n*d+1) :
    P.rate hμ K = n := by
  apply le_antisymm
  · apply le_of_forall_pos_le_add
    intro ε hε
    obtain ⟨i,hi⟩ := exists_nat_one_div_lt hε
    have hp : 0 < i + 1 := Nat.succ_pos i
    refine (P.rate_le hμ K hp).trans ?_
    have hh : (0 : ℝ) < ↑(i+1 : ℕ) := Nat.cast_pos.mpr hp
    apply le_trans (div_le_div_of_nonneg_right
      ((Nat.cast_le (α := ℝ)).mpr (bounds _ hp).2) hh.le)
    have hn : (↑i+1 : ℝ) ≠ 0 := (by exact_mod_cast hp : (0 : ℝ) < i+1).ne'
    simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_one]
    rw [add_div, mul_div_cancel_right₀ _ hn]
    exact add_le_add_right hi.le _
  · apply le_csInf
    · exact ⟨_,1,Nat.one_pos,rfl⟩
    · rintro x ⟨d,hd,rfl⟩
      apply (le_div_iff₀ (Nat.cast_pos.mpr hd : (0 : ℝ) < d)).mpr
      exact_mod_cast (bounds d hd).1

theorem attaining_iff_budget (P : Input 1) (hμ : 1 ≤ μ) (K : Type) [Field K]
    {n : ℕ} (h : P.rate hμ K = n) {d : ℕ} (hd : 0 < d) :
    d ∈ P.attaining hμ K ↔ P.Budget hμ K d (n*d) := by
  rw [P.mem_attaining_iff _ _ hd, ← P.cost_le]
  have lb := P.rate_le hμ K hd
  rw [h] at lb ⊢
  have hp : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  constructor
  · intro he
    have u := (div_le_iff₀ hp).mp he.le
    exact_mod_cast u
  · intro le
    exact le_antisymm ((div_le_iff₀ hp).mpr (by exact_mod_cast le)) lb

theorem realize_attainment (hμ : 1 ≤ μ) (bad : Obstruction S (μ*μ)) (M : AddSubmonoid ℕ) :
    ∃ (P : Input 1) (n : ℕ), P.onScales S ∧ P.strongTriangle ∧ P.closedRanges ∧ 0 < n ∧
      ∀ (K : Type) [Field K], P.rate hμ K = n ∧ P.attaining hμ K = M ∧
      ∀ d : ℕ, 0 < d → P.cost hμ K d = n*d + if d ∈ M then 0 else 1 := by
  obtain ⟨P,n,hP,tri,closed,pos,law⟩ := prescribed hμ bad M
  refine ⟨P,n,hP,tri,closed,pos,?_⟩
  intro K _
  have val (d : ℕ) (hd : 0 < d) :
      P.cost hμ K d = n*d + if d ∈ M then 0 else 1 :=
    gap_eq hμ d _ _ (fun r => law K d r hd)
  have rate : P.rate hμ K = n := by
    apply rate_of_gap
    intro d hd
    rw [val d hd]
    split <;> omega
  refine ⟨rate,?_,val⟩
  ext d
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · exact iff_of_true (AddSubmonoid.zero_mem _) (AddSubmonoid.zero_mem _)
  · rw [attaining_iff_budget P hμ K rate hd,law K d _ hd]
    simp

/-- Fix a common integral limiting rate across fields, allowing the
integer to depend on the example. A predicate on fields and positive
block sizes is an attainment predicate exactly when it asks for a
solution of a finite system of integer matrix equations at that size. -/
theorem profile_iff (hμ : 1 ≤ μ) (bad : Obstruction S (μ*μ))
    (D : ∀ (K : Type), [Field K] → ℕ → Prop) :
    (∃ (P : Input 1) (n : ℕ), P.onScales S ∧ 0 < n ∧
      ∀ (K : Type) [Field K], P.rate hμ K = n ∧
        ∀ d : ℕ, 0 < d → (d ∈ P.attaining hμ K ↔ D K d)) ↔
    (∃ (α β : Type) (_ : Finite α) (_ : Finite β) (L R : β → Expr α),
      ∀ (K : Type) [Field K] (d : ℕ), 0 < d →
        (D K d ↔ ∃ v : α → End K (Fin d → K), ∀ i, (L i).eval v = (R i).eval v)) := by
  constructor
  · rintro ⟨P,n,_,_,h⟩
    obtain ⟨α,β,hα,hβ,L,R,heq⟩ := budget_equations P Nat.one_pos hμ n
    refine ⟨α,β,hα,hβ,L,R,?_⟩
    intro K _ d hd
    rw [← (h K).2 d hd,attaining_iff_budget P hμ K (h K).1 hd,heq K d]
  · rintro ⟨α,β,hα,hβ,L,R,heq⟩
    obtain ⟨P,n,hP,_,_,pos,law⟩ := matrix_budget hμ bad L R
    refine ⟨P,n,hP,pos,?_⟩
    intro K _
    have rate : P.rate hμ K = n := by
      apply rate_of_gap
      intro d hd
      have low := (law K d _ hd).mp ((P.cost_le hμ K d _).mp le_rfl)
      exact ⟨by omega, (P.cost_le hμ K d _).mpr
        ((law K d _ hd).mpr (Or.inl (by omega)))⟩
    refine ⟨rate,?_⟩
    intro d hd
    rw [attaining_iff_budget P hμ K rate hd,law K d _ hd,heq K d hd]
    simp

end ComponentCosts.Observations
