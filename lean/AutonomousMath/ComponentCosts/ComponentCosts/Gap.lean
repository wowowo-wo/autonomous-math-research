import ComponentCosts.Realization

/-! A universal decision problem for linear presentations on metrics
with at most three positive distances. -/

namespace ComponentCosts.Observations

open scoped Classical

variable {μ : ℝ}

/-- As the field and block size vary, a single instance records the
truth table of the decision by a difference of one relation. -/
theorem code_gap (hμ : 1 < μ) {G : Type} [Finite G] (U : G → Set G)
    (hu : ∀ i, i ∉ U i) (D : ∀ (K : Type), [Field K] → ℕ → Prop)
    (test : ∀ (K : Type) [Field K] (d r : ℕ), 0 < d →
      (LinearBroadcast K U d r ↔ 3*d < r ∨ (3*d = r ∧ D K d))) :
    ∃ (P : Input 1) (a : ℕ), P.ThreeDistances ∧ (∃ i, P.R i = Set.univ) ∧ 0 < a ∧
      ∀ (K : Type) [Field K] (d r : ℕ), 0 < d →
        (P.Budget hμ.le K d r ↔ a*d < r ∨ (a*d = r ∧ D K d)) := by
  let := Fintype.ofFinite G
  obtain ⟨P,hP,_,full,h⟩ := Gadget.from_code U hμ hu
  let t := 6 * Fintype.card G + 1
  refine ⟨P,t+3,hP,full,by omega,?_⟩
  intro K _ d r hd
  rw [h K d r,Nat.add_mul t 3 d]
  change (∃ s, t*d + s ≤ r ∧ LinearBroadcast K U d s) ↔ _
  simp only [test K d _ hd]
  constructor
  · rintro ⟨s,hs,h'⟩
    rcases h' with lt|⟨e,p⟩
    · exact Or.inl (by omega)
    · by_cases eq : t*d + 3*d = r
      · exact Or.inr ⟨eq,p⟩
      · exact Or.inl (by omega)
  · rintro (lt|⟨eq,p⟩)
    · exact ⟨3*d+1,by omega,Or.inl (by omega)⟩
    · exact ⟨3*d,eq.le,Or.inr ⟨rfl,p⟩⟩

/-- This is a decision reduction. The output depends on the budget but
not on the field or the block length. No restriction on the input
ranges beyond nonemptiness and availability of singletons is needed. -/
theorem universal_budget {b : ℕ} {c : ℝ} (Q : Input b) (hb : 0 < b)
    (hc : 1 ≤ c) (a : ℕ) (hμ : 1 < μ) :
    ∃ (P : Input 1) (u : ℕ), P.ThreeDistances ∧ (∃ i, P.R i = Set.univ) ∧ 0 < u ∧
      ∀ (K : Type) [Field K] (d r : ℕ), 0 < d →
        (P.Budget hμ.le K d r ↔ u*d < r ∨ (u*d = r ∧ Q.Budget hc K d (a*d))) := by
  obtain ⟨G,fin,U,hu,h⟩ := Q.to_code hb hc a
  exact code_gap hμ U hu (fun K _ d => Q.Budget hc K d (a*d)) (fun K _ => (h K).2)

/-- All additive submonoids occur, uniformly across fields. -/
theorem metric_realization (M : AddSubmonoid ℕ) (hμ : 1 < μ) :
    ∃ (P : Input 1) (a : ℕ), P.ThreeDistances ∧ (∃ i, P.R i = Set.univ) ∧ 0 < a ∧
      ∀ (K : Type) [Field K] (d r : ℕ), 0 < d →
        (P.Budget hμ.le K d r ↔ a*d < r ∨ (a*d = r ∧ d ∈ M)) := by
  obtain ⟨G,fin,U,hu,h⟩ := broadcast_realization M
  exact code_gap hμ U hu (fun _ _ d => d ∈ M) h

end ComponentCosts.Observations
