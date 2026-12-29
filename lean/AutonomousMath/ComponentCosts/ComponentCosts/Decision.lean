import ComponentCosts.Equations
import ComponentCosts.Decoding

/-! A single finite directed instance encodes all tests of a rational
broadcast budget, with an additive gap of exactly one symbol. -/

namespace ComponentCosts

theorem equation_normal_form {α β : Type} [Finite α] [Finite β] (L R : β → Term α) :
    ∃ (I : Type) (_ : Finite I) (V : I → Set I), (∀ i, i ∉ V i) ∧
    ∀ (K : Type) [Field K], fractional K V = 3 ∧
      ∀ (d r : ℕ), 0 < d →
        (LinearBroadcast K V d r ↔
          3*d < r ∨ (3*d = r ∧ ∃ v : α → Module.End K (Fin d → K), Realizes L R 0 v)) := by
  obtain ⟨I,hI,V,hv,h⟩ := transfer L R
  refine ⟨I,hI,V,hv,?_⟩
  intro K _
  constructor
  · apply fractional_three
    intro d hd
    let : NeZero d := ⟨hd.ne'⟩
    exact ⟨(h K d).2.1,(h K d).1⟩
  · intro d r hd
    let : NeZero d := ⟨hd.ne'⟩
    rw [broadcast_iff hv]
    have hit := (h K d).2.2
    constructor
    · intro H
      rcases ((h K d).1 r H).eq_or_lt with e|lt
      · subst r
        exact .inr ⟨rfl,hit.mp H⟩
      · exact .inl lt
    · rintro (lt|⟨rfl,mem⟩)
      · exact blockFit_mono (h K d).2.1 lt
      · exact hit.mpr mem

variable {ι : Type} [Finite ι]

theorem budget_normal_form (U : ι → Set ι) (hu : ∀ i, i ∉ U i) (a b : ℕ) :
    ∃ (I : Type) (_ : Finite I) (V : I → Set I), (∀ i, i ∉ V i) ∧
    ∀ (K : Type) [Field K], fractional K V = 3 ∧
      ∀ (d r : ℕ), 0 < d →
        (LinearBroadcast K V d r ↔
          3*d < r ∨ (3*d = r ∧ LinearBroadcast K U (b*d) (a*d))) := by
  obtain ⟨I,hI,V,hv,h⟩ := equation_normal_form (Budget.left U a b) (Budget.right U a b)
  refine ⟨I,hI,V,hv,?_⟩
  intro K _
  refine ⟨(h K).1,?_⟩
  intro d r hd
  rw [(h K).2 d r hd, Budget.equations_iff, Budget.factors_iff, broadcast_iff hu]

end ComponentCosts
