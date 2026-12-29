import ComponentCosts.Spaces

namespace ComponentCosts.Slots

open Module
open scoped Classical

variable {K W B E I J : Type} [Field K] [AddCommGroup W] [Module K W]
    [AddCommGroup B] [Module K B] [AddCommGroup E] [Module K E] [Fintype I]
    [FiniteDimensional K W]

private theorem basis_set (U : Submodule K W) :
    ∃ R : Finset W, R.card ≤ finrank K U ∧ Submodule.span K (R : Set W) = U := by
  let b := finBasis K U
  let v : Fin (finrank K U) → W := U.subtype ∘ b
  refine ⟨Finset.univ.image v, ?_, ?_⟩
  · exact Finset.card_image_le.trans (by simp)
  · have h : (↑(Finset.univ.image v) : Set W) = U.subtype '' Set.range b := by
      rw [Finset.coe_image, Finset.coe_univ, Set.image_univ]
      ext x
      constructor
      · rintro ⟨i, rfl⟩
        exact ⟨b i, ⟨i, rfl⟩, rfl⟩
      · rintro ⟨_, ⟨i, rfl⟩, rfl⟩
        exact ⟨i, rfl⟩
    rw [h, ← Submodule.map_span, b.span_eq, U.map_subtype_top]

theorem affordable_iff_generators (H : I → B →ₗ[K] W) (T : J → E →ₗ[K] W)
    (uses : J → Finset I) (r : ℕ) :
    Affordable H T uses r ↔
      ∃ R : I → Finset W, (∑ i, (R i).card) ≤ r ∧
        (∀ i, ∀ x ∈ R i, x ∈ LinearMap.range (H i)) ∧
        ∀ j, LinearMap.range (T j) ≤ ⨆ i ∈ uses j, Submodule.span K (R i : Set W) := by
  constructor
  · rintro ⟨U, cost, valid, cover⟩
    choose R card spans using fun i => basis_set (U i)
    refine ⟨R, (Finset.sum_le_sum fun i _ => card i).trans cost, ?_, ?_⟩
    · intro i x hx
      apply valid i
      rw [← spans i]
      exact Submodule.subset_span hx
    · intro j
      simp only [spans]
      exact cover j
  · rintro ⟨R, cost, valid, cover⟩
    refine ⟨fun i => Submodule.span K (R i : Set W), ?_, ?_, cover⟩
    · apply le_trans _ cost
      apply Finset.sum_le_sum
      intro i _
      exact finrank_span_finset_le_card (R := K) (R i)
    · intro i
      exact Submodule.span_le.mpr fun x hx => valid i x hx

end ComponentCosts.Slots
