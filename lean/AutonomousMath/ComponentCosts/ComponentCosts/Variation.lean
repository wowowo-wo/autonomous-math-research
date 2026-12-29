import ComponentCosts.Timed

/-! Exact costs of generators in a finite partially ordered filtration. -/
namespace ComponentCosts.ExactCost

open Module

variable {G Y : Type} [PartialOrder G] [Fintype G] {K : Type} [Field K]
  [AddCommGroup Y] [Module K Y] [FiniteDimensional K Y]

def Feasible (D : G → Submodule K Y) (r : ℕ) : Prop :=
  ∃ A : G → Finset Y, (∑ g, (A g).card) ≤ r ∧
    (∀ g, ∀ x ∈ A g, x ∈ D g) ∧
    ∀ g, D g ≤ ⨆ h, ⨆ (_ : h ≤ g), Submodule.span K (A h : Set Y)

private theorem supplement {P Q : Submodule K Y} (h : P ≤ Q) :
    ∃ A : Finset Y, A.card ≤ finrank K Q - finrank K P ∧
      P ⊔ Submodule.span K (A : Set Y) = Q := by
  classical
  obtain ⟨C, hc⟩ := P.exists_isCompl
  let W := C ⊓ Q
  have join : P ⊔ W = Q := by
    rw [← sup_inf_assoc_of_le C h, hc.codisjoint.eq_top, top_inf_eq]
  have dis : Disjoint P W := hc.disjoint.mono_right inf_le_left
  have dim := Submodule.finrank_sup_add_finrank_inf_eq P W
  rw [join, dis.eq_bot, finrank_bot, add_zero] at dim
  let b := finBasis K W
  let A := Finset.univ.image (W.subtype ∘ b)
  refine ⟨A, ?_, ?_⟩
  · have card : A.card ≤ finrank K W := Finset.card_image_le.trans (by simp)
    omega
  · unfold A
    rw [Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.range_comp,
      ← Submodule.map_span, b.span_eq, W.map_subtype_top, join]

/-- The cost at each grade is its dimension modulo the sum at all strictly
smaller grades. No total ordering of incomparable grades is required. -/
theorem variation (D : G → Submodule K Y) (mono : Monotone D) (r : ℕ) :
    Feasible D r ↔
      (∑ g, (finrank K (D g) - finrank K ↥(⨆ h, ⨆ (_ : h < g), D h))) ≤ r := by
  let P (g : G) : Submodule K Y := ⨆ h, ⨆ (_ : h < g), D h
  have prior (g : G) : P g ≤ D g :=
    iSup_le fun _ => iSup_le fun lt => mono (le_of_lt lt)
  constructor
  · rintro ⟨A, cost, valid, cover⟩
    apply le_trans _ cost
    apply Finset.sum_le_sum
    intro g _
    let W := Submodule.span K (A g : Set Y)
    have inc : D g ≤ P g ⊔ W := by
      refine (cover g).trans (iSup_le fun h => iSup_le fun le => ?_)
      rcases le.eq_or_lt with rfl | lt
      · exact le_sup_right
      · have hvalid : Submodule.span K (A h : Set Y) ≤ D h :=
          Submodule.span_le.mpr fun x hx => valid h x hx
        exact hvalid.trans ((le_iSup₂_of_le h lt le_rfl : D h ≤ P g).trans le_sup_left)
    have b := (Submodule.finrank_mono inc).trans
      (Submodule.finrank_add_le_finrank_add_finrank (P g) W)
    have c : finrank K W ≤ (A g).card := finrank_span_finset_le_card (R := K) (A g)
    change finrank K (D g) - finrank K (P g) ≤ (A g).card
    omega
  · intro cost
    choose A card join using fun g => supplement (prior g)
    refine ⟨A, (Finset.sum_le_sum fun g _ => card g).trans cost, ?_, ?_⟩
    · intro g x hx
      rw [← join g]
      exact (le_sup_right : Submodule.span K (A g : Set Y) ≤
        P g ⊔ Submodule.span K (A g : Set Y)) (Submodule.subset_span hx)
    · intro g
      induction g using WellFoundedLT.induction with
      | ind g ih =>
        rw [← join g]
        apply sup_le
        · refine iSup_le fun h => iSup_le fun lt => (ih h lt).trans ?_
          exact iSup_le fun k => iSup_le fun le => le_iSup₂_of_le k
            (le.trans (le_of_lt lt)) le_rfl
        · exact le_iSup₂_of_le g le_rfl le_rfl

end ComponentCosts.ExactCost
