import Exactness.UniformSet

namespace Exactness
open Classical Finset
variable {X I : Type} [MetricSpace X]

theorem packing (A : X → Finset I) (D : ℝ)
    (h : ∀ i x y, i ∈ A x → i ∈ A y → dist x y ≤ D) :
    ∃ B : X → Finset (X × ℕ), (∀ x, (B x).card = (A x).card) ∧
      (∀ x, ∀ j ∈ B x, dist x j.1 ≤ D) ∧
      (∀ x y, (B x ∩ B y).card = (A x ∩ A y).card) ∧
      (∀ x y, (B x \ B y).card = (A x \ A y).card) := by
  cases isEmpty_or_nonempty X with
  | inl hX => exact ⟨fun _ => ∅,fun x => isEmptyElim x,fun x => isEmptyElim x,
      fun x => isEmptyElim x, fun x => isEmptyElim x⟩
  | inr hX =>
    have aux (i : I) : ∃ x, (∃ z, i ∈ A z) → i ∈ A x := by
      by_cases hu : ∃ z, i ∈ A z
      · exact ⟨hu.choose, fun _ => hu.choose_spec⟩
      exact ⟨hX.some,fun hu' => (hu hu').elim⟩
    choose u mem using aux
    let rank (x : X) (i : I) := if hi : i ∈ A x then
      ((A x).equivFin ⟨i,hi⟩).val else 0
    let f (i : I) := (u i,rank (u i) i)
    have inj : Set.InjOn f {i | ∃ z, i ∈ A z} := by
      intro i hi j hj eq
      have hue : u i = u j := congrArg Prod.fst eq
      have e : rank (u i) i = rank (u j) j := congrArg Prod.snd eq
      have hm : i ∈ A (u j) := hue ▸ mem i hi
      rw [hue] at e
      dsimp only [rank] at e
      rw [dite_eq_left hm,dite_eq_left (mem j hj)] at e
      exact congrArg Subtype.val ((A (u j)).equivFin.injective (Fin.ext e))
    let B := fun x => (A x).image f
    have size (x) : (B x).card = (A x).card :=
      card_image_of_injOn (show Set.InjOn f ↑(A x) from fun _ hi _ hj he => inj ⟨x,hi⟩ ⟨x,hj⟩ he)
    have overlap (x y) : (B x ∩ B y).card = (A x ∩ A y).card := by
      unfold B
      rw [← image_inter_of_injOn (A x) (A y) (inj.mono (by
        rintro i (hi|hi)
        · exact ⟨x,hi⟩
        exact ⟨y,hi⟩))]
      exact card_image_of_injOn (fun _ hi _ hj he => inj ⟨x,(mem_inter.mp hi).1⟩ ⟨x,(mem_inter.mp hj).1⟩ he)
    refine ⟨B,size,?_,overlap,?_⟩
    · intro x j hj
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
      exact h i x _ hi (mem i ⟨x,hi⟩)
    intro x y
    have e := card_sdiff_add_card_inter (B x) (B y)
    rw [size,overlap] at e
    exact Nat.add_right_cancel (e.trans (card_sdiff_add_card_inter (A x) (A y)).symm)

end Exactness
