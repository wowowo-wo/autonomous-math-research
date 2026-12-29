import RankFour.SignedSystem

/-! Only finitely many products of group elements have to be checked for the
values of a finite family of words to agree with their evaluation. -/

namespace RankFour.Signed

variable {α β : Type}

private theorem finite_word (w : FreeGroup α) :
    ∃ P : Set (FreeGroup α × FreeGroup α), P.Finite ∧
      ∀ {G : Type} [Group G] (f : FreeGroup α → G), f 1 = 1 →
        (∀ p ∈ P, f (p.1 * p.2) = f p.1 * f p.2) →
        f w = FreeGroup.lift (fun a => f (FreeGroup.of a)) w := by
  induction w using FreeGroup.induction_on with
  | one =>
    refine ⟨∅, Set.finite_empty, ?_⟩
    intro G _ f e _
    rw [e, map_one]
  | of a =>
    refine ⟨∅, Set.finite_empty, ?_⟩
    intro G _ f _ _
    rw [FreeGroup.lift_apply_of]
  | inv_of a _ =>
    let x := FreeGroup.of a
    refine ⟨{(x⁻¹,x)}, Set.finite_singleton _, ?_⟩
    intro G _ f e h
    rw [map_inv, FreeGroup.lift_apply_of]
    apply eq_inv_iff_mul_eq_one.mpr
    simpa [e, x] using (h (x⁻¹,x) (Set.mem_singleton _)).symm
  | mul x y hx hy =>
    obtain ⟨P, hp, fx⟩ := hx
    obtain ⟨Q, hq, fy⟩ := hy
    refine ⟨insert (x,y) (P ∪ Q), (hp.union hq).insert _, ?_⟩
    intro G _ f e h
    have m : f (x * y) = f x * f y := h (x,y) (Set.mem_insert _ _)
    rw [m, map_mul, fx f e (fun p h' => h p (Set.mem_insert_of_mem _ (Or.inl h'))),
      fy f e (fun p h' => h p (Set.mem_insert_of_mem _ (Or.inr h')))]

/-- The pairs are chosen independently of the target group. -/
theorem finite_products [Finite β] (W : β → FreeGroup α) :
    ∃ P : Set (FreeGroup α × FreeGroup α), P.Finite ∧
      ∀ {G : Type} [Group G] (f : FreeGroup α → G), f 1 = 1 →
        (∀ p ∈ P, f (p.1 * p.2) = f p.1 * f p.2) →
        ∀ b, f (W b) = FreeGroup.lift (fun a => f (FreeGroup.of a)) (W b) := by
  choose P hp h using fun b => finite_word (W b)
  refine ⟨⋃ b, P b, Set.finite_iUnion hp, ?_⟩
  intro G _ f e m b
  exact h b f e (fun p h' => m p (Set.mem_iUnion.mpr ⟨b, h'⟩))

end RankFour.Signed
