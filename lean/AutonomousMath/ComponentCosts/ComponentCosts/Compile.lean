import ComponentCosts.Circuit

namespace ComponentCosts

variable {α : Type}

private def subterms : Term α → Set (Term α)
  | .var a => {.var a}
  | .one => {.one}
  | .add l r => insert (.add l r) (subterms l ∪ subterms r)
  | .mul l r => insert (.mul l r) (subterms l ∪ subterms r)

private theorem mem_subterms (t : Term α) : t ∈ subterms t := by
  cases t <;> simp [subterms]

private theorem finite_subterms (t : Term α) : (subterms t).Finite := by
  induction t with
  | var | one => exact Set.finite_singleton _
  | add l r hl hr | mul l r hl hr => exact (hl.union hr).insert _

/-- Share equal subexpressions across all comparisons. Each internal node is
constrained exactly, so only the original comparisons incur rank error. -/
theorem compile {α β : Type} [Finite α] [Finite β] (L R : β → Term α) :
    ∃ (ι : Type) (_ : Finite ι) (F : Circuit ι),
    ∀ (K E : Type) [Field K] [AddCommGroup E] [Module K E] [FiniteDimensional K E] (e : ℕ),
      (∃ m : ι → Module.End K E, Solves F e m) ↔
        ∃ v : α → Module.End K E, Realizes L R e v := by
  let S : Set (Term α) := insert .one (Set.range Term.var ∪
    ⋃ b, subterms (L b) ∪ subterms (R b))
  have hs : S.Finite := ((Set.finite_range Term.var).union
    (Set.finite_iUnion fun b => (finite_subterms (L b)).union (finite_subterms (R b)))).insert _
  let F : Circuit S := {
    one := ⟨.one, Set.mem_insert _ _⟩
    plus := fun i j k => k.val = .add i.val j.val
    times := fun i j k => k.val = .mul i.val j.val
    check := fun i j => ∃ b, i.val = L b ∧ j.val = R b }
  refine ⟨S, hs.to_subtype, F, ?_⟩
  intro K E _ _ _ _ e
  constructor
  · rintro ⟨m, h1, ha, hm, hc⟩
    let v : α → Module.End K E := fun a => m ⟨.var a, Or.inr (Or.inl ⟨a, rfl⟩)⟩
    have heval (t : Term α) (ht : subterms t ⊆ S) :
        m ⟨t, ht (mem_subterms t)⟩ = t.eval v := by
      induction t with
      | var => rfl
      | one => exact h1
      | add l r hl hr =>
        have sl : subterms l ⊆ S := fun _ h => ht (Or.inr (Or.inl h))
        have sr : subterms r ⊆ S := fun _ h => ht (Or.inr (Or.inr h))
        exact (ha ⟨l, sl (mem_subterms l)⟩ ⟨r, sr (mem_subterms r)⟩ _ rfl).trans
          (congrArg₂ (· + ·) (hl sl) (hr sr))
      | mul l r hl hr =>
        have sl : subterms l ⊆ S := fun _ h => ht (Or.inr (Or.inl h))
        have sr : subterms r ⊆ S := fun _ h => ht (Or.inr (Or.inr h))
        exact (hm ⟨l, sl (mem_subterms l)⟩ ⟨r, sr (mem_subterms r)⟩ _ rfl).trans
          (congrArg₂ (· * ·) (hl sl) (hr sr))
    refine ⟨v, fun b => ?_⟩
    have hl : subterms (L b) ⊆ S := fun _ h =>
      Or.inr (Or.inr (Set.mem_iUnion.mpr ⟨b, Or.inl h⟩))
    have hr : subterms (R b) ⊆ S := fun _ h =>
      Or.inr (Or.inr (Set.mem_iUnion.mpr ⟨b, Or.inr h⟩))
    rw [← heval _ hl, ← heval _ hr]
    exact hc _ _ ⟨b, rfl, rfl⟩
  · rintro ⟨v, hv⟩
    refine ⟨fun i => i.val.eval v, rfl, ?_, ?_, ?_⟩
    · intro i j k h
      exact congrArg (Term.eval v) h
    · intro i j k h
      exact congrArg (Term.eval v) h
    · rintro i j ⟨b, hi, hj⟩
      have h := hv b
      rw [← hi, ← hj] at h
      exact h

end ComponentCosts
