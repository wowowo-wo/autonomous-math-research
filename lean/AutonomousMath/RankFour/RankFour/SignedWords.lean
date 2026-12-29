import RankFour.SignedProducts
import RankFour.SignedGates

namespace RankFour.Signed

variable {α β : Type} {K E : Type} [Field K] [AddCommGroup E] [Module K E]

private theorem mem_lift (H : Subgroup (Module.End K E)ˣ)
    (v : α → (Module.End K E)ˣ) (hv : ∀ i, v i ∈ H) (w : FreeGroup α) :
    FreeGroup.lift v w ∈ H := by
  induction w using FreeGroup.induction_on with
  | one => rw [map_one]; exact H.one_mem
  | of i => rw [FreeGroup.lift_apply_of]; exact hv i
  | inv_of i h => rw [map_inv]; exact H.inv_mem h
  | mul x y hx hy => rw [map_mul]; exact H.mul_mem hx hy

def value (W : β → FreeGroup α) (neg : β → Bool)
    (v : α → (Module.End K E)ˣ) (b : β) : (Module.End K E)ˣ :=
  if neg b then -FreeGroup.lift v (W b) else FreeGroup.lift v (W b)

/-- The compiler works in every subgroup. Only the readouts can fail, and
each failure is an original signed word value. -/
theorem compile_words [Finite β] (W : β → FreeGroup α) (neg : β → Bool) :
    ∃ (I T : Type) (_ : Finite I) (_ : Finite T) (_ : Nonempty I) (s : CycleGraph.Data I T),
    ∀ {K E : Type} [Field K] [AddCommGroup E] [Module K E] (H : Subgroup (Module.End K E)ˣ),
    (∀ v : α → (Module.End K E)ˣ, (∀ a, v a ∈ H) →
      ∃ u : I → (Module.End K E)ˣ, (∀ j, u j ∈ H) ∧
        ∀ t, s.product u t = 1 ∨ ∃ b, s.product u t = value W neg v b) ∧
    (∀ u : I → (Module.End K E)ˣ, (∀ j, u j ∈ H) → (∀ t, s.product u t = 1) →
      ∃ v : α → (Module.End K E)ˣ, (∀ a, v a ∈ H) ∧ ∀ b, value W neg v b = 1) := by
  obtain ⟨P, hp, sat⟩ := finite_products W
  have : Finite P := hp.to_subtype
  let left (p : P) := p.val.1
  let right (p : P) := p.val.2
  let out (p : P) := left p * right p
  let S := insert (1 : FreeGroup α)
    (Set.range left ∪ Set.range right ∪ Set.range out ∪ Set.range W)
  have : Finite S := Set.Finite.to_subtype (Set.Finite.insert _
    ((((Set.finite_range left).union (Set.finite_range right)).union (Set.finite_range out)).union
      (Set.finite_range W)))
  let g : Gates S P β := {
    unit := ⟨1, Set.mem_insert _ _⟩
    left := fun p => ⟨left p, Set.mem_insert_of_mem _ (.inl (.inl (.inl ⟨p,rfl⟩)))⟩
    right := fun p => ⟨right p, Set.mem_insert_of_mem _ (.inl (.inl (.inr ⟨p,rfl⟩)))⟩
    out := fun p => ⟨out p, Set.mem_insert_of_mem _ (.inl (.inr ⟨p,rfl⟩))⟩
    read := fun b => ⟨W b, Set.mem_insert_of_mem _ (.inr ⟨b,rfl⟩)⟩
    neg := neg }
  refine ⟨Gates.Index S, Gates.Test S P β, inferInstance, inferInstance, ⟨.inl 0⟩, g.data, ?_⟩
  intro K E _ _ _ H
  constructor
  · intro v hv
    exact g.extend H (fun a => FreeGroup.lift v a.val) (fun _ => mem_lift H v hv _)
      (map_one _) (fun _ => map_mul _ _ _)
  · intro u hu h
    obtain ⟨f, hf, e, m, r⟩ := g.extract H u hu h
    let F := Function.extend Subtype.val f (fun _ => 1)
    have agree (a : S) : F a.val = f a :=
      Subtype.val_injective.extend_apply f (fun _ => 1) a
    have all (x : FreeGroup α) : F x ∈ H := by
      by_cases h' : x ∈ S
      · rw [agree ⟨x,h'⟩]
        exact hf _
      · have ne : ¬∃ a : S, a.val = x := by
          rintro ⟨a,rfl⟩
          exact h' a.property
        simp [F, ne]
    have mul (p) (h' : p ∈ P) : F (p.1 * p.2) = F p.1 * F p.2 := by
      let l : P := ⟨p,h'⟩
      rw [agree (g.out l), agree (g.left l), agree (g.right l), m]
    have ev := sat F ((agree g.unit).trans e) mul
    refine ⟨fun a => F (FreeGroup.of a), fun _ => all _, fun b => ?_⟩
    unfold value
    rw [← ev b, agree (g.read b)]
    exact r b

end RankFour.Signed
