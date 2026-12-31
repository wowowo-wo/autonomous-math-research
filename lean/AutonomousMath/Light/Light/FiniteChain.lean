import Light.Layer

namespace Light
open Set
variable {X : Type*} [MetricSpace X] {x y : X} {S U : Set X} {r : ℝ}

/-- Trim an ambient chain to the finitely many marks in one witness.
The very same chain then works in every intermediate metric subspace. -/
theorem Chain.finite_marks (h : Chain S r x y) :
    ∃ T : Set X, T.Finite ∧ T ⊆ S ∧ x ∈ T ∧ y ∈ T ∧
      ∀ (U : Set X) (_ : T ⊆ U) (hx : x ∈ U) (hy : y ∈ U),
        Chain (Subtype.val ⁻¹' T) r (⟨x,hx⟩ : U) ⟨y,hy⟩ := by
  obtain ⟨hx,h⟩ := h
  induction h with
  | refl =>
    exact ⟨{x},finite_singleton x,singleton_subset_iff.mpr hx,rfl,rfl,fun _ _ _ _ => ⟨rfl,.refl⟩⟩
  | @tail a b _ hab ih =>
    obtain ⟨T,ht,hs,hx',ha,keep⟩ := ih
    refine ⟨insert b T,ht.insert _,insert_subset hab.2 hs,mem_insert_of_mem _ hx',
      mem_insert _ _,?_⟩
    intro U hu hxU hbU
    have htu := (subset_insert b T).trans hu
    have hch := keep U htu hxU (htu ha)
    have hch' := hch.map_set (preimage_mono (subset_insert b T))
    exact ⟨hch'.1,hch'.2.tail ⟨hab.1,mem_insert _ _⟩⟩

/-- A witness set independent of the ambient subspace, including both endpoints. -/
def HasMarks (a b : X) (P : ∀ U : Set X, U → U → Prop) : Prop :=
  ∃ W : Set X, W.Finite ∧ a ∈ W ∧ b ∈ W ∧
    ∀ (U : Set X) (_ : W ⊆ U) (ha : a ∈ U) (hb : b ∈ U), P U ⟨a,ha⟩ ⟨b,hb⟩

end Light
