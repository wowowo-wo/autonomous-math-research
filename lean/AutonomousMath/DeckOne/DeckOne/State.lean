import DeckOne.Budget

/-! Positive branches of the decision tree. Either one label resolves an
entire auxiliary neighborhood or it creates many new prediction rules. -/

namespace DeckOne
open Finset
open scoped Classical
noncomputable section

variable {I X Y : Type} {T : Triple X} (D : Data T I Y)

def hit (F : Finset I) (p : X) (y : Y) :=
  F.filter fun i => D.yes i p ∧ D.label i p = y

def miss (F : Finset I) (p : X) := F.filter fun i => ¬ D.yes i p

structure Valid (Z : Finset X) (F : Finset I) (U : Finset X) (A : X → X → Prop) (t : ℕ) : Prop where
  safe : Safe A U t
  fresh : ∀ p ∈ U, ∀ x ∈ U, ∀ z ∈ U, T.Rel p x z → ¬ A x z
  forced : ∀ x ∈ U, ∀ z ∈ U, A x z →
    ∀ i ∈ F, ∀ j ∈ F, D.yes i x → D.yes j x → D.label i x = D.label j x →
      (D.yes i z ↔ D.yes j z)
  fixed : ∀ x ∈ Z, x ∉ U → ∀ i ∈ F, ∀ j ∈ F, D.yes i x ↔ D.yes j x
  recover : ∀ i ∈ F, ∀ j ∈ F, (∀ x ∈ U, D.yes i x ↔ D.yes j x) → i = j

variable {D} {F W : Finset I} {U V Z : Finset X} {A : X → X → Prop} {t b : ℕ}

theorem Valid.restrict (v : Valid D Z F U A t) (w : W ⊆ F) (s : V ⊆ U)
    (old : ∀ x ∈ U, x ∉ V → ∀ i ∈ W, ∀ j ∈ W, D.yes i x ↔ D.yes j x) :
    Valid D Z W V A t := by
  refine ⟨v.safe.restrict s,fun p hp x hx z hz => v.fresh p (s hp) x (s hx) z (s hz),
    fun x hx z hz a i hi j hj => v.forced x (s hx) z (s hz) a i (w hi) j (w hj),?_,?_⟩
  · intro x hx h i hi j hj
    by_cases k : x ∈ U
    · exact old x k h i hi j hj
    · exact v.fixed x hx k i (w hi) j (w hj)
  intro i hi j hj h
  apply v.recover i (w hi) j (w hj)
  intro x hx
  by_cases k : x ∈ V
  · exact h x k
  · exact old x hx k i hi j hj

theorem Valid.negative (v : Valid D Z F U A t) (p : X) :
    Valid D Z (miss D F p) (U.erase p) A t := by
  refine v.restrict (filter_subset _ _) (erase_subset _ _) ?_
  intro x hx h i hi j hj
  have : x = p := by simpa [hx] using h
  subst x
  exact iff_of_false (mem_filter.mp hi).2 (mem_filter.mp hj).2

theorem Valid.high (v : Valid D Z F U A t) (p : X) (hp : p ∈ U) (y : Y) :
    Valid D Z (hit D F p y) (U \ insert p (near A U p)) A t := by
  refine v.restrict (filter_subset _ _) sdiff_subset ?_
  intro x hx h i hi j hj
  obtain ⟨fi,ai,li⟩ := mem_filter.mp hi
  obtain ⟨fj,aj,lj⟩ := mem_filter.mp hj
  have d : x ∈ insert p (near A U p) := of_not_not (fun k => h (mem_sdiff.mpr ⟨hx,k⟩))
  rcases mem_insert.mp d with rfl|g
  · exact iff_of_true ai aj
  · exact v.forced p hp x hx (mem_filter.mp g).2 i fi j fj ai aj (li.trans lj.symm)

theorem Valid.low (v : Valid D Z F U A t) (p : X)
    (safe : Safe (extend T A p) U t) (y : Y) :
    Valid D Z (hit D F p y) (U.erase p) (extend T A p) t := by
  have g : Valid D Z (hit D F p y) (U.erase p) A t := by
    refine v.restrict (filter_subset _ _) (erase_subset _ _) ?_
    intro x hx h i hi j hj
    have : x = p := by simpa [hx] using h
    subst x
    exact iff_of_true (mem_filter.mp hi).2.1 (mem_filter.mp hj).2.1
  refine ⟨safe.restrict (erase_subset _ _),?_,?_,g.fixed,g.recover⟩
  · intro a ha x hx z hz r adj
    rcases adj with old|new
    · exact g.fresh a ha x hx z hz r old
    · have h := T.unique (T.swap (T.flip r)) (T.swap (T.flip new))
      exact (mem_erase.mp ha).1 h
  · intro x hx z hz adj i hi j hj
    rcases adj with old|new
    · exact g.forced x hx z hz old i hi j hj
    · obtain ⟨_,ai,li⟩ := mem_filter.mp hi
      obtain ⟨_,aj,lj⟩ := mem_filter.mp hj
      exact D.predict new ai aj (li.trans lj.symm)

theorem Valid.pivot (v : Valid D Z F U A t) (scale : b ≤ t*t)
    (rich : ∃ a ∈ U, b ≤ (U.filter fun f => ∃ g ∈ U, T.Rel a f g).card) :
    ∃ p ∈ U, ∃ (V : Finset X) (B : X → X → Prop), V ⊆ U ∧ V.card < U.card ∧
      budget t B V + b ≤ budget t A U ∧ ∀ y, Valid D Z (hit D F p y) V B t := by
  by_cases h : ∃ p ∈ U, t ≤ (near A U p).card
  · obtain ⟨p,hp,hp'⟩ := h
    let V := U \ insert p (near A U p)
    have cut : V ⊆ U := sdiff_subset
    have small : V.card < U.card :=
      card_lt_card ⟨cut,fun k => by simpa [V] using k hp⟩
    have cover : near A U p ⊆ U \ V := by
      intro x hx
      exact mem_sdiff.mpr ⟨(mem_filter.mp hx).1,
        fun r => (mem_sdiff.mp r).2 (mem_insert_of_mem hx)⟩
    have many := hp'.trans (card_le_card cover)
    exact ⟨p,hp,V,A,cut,small,
      (Nat.add_le_add_left (scale.trans (Nat.mul_le_mul_right t many)) _).trans
        (v.safe.remove cut),v.high p hp⟩
  · push Not at h
    obtain ⟨p,hp,r⟩ := rich
    have s := v.safe.extend_safe h T p
    have loss := extend_drop s (v.fresh p hp) r
    have cut := erase_subset p U
    have rem := s.remove cut
    exact ⟨p,hp,_,_,cut,card_erase_lt_of_mem hp,by omega,v.low p s⟩

end
end DeckOne
