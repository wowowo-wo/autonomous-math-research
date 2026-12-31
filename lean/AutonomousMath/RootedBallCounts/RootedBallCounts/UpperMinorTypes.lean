import RootedBallCounts.UpperMinorParts

/-! Recovering component multiplicities from vertex multiplicities. -/
namespace RootedBallCounts.Pieces
open Finset SimpleGraph
noncomputable section
open scoped Classical

variable {V I J : Type*} {G F : SimpleGraph V}

abbrev Label (V : Type*) := Set (Σ U : Set V, SimpleGraph U)

def fiber (p : V → I) (i : I) : Set V := {x | p x = i}

def token (G : SimpleGraph V) (p : V → I) (i : I) : Label V :=
  {a | Nonempty (G.induce (fiber p i) ≃g a.2)}

theorem token_eq {p : V → I} {q : V → J} {i : I} {j : J} :
    token G p i = token F q j ↔ Nonempty (G.induce (fiber p i) ≃g F.induce (fiber q j)) := by
  constructor
  · intro h
    have self : (⟨fiber q j, F.induce (fiber q j)⟩ : Σ U : Set V, SimpleGraph U) ∈
        token F q j := ⟨SimpleGraph.Iso.refl⟩
    rw [← h] at self
    exact self
  · rintro ⟨e⟩
    ext a
    exact ⟨fun ⟨f⟩ => ⟨e.symm.trans f⟩,fun ⟨f⟩ => ⟨e.trans f⟩⟩

variable [Fintype V] [Fintype I] [Fintype J]

def occurrences (p : V → I) (f : I → Label V) (t : Label V) :=
  (univ.filter fun x => f (p x) = t).card

omit [Fintype J] in
theorem occurrence_count (p : V → I) (f : I → Label V) (t : Label V) (m : ℕ)
    (sizes : ∀ i, f i = t → Fintype.card (fiber p i) = m) :
    occurrences p f t = Fintype.card {i // f i = t} * m := by
  have w (i : I) (hi : i ∈ univ.filter fun j => f j = t) :
      (univ.filter fun x => p x = i).card = m := by
    rw [← sizes i (mem_filter.mp hi).2]
    exact (Fintype.card_subtype _).symm
  have c := sum_const_nat w
  rw [sum_card_fiberwise_eq_card_filter univ _ p] at c
  simpa [occurrences,Fintype.card_subtype] using c

theorem match_labels (p : V → I) (q : V → J) (onto : Function.Surjective p) (ontoQ : Function.Surjective q)
    (s : V ≃ V) (same : ∀ x, token G p (p x) = token F q (q (s x))) :
    ∃ e : I ≃ J, ∀ i, token G p i = token F q (e i) := by
  have counts (t : Label V) : Fintype.card {i // token G p i = t} =
      Fintype.card {j // token F q j = t} := by
    have occ : occurrences p (token G p) t = occurrences q (token F q) t := by
      apply card_bij (fun a _ => s a)
      · intro a ha
        exact mem_filter.mpr ⟨mem_univ _,(same a).symm.trans (mem_filter.mp ha).2⟩
      · exact fun _ _ _ _ he => s.injective he
      · intro b hb
        obtain ⟨a,rfl⟩ := s.surjective b
        exact ⟨a,mem_filter.mpr ⟨mem_univ _,(same a).trans (mem_filter.mp hb).2⟩,rfl⟩
    by_cases h : ∃ i, token G p i = t
    · obtain ⟨i,rfl⟩ := h
      obtain ⟨x,hx⟩ := onto i
      let m := Fintype.card (fiber p i)
      have pos : 0 < m := Fintype.card_pos_iff.mpr ⟨⟨x,hx⟩⟩
      have l := occurrence_count p (token G p) (token G p i) m
        (fun j eq => Fintype.card_congr (token_eq.mp eq).some.toEquiv)
      have r := occurrence_count q (token F q) (token G p i) m
        (fun j eq => Fintype.card_congr (token_eq.mp eq).some.toEquiv)
      rw [l,r] at occ
      exact Nat.eq_of_mul_eq_mul_right pos occ
    · have a : IsEmpty {i // token G p i = t} := ⟨fun i => h ⟨_,i.property⟩⟩
      have b : IsEmpty {j // token F q j = t} := by
        constructor
        intro j
        by_cases emp : ∃ x, q (s x) = j.val
        · obtain ⟨x,hx⟩ := emp
          apply h
          exact ⟨p x,by rw [same,hx,j.property]⟩
        · exact False.elim (by
            obtain ⟨y,hy⟩ := ontoQ j.val
            exact emp ⟨s.symm y,by rw [s.apply_symm_apply,hy]⟩)
      rw [Fintype.card_eq_zero_iff.mpr a,Fintype.card_eq_zero_iff.mpr b]
  let e := fun t => Fintype.equivOfCardEq (counts t)
  exact ⟨Equiv.ofFiberEquiv e,fun i => (Equiv.ofFiberEquiv_map e i).symm⟩

end
end RootedBallCounts.Pieces
