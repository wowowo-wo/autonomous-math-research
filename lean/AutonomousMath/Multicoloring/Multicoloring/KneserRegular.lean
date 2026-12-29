import Multicoloring.KneserRealize
import Multicoloring.WireProfile

/-! Five-regular realization preserving the full coloring and rank profile. -/
namespace Multicoloring.Kneser

open Wiring Finset

variable {ι D : Type} {U : ι → Set ι} {M : AddSubmonoid ℕ}

theorem wire_palette (w : Wiring U D) {d n : ℕ} (le : 4*d ≤ n)
    (h : Palette U d n) : Palette w.adj d n := by
  classical
  obtain ⟨A,size,edges⟩ := h
  have room (i : ι) : Fintype.card (Fin 3 × Fin d) ≤ Fintype.card ↥(A i)ᶜ := by
    simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_coe, card_compl, size]
    omega
  let e (i : ι) := Classical.choice (Function.Embedding.nonempty_of_card_le (room i))
  let col (i : ι) (j : Fin 3) : Fin d ↪ Fin n :=
    ⟨fun x => (e i (j,x)).val, fun _ _ h =>
      congrArg Prod.snd ((e i).injective (Subtype.ext h))⟩
  let C (i j) := univ.map (col i j)
  have sep (i j l) (ne : j ≠ l) : Disjoint (C i j) (C i l) := by
    apply disjoint_left.mpr
    intro z hz ht
    obtain ⟨x, _, rfl⟩ := mem_map.mp hz
    obtain ⟨y, _, eq⟩ := mem_map.mp ht
    exact ne (congrArg Prod.fst ((e i).injective (Subtype.ext eq.symm)))
  have link (x b y j) (h : w.link x b y j) : Disjoint (A (w.src x)) (C (w.src y) j) := by
    have eq : w.src y = w.src x := by
      rcases h with rfl|⟨_,rfl,_⟩
      · rfl
      · exact w.same x
    rw [eq]
    apply disjoint_left.mpr
    intro z hz ht
    obtain ⟨a, _, rfl⟩ := mem_map.mp ht
    exact mem_compl.mp (e (w.src x) (j,a)).property hz
  let B : Wiring.Vertex D → Finset (Fin n)
    | (x,.inl _) => A (w.src x)
    | (x,.inr j) => C (w.src x) j
  refine ⟨B, ?_, ?_⟩
  · rintro ⟨x,b|j⟩ <;> simp [B,C,size]
  · rintro ⟨x,b|j⟩ ⟨y,c|l⟩ h
    · obtain ⟨_,_,rfl⟩ := h
      exact edges _ _ (w.edge x)
    · exact link x b y l h
    · exact (link y c x j h).symm
    · obtain ⟨rfl,ne⟩ := h
      exact sep _ _ _ ne

theorem regular_profile [Finite ι] [Nonempty ι]
    (sym : ∀ {x y}, y ∈ U x → x ∈ U y) (irr : ∀ x, x ∉ U x)
    (ne : ∀ x, (U x).Nonempty) (p : Profile U 4 M) :
    ∃ (κ : Type) (_ : Finite κ) (_ : Nonempty κ) (V : κ → Set κ),
    (∀ {x y}, y ∈ V x → x ∈ V y) ∧ (∀ x, x ∉ V x) ∧
    (∀ x, (V x).ncard = 5) ∧ Profile V 4 M := by
  obtain ⟨w,full⟩ := exists_regular (fun _ _ => sym) irr ne
  have hn : Nonempty (Dart U) := by
    obtain ⟨i⟩ := ‹Nonempty ι›
    obtain ⟨j,_⟩ := w.onto i
    exact ⟨j⟩
  refine ⟨Wiring.Vertex (Dart U),inferInstance,inferInstance,w.adj,
    fun {_ _} => w.symm,w.irrefl,w.regular full,profile_of_bounds ?_ ?_⟩
  · intro K _ d n h
    rcases (w.lower h).eq_or_lt with eq|lt
    · subst n
      exact (p.1 K d _).mp (w.block_contract h)
    · exact Or.inl lt
  · intro d n h
    apply wire_palette w _ ((p.2.2 d n).mpr h)
    omega

theorem realize_regular (M : AddSubmonoid ℕ) (hM : M ≠ ⊥) :
    ∃ (κ : Type) (_ : Finite κ) (_ : Nonempty κ) (V : κ → Set κ),
    (∀ {x y}, y ∈ V x → x ∈ V y) ∧ (∀ x, x ∉ V x) ∧
    (∀ x, (V x).ncard = 5) ∧ Profile V 4 M := by
  obtain ⟨ι,_,_,U,sym,irr,ne,p⟩ := realize (r := 4) (by decide) M hM
  exact regular_profile sym irr ne p

end Multicoloring.Kneser
