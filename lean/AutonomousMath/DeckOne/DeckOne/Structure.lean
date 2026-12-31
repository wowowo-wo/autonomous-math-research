import DeckOne.Cover
import DeckOne.Upper
import DeckOne.Stable

/-! Each list has a short cover by subcubes. The free pairs in each cell
have a bipartition with few internal pairs relative to its dimension deficit. -/

namespace DeckOne
open SimpleGraph Finset
open scoped Classical
noncomputable section

variable {V I J : Type} [Fintype V] [Fintype I] [Fintype J]

def Region (c : Cell (Sym2 V)) : Prop :=
  c.1 ⊆ links V ∧ c.1.card ≤ Fintype.card V ^ 2 / 4 ∧
    ∃ S : Finset V, (internal c.1 S).card * 2 + 4*c.1.card ≤ Fintype.card V ^ 2

def InCell (G : SimpleGraph V) (c : Cell (Sym2 V)) : Prop :=
  ∀ e ∈ links V, e ∉ c.1 → (e ∈ G.edgeSet ↔ e ∈ c.2)

theorem list_cover (G : I → SimpleGraph V) (C : J → RootCard)
    (size : Fintype.card J ≤ Fintype.card V)
    (fit : ∀ i x, ∃ j, Fits (G i) x (C j))
    (inj : Function.Injective G) (large : 12 ≤ Fintype.card V) :
    ∃ W : Finset (Cell (Sym2 V)), W.card ≤ overhead (Fintype.card V) ∧
      (∀ c ∈ W, Region c) ∧ ∀ i, ∃ c ∈ W, InCell (G i) c := by
  obtain ⟨D,hD⟩ := chartData G C size fit
  have sep : ∀ i ∈ (univ : Finset I), ∀ j ∈ (univ : Finset I),
      (∀ x ∈ links V, D.yes i x ↔ D.yes j x) → i = j := by
    intro i _ j _ h
    apply inj
    apply edgeSet_injective
    ext e
    by_cases hd : e.IsDiag
    · exact iff_of_false (fun p => (G i).not_isDiag_of_mem_edgeSet p hd)
        (fun p => (G j).not_isDiag_of_mem_edgeSet p hd)
    rw [← hD,← hD]
    exact h e (mem_filter.mpr ⟨mem_univ _,hd⟩)
  have scale : Fintype.card V / 6 ≤ ((Fintype.card V).sqrt+1)*((Fintype.card V).sqrt+1) :=
    (Nat.div_le_self _ _).trans (Nat.lt_succ_sqrt _).le
  let P := fun U : Finset (Sym2 V) => U.card ≤ Fintype.card V ^ 2 / 4 ∧
    ∃ S : Finset V, (internal U S).card * 2 + 4*U.card ≤ Fintype.card V ^ 2
  have rich : ∀ U ⊆ links V, ¬P U → ∃ e ∈ U,
      Fintype.card V/6 ≤ (U.filter fun f => ∃ g ∈ U, triangle e f g).card := by
    intro U hu k
    by_contra! z
    exact k (stable_sixth large hu z)
  obtain ⟨W,hw,cov⟩ := covering D univ rich scale (by omega) sep
  rw [chartCard] at hw
  refine ⟨W.filter Region,(card_filter_le _ _).trans
    (hw.trans (growth_limit (by omega) (links_bound V))),fun _ h => (mem_filter.mp h).2,?_⟩
  intro i
  obtain ⟨c,hc,sub,p,f⟩ := cov i (mem_univ _)
  exact ⟨c,mem_filter.mpr ⟨hc,sub,p⟩,fun e he he' => (hD i e).symm.trans (f e he he')⟩

end
end DeckOne
