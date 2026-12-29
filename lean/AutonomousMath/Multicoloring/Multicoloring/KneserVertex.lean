import Multicoloring.KneserData
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Finset.Union

/-! Vertices with prescribed cardinalities in disjoint blocks. -/

namespace Multicoloring.Kneser

open Finset

abbrev Points (r : ℕ) {I : Type} (d : I → ℕ) := Σ i, Fin (r * d i)

abbrev Vertex (r : ℕ) {I : Type} [DecidableEq I] (d : I → ℕ) :=
  {t : Finset (Points r d) // ∀ i, (t.filter fun x => x.1 = i).card = d i}

variable {I : Type} [Fintype I] [DecidableEq I] {r : ℕ} {d : I → ℕ}

theorem block_size (i : I) :
    ((univ : Finset (Points r d)).filter fun x => x.1 = i).card = r * d i := by
  let e : Fin (r*d i) ↪ Points r d := Function.Embedding.sigmaMk (β := fun j => Fin (r*d j)) i
  have eq : ((univ : Finset (Points r d)).filter fun x => x.1 = i) = univ.map e := by
    ext ⟨j,x⟩
    simp only [mem_filter, mem_univ, true_and, mem_map, e, Function.Embedding.sigmaMk_apply]
    constructor
    · rintro rfl
      exact ⟨x,rfl⟩
    · rintro ⟨y,h⟩
      exact (congrArg Sigma.fst h).symm
  rw [eq, card_map, card_univ, Fintype.card_fin]

theorem extend_avoiding (a b : Finset (Points r d)) (dis : Disjoint a b)
    (ha : ∀ i, (a.filter fun x => x.1 = i).card ≤ d i)
    (hb : ∀ i, (b.filter fun x => x.1 = i).card + d i ≤ r*d i) :
    ∃ t : Vertex r d, a ⊆ t.val ∧ Disjoint t.val b := by
  have aux (i : I) :
      ∃ c, (a.filter fun x => x.1 = i) ⊆ c ∧
        c ⊆ ((univ \ b).filter fun x => x.1 = i) ∧ c.card = d i := by
    apply exists_subsuperset_card_eq _ (ha i)
    · have e : ((univ \ b).filter fun x => x.1 = i) =
          (univ.filter fun x : Points r d => x.1 = i) \ (b.filter fun x => x.1 = i) := by
        ext; simp; tauto
      rw [e, card_sdiff_of_subset (filter_subset_filter _ (subset_univ _)), block_size]
      have := hb i
      omega
    · apply filter_subset_filter
      exact fun x hx => mem_sdiff.mpr ⟨mem_univ _, disjoint_left.mp dis hx⟩
  choose c h₁ h₂ hc using aux
  let t := univ.biUnion c
  have mem {x : Points r d} : x ∈ t ↔ x ∈ c x.1 := by
    simp only [t, mem_biUnion, mem_univ, true_and]
    exact ⟨fun ⟨i,h⟩ => by rwa [(mem_filter.mp (h₂ i h)).2], fun h => ⟨_,h⟩⟩
  have ht (i : I) : t.filter (fun x => x.1 = i) = c i := by
    ext x
    rw [mem_filter, mem]
    constructor
    · rintro ⟨h,rfl⟩
      exact h
    · intro h
      have e := (mem_filter.mp (h₂ i h)).2
      exact ⟨e.symm ▸ h,e⟩
  refine ⟨⟨t,fun i => by rw [ht,hc]⟩, fun x hx =>
    mem.mpr (h₁ _ (mem_filter.mpr ⟨hx,rfl⟩)), disjoint_left.mpr ?_⟩
  intro x hx
  exact (mem_sdiff.mp (mem_filter.mp (h₂ _ (mem.mp hx))).1).2

theorem subset_extend (hr : 3 ≤ r) (d : I → ℕ) (a : Finset (Points r d))
    (ha : ∀ i, (a.filter fun x => x.1 = i).card ≤ d i) :
    ∃ t : Vertex r d, a ⊆ t.val := by
  obtain ⟨t,h,_⟩ := extend_avoiding a ∅ (by simp) ha (fun i => by
    simpa using Nat.mul_le_mul_right (d i) (show 1 ≤ r by omega))
  exact ⟨t,h⟩

end Multicoloring.Kneser
