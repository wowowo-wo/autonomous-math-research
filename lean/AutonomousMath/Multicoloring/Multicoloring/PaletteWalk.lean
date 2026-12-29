import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Finset.Card

/-! Moving a palette by one coordinate at a time with one spare color. -/

namespace Multicoloring.Kneser

open Finset

/-- Shift the interval until it is disjoint from its starting position.
At each step both intervals fit in a window of width d+1. Its complement
supplies the private palettes for the link. -/
theorem palette_walk_with_union {r k d : ℕ} (hr : 3 ≤ r) (_hk : 0 < k) (hd : d ≤ k) :
    ∃ (P : Fin (k+1) → Finset (Fin (r*d+1)))
      (C : Fin k → Fin (r-1) → Finset (Fin (r*d+1))),
      (∀ i, (P i).card = d) ∧ Disjoint (P 0) (P (Fin.last k)) ∧
      (∀ i : Fin k, (P i.castSucc ∪ P i.succ).card ≤ d+1) ∧
      (∀ i j, (C i j).card = d) ∧
      (∀ i j l, j ≠ l → Disjoint (C i j) (C i l)) ∧
      ∀ i j, Disjoint (P i.castSucc) (C i j) ∧ Disjoint (P i.succ) (C i j) := by
  have big := Nat.mul_le_mul_right d hr
  let shift (i : Fin (k+1)) : Fin (d+1) ↪ Fin (r*d+1) :=
    ⟨fun x => ⟨min i.val d + x.val, by omega⟩, by
      intro x y h
      exact Fin.ext (Nat.add_left_cancel (congrArg Fin.val h))⟩
  let part (i : Fin (k+1)) : Fin d ↪ Fin (r*d+1) :=
    ⟨fun x => shift i x.castSucc, fun _ _ h => Fin.castSucc_injective _ ((shift i).injective h)⟩
  let P (i) := univ.map (part i)
  let B (i : Fin k) := univ.map (shift i.castSucc)
  have inside (i : Fin k) (j : Fin (k+1)) (hj : j = i.castSucc ∨ j = i.succ) :
      P j ⊆ B i := by
    intro z hz
    obtain ⟨x, _, rfl⟩ := mem_map.mp hz
    have h : min i.val d ≤ min j.val d ∧ min j.val d ≤ min i.val d + 1 := by
      rcases hj with rfl|rfl <;> simp only [Fin.val_castSucc, Fin.val_succ] <;> omega
    refine mem_map.mpr ⟨⟨min j.val d + x.val - min i.val d, by omega⟩, mem_univ _, ?_⟩
    apply Fin.ext
    change min i.val d + (min j.val d + x.val - min i.val d) = min j.val d + x.val
    omega
  have size (i : Fin k) : Fintype.card (Fin (r-1) × Fin d) ≤ Fintype.card ↥(B i)ᶜ := by
    simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_coe, card_compl,
      B, card_map, card_univ, Nat.sub_mul, one_mul]
    omega
  let e (i : Fin k) := Classical.choice (Function.Embedding.nonempty_of_card_le (size i))
  let col (i : Fin k) (j : Fin (r-1)) : Fin d ↪ Fin (r*d+1) :=
    ⟨fun x => (e i (j,x)).val, fun _ _ h =>
      congrArg Prod.snd ((e i).injective (Subtype.ext h))⟩
  let C (i j) := univ.map (col i j)
  refine ⟨P, C, by simp [P], ?_, ?_, by simp [C], ?_, ?_⟩
  · apply disjoint_left.mpr
    intro z hz ht
    obtain ⟨x, _, rfl⟩ := mem_map.mp hz
    obtain ⟨y, _, eq⟩ := mem_map.mp ht
    have h : min k d + y.val = min 0 d + x.val := congrArg Fin.val eq
    omega
  · intro i
    have sub := union_subset (inside i _ (.inl rfl)) (inside i _ (.inr rfl))
    exact (card_le_card sub).trans (by simp [B])
  · intro i j l ne
    apply disjoint_left.mpr
    intro z hz ht
    obtain ⟨x, _, rfl⟩ := mem_map.mp hz
    obtain ⟨y, _, eq⟩ := mem_map.mp ht
    exact ne (congrArg Prod.fst ((e i).injective (Subtype.ext eq.symm)))
  · intro i j
    have dis : Disjoint (B i) (C i j) := by
      apply disjoint_left.mpr
      intro z hz ht
      obtain ⟨x, _, rfl⟩ := mem_map.mp ht
      exact mem_compl.mp (e i (j,x)).property hz
    exact ⟨dis.mono_left (inside i _ (.inl rfl)), dis.mono_left (inside i _ (.inr rfl))⟩

theorem palette_walk {r k d : ℕ} (hr : 3 ≤ r) (hk : 0 < k) (hd : d ≤ k) :
    ∃ (P : Fin (k+1) → Finset (Fin (r*d+1)))
      (C : Fin k → Fin (r-1) → Finset (Fin (r*d+1))),
      (∀ i, (P i).card = d) ∧ Disjoint (P 0) (P (Fin.last k)) ∧
      (∀ i j, (C i j).card = d) ∧
      (∀ i j l, j ≠ l → Disjoint (C i j) (C i l)) ∧
      ∀ i j, Disjoint (P i.castSucc) (C i j) ∧ Disjoint (P i.succ) (C i j) := by
  obtain ⟨P,C,sizes,ends,_,privateSizes,pairs,links⟩ := palette_walk_with_union hr hk hd
  exact ⟨P,C,sizes,ends,privateSizes,pairs,links⟩

end Multicoloring.Kneser
