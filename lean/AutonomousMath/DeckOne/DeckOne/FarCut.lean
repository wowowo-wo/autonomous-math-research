import DeckOne.Stable
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Tactic.Ring

/-! Quantitative estimates for the two parts of the cut. -/
namespace DeckOne
open Finset SimpleGraph
open scoped Classical
noncomputable section

variable {V : Type} {U : Finset (Sym2 V)} {S A : Finset V}

def rect (U : Finset (Sym2 V)) (S A : Finset V) :=
  (U \ internal U S).filter fun e => ∃ x ∈ A, x ∈ e

namespace Far

@[simp] lemma cross_iff {x y : V} :
    s(x,y) ∈ U \ internal U S ↔ s(x,y) ∈ U ∧ ¬ (x ∈ S ↔ y ∈ S) := by
  simp only [mem_sdiff, mem_internal]
  tauto

variable [Fintype V]

def cross (S : Finset V) := links V \ internal (links V) S

@[simp] lemma mem_cross {x y : V} :
    s(x,y) ∈ cross S ↔ ¬ (x ∈ S ↔ y ∈ S) := by
  rw [cross, cross_iff]
  refine and_iff_right_of_imp fun h => ?_
  exact mem_filter.mpr ⟨mem_univ _, fun hd => h (by rw [Sym2.mk_isDiag_iff.mp hd])⟩

lemma cross_subset (hu : U ⊆ links V) : U \ internal U S ⊆ cross S := by
  intro e
  induction e using Sym2.ind with
  | _ x y => exact fun h => cross_iff.mpr ⟨hu (cross_iff.mp h).1, (cross_iff.mp h).2⟩

lemma cross_upper (S : Finset V) : (cross S).card ≤ S.card * Sᶜ.card := by
  let f : V × V → Sym2 V := fun p => s(p.1,p.2)
  have hs : cross S ⊆ (S ×ˢ Sᶜ).image f := by
    intro e
    induction e using Sym2.ind with
    | _ x y =>
      intro he
      have h := mem_cross.mp he
      by_cases hx : x ∈ S
      · have hy : y ∉ S := fun hy => h (iff_of_true hx hy)
        exact mem_image.mpr ⟨(x,y), mem_product.mpr ⟨hx, mem_compl.mpr hy⟩, rfl⟩
      have hy : y ∈ S := by tauto
      exact mem_image.mpr ⟨(y,x), mem_product.mpr ⟨hy, mem_compl.mpr hx⟩, Sym2.eq_swap⟩
  exact (card_le_card hs).trans (card_image_le.trans_eq (card_product _ _))

lemma product_bound (S : Finset V) : 4*(S.card * Sᶜ.card) ≤ Fintype.card V ^ 2 := by
  rw [← card_add_card_compl S]
  nlinarith only [two_mul_le_add_sq S.card Sᶜ.card]

structure Cut (U : Finset (Sym2 V)) (S : Finset V) (t : ℕ) : Prop where
  miss : (cross S \ U).card ≤ 3*t
  large : Fintype.card V ≤ 8 * S.card
  large' : Fintype.card V ≤ 8 * Sᶜ.card
  pos : 0 < t

variable {t : ℕ}

lemma cut (hu : U ⊆ links V) (hs : (internal U S).card * 2 + 4*U.card ≤ Fintype.card V ^ 2)
    (near : Fintype.card V ^ 2 / 4 < U.card+t) (ht : 100000*t ≤ Fintype.card V ^ 2) :
    Cut U S t := by
  have h1 := card_le_card (cross_subset (S := S) hu)
  have h2 := cross_upper S
  have h3 := product_bound S
  have h4 := card_sdiff_add_card_eq_card (internal_subset U S)
  have hb : Fintype.card V ^ 2 ≤ 8 * (S.card * Sᶜ.card) := by omega
  have hp : 0 < Fintype.card V := by
    by_contra! h
    have he : Fintype.card V = 0 := by omega
    rw [he, zero_pow (by decide : (2 : ℕ) ≠ 0)] at ht near hs
    omega
  refine ⟨?_, ?_, ?_, by omega⟩
  · have hl : U \ internal U S ⊆ U ∩ cross S := subset_inter
      sdiff_subset (cross_subset hu)
    have he := card_sdiff_add_card_inter (cross S) U
    rw [inter_comm] at he
    have := card_le_card hl
    omega
  · apply Nat.le_of_mul_le_mul_right _ hp
    rw [sq, ← mul_assoc] at hb
    exact hb.trans (Nat.mul_le_mul_left _ (card_le_univ _))
  · apply Nat.le_of_mul_le_mul_right _ hp
    rw [sq, mul_comm S.card, ← mul_assoc] at hb
    exact hb.trans (Nat.mul_le_mul_left _ (card_le_univ _))

lemma Cut.pairs (hc : Cut U S t) {A B : Finset V} {T : Finset (Sym2 V)}
    (hd : ∀ x ∈ A, ∀ y ∈ B, ¬ (x ∈ S ↔ y ∈ S))
    (hf : ∀ x ∈ A, ∀ y ∈ B, s(x,y) ∈ U → s(x,y) ∈ T) :
    A.card * B.card ≤ T.card + 3*t := by
  rw [← card_product]
  apply le_trans _ ((card_union_le T (cross S \ U)).trans (Nat.add_le_add_left hc.miss _))
  apply card_le_card_of_injOn (fun p => s(p.1,p.2))
  · rintro ⟨x,y⟩ h
    obtain ⟨hx, hy⟩ := mem_product.mp h
    by_cases he : s(x,y) ∈ U
    · exact mem_union_left _ (hf x hx y hy he)
    exact mem_union_right _ (mem_sdiff.mpr ⟨mem_cross.mpr (hd x hx y hy), he⟩)
  · rintro ⟨x,y⟩ h ⟨u,v⟩ h' he
    obtain ⟨hx, _⟩ := mem_product.mp h
    obtain ⟨_, hv⟩ := mem_product.mp h'
    rcases Sym2.eq_iff.mp (show s(x,y) = s(u,v) from he) with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · rfl
    exact (hd _ hx _ hv Iff.rfl).elim

end Far
end
end DeckOne
