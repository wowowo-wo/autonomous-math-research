import DeckOne.Structure
import DeckOne.BoxWeight

/-! Cost of fixing a sparse rectangle of the free pairs. -/
namespace DeckOne
open SimpleGraph Finset
open scoped Classical
noncomputable section

theorem thin_choices {q t : ℕ} (hq : 4*t ≤ q) :
    2^t * choices q (q/8) ≤ 2^q := by
  have sz : 2^(q+t) * 3^(q/8) ≤ 3^q := by
    have h : 2^(q+t) ≤ 3^(q-q/8) := by
      apply (Nat.pow_le_pow_iff_left (n := 2) (by decide)).mp
      rw [← pow_mul,← pow_mul]
      calc
        _ ≤ 2^(3*(q-q/8)) := Nat.pow_le_pow_right (by decide) (by omega)
        _ = (2^3)^(q-q/8) := pow_mul _ _ _
        _ ≤ (3^2)^(q-q/8) := Nat.pow_le_pow_left (by decide) _
        _ = _ := by rw [← pow_mul, mul_comm 2]
    exact (Nat.mul_le_mul_right _ h).trans_eq
      (by rw [← pow_add,Nat.sub_add_cancel (by omega)])
  have w := Box.weighted (J := q/8) (q := q) (show 1 ≤ 3 by decide)
  rw [one_pow,one_mul] at w
  apply Nat.le_of_mul_le_mul_right _ (by positivity : 0 < 3^q)
  rw [mul_assoc]
  apply (Nat.mul_le_mul_left _ w).trans
  have p := Nat.mul_le_mul_left (2^q) sz
  apply le_trans _ p
  rw [pow_add,show (1+3:ℕ) = 2*2 by decide, mul_pow]
  exact le_of_eq (by ring)

variable {V I : Type} [Fintype V] {c : Cell (Sym2 V)}
variable {G : I → SimpleGraph V} {F : Finset I} {U : Finset (Sym2 V)}

theorem agree_cell {i j : I} (a : InCell (G i) c) (b : InCell (G j) c)
    (inside : ∀ x ∈ c.1, x ∈ (G i).edgeFinset ↔ x ∈ (G j).edgeFinset) :
    G i = G j := by
  apply edgeSet_injective
  ext e
  by_cases h : e ∈ c.1
  · simpa only [mem_edgeFinset] using inside e h
  by_cases d : e.IsDiag
  · exact iff_of_false (fun p => (G i).not_isDiag_of_mem_edgeSet p d)
      (fun p => (G j).not_isDiag_of_mem_edgeSet p d)
  have l : e ∈ links V := mem_filter.mpr ⟨mem_univ _,d⟩
  exact (a e l h).trans (b e l h).symm

theorem cell_size (inj : Function.Injective G) (fixed : ∀ i ∈ F, InCell (G i) c) :
    F.card ≤ 2^c.1.card := by
  rw [← card_powerset]
  apply card_le_card_of_injOn (fun i => c.1 ∩ (G i).edgeFinset)
  · exact fun _ _ => mem_powerset.mpr inter_subset_left
  intro i hi j hj eq
  apply inj
  apply agree_cell (fixed i hi) (fixed j hj)
  intro x hx
  simpa [hx] using Finset.ext_iff.mp eq x

theorem thin_size {t : ℕ} (inj : Function.Injective G) (fixed : ∀ i ∈ F, InCell (G i) c)
    (sub : U ⊆ c.1) (many : 4*t ≤ U.card)
    (sparse : ∀ i ∈ F, 8*(U ∩ (G i).edgeFinset).card ≤ U.card) :
    2^t * F.card ≤ 2^c.1.card := by
  let B := (range (U.card/8+1)).biUnion fun j => powersetCard j U
  have valid (i : I) (hi : i ∈ F) : U ∩ (G i).edgeFinset ∈ B := by
    have l := sparse i hi
    exact mem_biUnion.mpr ⟨_,mem_range.mpr (by omega :
        (U ∩ (G i).edgeFinset).card < _),
      mem_powersetCard.mpr ⟨inter_subset_left,rfl⟩⟩
  have bc : B.card ≤ choices U.card (U.card/8) :=
    card_biUnion_le.trans (sum_le_sum fun j _ => by rw [card_powersetCard])
  have h : F.card ≤ (B ×ˢ (c.1 \ U).powerset).card := by
    apply card_le_card_of_injOn (fun i => (U ∩ (G i).edgeFinset,
      (c.1 \ U) ∩ (G i).edgeFinset))
    · exact fun i hi => mem_product.mpr ⟨valid i hi,mem_powerset.mpr inter_subset_left⟩
    intro i hi j hj eq
    obtain ⟨a,b⟩ := Prod.mk.inj eq
    apply inj
    apply agree_cell (fixed i hi) (fixed j hj)
    intro x hx
    by_cases hu : x ∈ U
    · simpa [hu] using Finset.ext_iff.mp a x
    · simpa [hu,hx] using Finset.ext_iff.mp b x
  rw [card_product,card_powerset] at h
  apply (Nat.mul_le_mul_left _ h).trans
  rw [← mul_assoc]
  apply (Nat.mul_le_mul_right _ ((Nat.mul_le_mul_left _ bc).trans (thin_choices many))).trans
  rw [← pow_add,add_comm,card_sdiff_add_card_eq_card sub]

end
end DeckOne
