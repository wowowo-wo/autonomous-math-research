import DeckOne.Bias
import DeckOne.Extract

/-! Simultaneous edge budget and edit-distance estimates for arbitrary
labeled realizations of a list of vertex neighborhoods. -/
namespace DeckOne
open SimpleGraph Finset
open scoped Classical
noncomputable section

variable {V I J : Type} [Fintype V] [Fintype I] [Fintype J]

theorem weighted_tail (G : I → SimpleGraph V) (C : J → RootCard)
    (size : Fintype.card J ≤ Fintype.card V)
    (fit : ∀ i x, ∃ j, Fits (G i) x (C j))
    (inj : Function.Injective G) (large : 12 ≤ Fintype.card V)
    (h : ℕ) (far : ∀ i, FarFromCut (G i) h)
    (M : ℕ) (cap : ∀ i, (G i).edgeFinset.card ≤ M)
    (x y : ℕ) (hp : 0 < x) (hy : x ≤ y) :
    2^(h/400000) * Fintype.card I * (x^M*y^(Fintype.card V ^ 2/4)) ≤
      overhead (Fintype.card V) * fees (Fintype.card V) *
        ((x+y)^(Fintype.card V ^ 2/4) * y^M) := by
  obtain ⟨W,hw,good,cov⟩ := list_cover G C size fit inj large
  let R := fun c => univ.filter fun i => InCell (G i) c
  have sub : univ ⊆ W.biUnion R := by
    intro i _
    obtain ⟨c,hc,h⟩ := cov i
    exact mem_biUnion.mpr ⟨c,hc,mem_filter.mpr ⟨mem_univ _,h⟩⟩
  have all := sum_le_sum (s := W) (fun c hc =>
    bias G C size fit inj large h far c (good c hc) (R c)
      (fun _ hi => (mem_filter.mp hi).2) M x y hp hy (fun i _ => cap i))
  rw [← sum_mul,← mul_sum,sum_const_nat (fun _ _ => rfl)] at all
  rw [← card_univ,mul_assoc (overhead _)]
  exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _
    ((card_le_card sub).trans card_biUnion_le))).trans
    (all.trans (Nat.mul_le_mul_right _ hw))

theorem degree_tail (G : I → SimpleGraph V) (C : J → RootCard)
    (size : Fintype.card J ≤ Fintype.card V)
    (fit : ∀ i x, ∃ j, Fits (G i) x (C j))
    (inj : Function.Injective G) (large : 12 ≤ Fintype.card V)
    (h : ℕ) (far : ∀ i, FarFromCut (G i) h)
    (d : ℕ) (hd : 3 ≤ d) (deg : ∀ i x, (G i).degree x ≤ d) :
    2^(h/400000) * Fintype.card I ≤ overhead (Fintype.card V) *
      fees (Fintype.card V) * (reference (Fintype.card V) d *
        Fintype.card V ^ (20 * Fintype.card V)) := by
  apply extract large hd
  · exact le_trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide)
      (by omega : h/400000 ≤ h/100000))) (list_tail G C size fit inj large h far)
  · exact weighted_tail G C size fit inj large h far _ (fun i => edge_limit (G i) d (deg i))

end
end DeckOne
