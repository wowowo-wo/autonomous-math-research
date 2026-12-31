import DeckOne.MatrixTransfer
import Mathlib.Data.Sym.Card

/-! Row-regular binary matrices are most numerous at constant column sums.
The unit-transfer step follows the counting argument in Berger, arXiv:1212.5443,
Theorem 10 and Corollary 3. -/
namespace DeckOne
open Finset
namespace Margins

variable {m k : ℕ} {f : Fin m → ℕ} {i j : Fin m}

def excess (k : ℕ) (f : Fin m → ℕ) := ∑ x, (f x - k)

lemma excess_lt (hi : k < f i) (hj : f j < k) :
    excess k (shift i j f) < excess k f := by
  apply sum_lt_sum
  · intro x _
    unfold shift
    by_cases hx : x = j
    · subst x
      split <;> simp <;> omega
    rw [ite_eq_right hx]
    split <;> omega
  · exact ⟨i, mem_univ _, by simp [shift]; omega⟩

lemma unequal (ht : ∑ i, f i = m * k) (hne : ¬ ∀ i, f i = k) :
    (∃ i, k < f i) ∧ (∃ j, f j < k) := by
  have heq : ∑ i, f i = ∑ _i : Fin m, k := by simp [ht]
  obtain ⟨i, hi⟩ := not_forall.mp hne
  constructor
  · by_contra! h
    exact (sum_lt_sum (s := univ) (f := f) (g := fun _ => k) (fun j _ => h j)
      ⟨i, mem_univ _, lt_of_le_of_ne (h i) hi⟩).ne heq
  · by_contra! h
    exact (sum_lt_sum (s := univ) (f := fun _ => k) (g := f) (fun j _ => h j)
      ⟨i, mem_univ _, lt_of_le_of_ne (h i) (Ne.symm hi)⟩).ne heq.symm

lemma maximum (k : ℕ) (f : Fin m → ℕ) : (fiber k f).card ≤ (balanced m k).card := by
  by_cases he : (fiber k f).Nonempty
  · obtain ⟨B, hB⟩ := he
    obtain ⟨hr, hf⟩ := mem_filter.mp hB
    by_cases hc : ∀ i, f i = k
    · apply card_le_card
      intro C hC
      obtain ⟨hc', hcf⟩ := mem_filter.mp hC
      refine mem_filter.mpr ⟨mem_univ _, mem_rows.mp hc', fun y => ?_⟩
      exact (congrFun hcf y).trans (hc y)
    have ht := total hr
    rw [hf] at ht
    obtain ⟨⟨i, hi⟩, ⟨j, hj⟩⟩ := unequal ht hc
    exact (transfer (by omega : f j + 1 < f i)).trans (maximum k (shift i j f))
  simp [not_nonempty_iff_eq_empty.mp he]
termination_by excess k f
decreasing_by exact excess_lt hi hj

def encode (f : Fin m → ℕ) := ∑ i, Multiset.replicate (f i) i

lemma decode (f : Fin m → ℕ) (j : Fin m) : (encode f).count j = f j := by
  change (Multiset.map (fun i => Multiset.replicate (f i) i) univ.val).sum.count j = f j
  rw [Multiset.count_sum]
  change (∑ i, (Multiset.replicate (f i) i).count j) = f j
  simp [Multiset.count_replicate]

lemma num_margins :
    ((rows m k).image margin).card ≤ (m * (k+1)).choose m := by
  let S := (rows m k).image margin
  have hs (p : S) : (encode p.val).card = m*k := by
    obtain ⟨B, hB, hf⟩ := mem_image.mp p.property
    rw [← hf, encode, Multiset.card_sum]
    simpa using total hB
  let code : S → Sym (Fin m) (m*k) := fun p => ⟨encode p.val, hs p⟩
  have hinj : Function.Injective code := by
    intro p q he
    have he' : encode p.val = encode q.val := congrArg Subtype.val he
    apply Subtype.ext
    funext j
    rw [← decode p.val j, he', decode]
  have hcard := Fintype.card_le_of_injective code hinj
  rw [Sym.card_sym_eq_choose, Fintype.card_fin, Fintype.card_coe] at hcard
  rw [Nat.mul_succ, ← Nat.choose_symm (by omega : m ≤ m*k+m), Nat.add_sub_cancel]
  exact hcard.trans (Nat.choose_le_choose _ (by omega))

end Margins

open Margins in
theorem balanced_lower (m k : ℕ) :
    (m.choose k)^m ≤ (balanced m k).card * ((m*(k+1)).choose m) := by
  rw [← rows_card]
  exact (card_le_mul_card_image_of_maps_to (f := margin)
    (fun _ hx => mem_image_of_mem margin hx) (balanced m k).card
    (fun f _ => maximum k f)).trans (Nat.mul_le_mul_left _ num_margins)

end DeckOne
