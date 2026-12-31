import Exactness.UniformSet

namespace Exactness
open Classical Finset

theorem law_near {I : Type} (A B : Finset I) (ha : A.Nonempty) (hb : B.Nonempty)
    {δ : ℝ} (hd : 0 < δ)
    (diff : ((A \ B).card : ℝ) + ((B \ A).card : ℝ) ≤ δ * ((A ∩ B).card : ℝ)) :
    Close (law A ha) (law B hb) δ := by
  intro J
  have mass (S : Finset I) (hs : S.Nonempty) :
      ∑ i ∈ J, (law S hs).weight i = ((J ∩ S).card : ℝ) / S.card := by
    simp only [law, ← sum_filter, sum_const, nsmul_eq_mul, mul_one_div]
    rw [show J.filter (· ∈ S) = J ∩ S by ext; simp]
  rw [mass A ha, mass B hb]
  have pa : (0 : ℝ) < A.card := by exact_mod_cast card_pos.mpr ha
  have pb : (0 : ℝ) < B.card := by exact_mod_cast card_pos.mpr hb
  have ja : ((J ∩ A).card : ℝ) ≤ A.card := by exact_mod_cast card_le_card inter_subset_right
  have ib : ((A ∩ B).card : ℝ) ≤ B.card := by exact_mod_cast card_le_card inter_subset_right
  have jt : ((J ∩ A).card : ℝ) ≤ ((J ∩ B).card : ℝ) + ((A \ B).card : ℝ) := by
    exact_mod_cast (card_le_card (show J ∩ A ⊆ (J ∩ B) ∪ (A \ B) by
      intro i hi
      simp at hi ⊢
      by_cases h : i ∈ B <;> simp [h,hi])).trans (card_union_le _ _)
  have bt : (B.card : ℝ) ≤ (A.card : ℝ) + ((B \ A).card : ℝ) := by
    exact_mod_cast (card_le_card (show B ⊆ A ∪ (B \ A) by
      intro i hi
      by_cases h : i ∈ A <;> simp [h,hi])).trans (card_union_le _ _)
  have da := diff.trans (mul_le_mul_of_nonneg_left ib hd.le)
  field_simp
  linarith [mul_le_mul_of_nonneg_right da pa.le,
    mul_le_mul_of_nonneg_left bt (Nat.cast_nonneg (α := ℝ) (J ∩ A).card),
    mul_le_mul_of_nonneg_right ja (Nat.cast_nonneg (α := ℝ) (B \ A).card),
    mul_le_mul_of_nonneg_right jt pa.le]

private theorem yu_one {I : Type} {p q : Row I} {c ε : ℝ} (hp : Flat p c)
    (A B : Finset I) (ha : ∀ i, i ∈ A ↔ p.weight i ≠ 0)
    (hb : ∀ i, i ∈ B ↔ q.weight i ≠ 0) (he : 0 < ε)
    (bp : Close p q (min (ε/4) (1/2))) :
    ((A \ B).card : ℝ) ≤ ε/2 * ((A ∩ B).card : ℝ) := by
  have mass (S : Finset I) (hs : S ⊆ A) :
      ∑ i ∈ S, p.weight i = (S.card : ℝ)*c := by
    rw [sum_congr rfl (fun i hi => (hp.2.2 i).resolve_left ((ha i).mp (hs hi))),
      sum_const,nsmul_eq_mul]
  have total := p.sum_eq A fun i hi => not_not.mp (mt (ha i).mpr hi)
  rw [mass A (Subset.refl _)] at total
  have zero : ∑ i ∈ A \ B, q.weight i = 0 :=
    sum_eq_zero fun i hi => not_not.mp (mt (hb i).mpr (mem_sdiff.mp hi).2)
  have small := bp (A \ B)
  rw [mass _ sdiff_subset, zero, zero_add, le_min_iff] at small
  have split : ((A \ B).card : ℝ) + ((A ∩ B).card : ℝ) = A.card := by
    exact_mod_cast card_sdiff_add_card_inter A B
  have low : 1/2 ≤ ((A ∩ B).card : ℝ)*c := by
    linarith [congrArg (fun r : ℝ => r*c) split, small.2]
  apply le_of_mul_le_mul_right _ hp.2.1
  nlinarith [mul_le_mul_of_nonneg_left low he.le, small.1]

theorem yu_small {I : Type} {p q : Row I} {c d ε : ℝ} (hp : Flat p c) (hq : Flat q d)
    (A B : Finset I) (ha : ∀ i, i ∈ A ↔ p.weight i ≠ 0)
    (hb : ∀ i, i ∈ B ↔ q.weight i ≠ 0) (he : 0 < ε)
    (bp : Close p q (min (ε/4) (1/2))) (bq : Close q p (min (ε/4) (1/2))) :
    ((A \ B).card : ℝ) + ((B \ A).card : ℝ) ≤ ε * ((A ∩ B).card : ℝ) := by
  have h := yu_one hq B A hb ha he bq
  rw [inter_comm] at h
  linarith [yu_one hp A B ha hb he bp]

end Exactness
