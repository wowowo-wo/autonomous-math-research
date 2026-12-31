import Rips.Records

namespace Rips
open Classical Finset
variable {X : Type} [Fintype X] [MetricSpace X] {m : ℕ}

private theorem prior_sum (π : Fin m → X → X) (r : Fin m → ℝ) :
    (∑ i, ∑ s ∈ bigPrior π r i, (4:ℕ)^s.card) ≤
      ∑ i, ∑ s ∈ nonsing (π i) (r i), (4:ℕ)^s.card := by
  let P := univ.filter fun i : Fin m => 0 < i.val
  let pred := fun i : Fin m => (⟨i.val-1,by omega⟩ : Fin m)
  have inj : Set.InjOn pred P := by
    intro i hi j hj e
    have a := (mem_filter.mp hi).2
    have b := (mem_filter.mp hj).2
    have h : i.val-1 = j.val-1 := congrArg Fin.val e
    omega
  let w := fun i => ∑ s ∈ nonsing (π i) (r i), (4:ℕ)^s.card
  calc
    _ = ∑ i ∈ P, w (pred i) := by
      unfold P
      rw [sum_filter]
      apply sum_congr rfl
      intro i _
      split
      · rename_i h
        unfold bigPrior prior
        rw [dite_eq_left h]
        rfl
      · rename_i h
        have emp : bigPrior π r i = ∅ := by
          unfold bigPrior prior
          rw [dite_eq_right h]
          apply eq_empty_of_forall_notMem
          intro s hs
          obtain ⟨hs,b⟩ := mem_filter.mp hs
          obtain ⟨x,_,rfl⟩ := mem_image.mp hs
          simp at b
        rw [emp,sum_empty]
    _ = ∑ i ∈ P.image pred, w i := (sum_image inj).symm
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => Nat.zero_le _)

private theorem size_aux (π : Fin m → X → X) (r : Fin m → ℝ)
    (d : (∑ i, (changed π i).card) ≤ Fintype.card X) :
    ((full π r).card : ℝ) ≤ 4 * Fintype.card X +
      2 * ∑ i, ∑ s ∈ nonsing (π i) (r i), (4:ℝ)^s.card := by
  have a : (start X).card ≤ Fintype.card X :=
    card_image_le.trans_eq card_univ
  have b := (card_le_card (records_cover π r)).trans (card_union_le _ _)
  have c := (card_biUnion_le (s := univ) (t := records π r)).trans
    (sum_le_sum fun i _ => records_card π r i)
  rw [sum_add_distrib,sum_add_distrib,← mul_sum] at c
  have e := prior_sum π r
  have goal : (full π r).card ≤ 4 * Fintype.card X +
      2 * ∑ i, ∑ s ∈ nonsing (π i) (r i), (4:ℕ)^s.card := by omega
  exact_mod_cast goal

theorem full_bound [LinearOrder X] (f : Fin m → X → X)
    (nested : ∀ i j : Fin m, i ≤ j → ∀ x y, f i x = f i y → f j x = f j y)
    (r : Fin m → ℝ) :
    ((full (rep f) r).card : ℝ) ≤ 4 * Fintype.card X +
      2 * ∑ i, ∑ s ∈ nonsing (rep f i) (r i), (4:ℝ)^s.card := by
  apply size_aux
  refine le_trans ?_ (changed_bound f nested)
  apply sum_le_sum
  intro i _
  apply card_le_card
  intro x hx
  simpa [changed] using hx

end Rips
