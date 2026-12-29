import SumRank.Bonus

/-! # The inclusion or exclusion of the infimal error -/


namespace SumRank
noncomputable section
open Finset Equiv

namespace Bonus
variable {n K : ℕ} {c B : ℝ}

theorem positions (x y : Fin n → Label)
    (hx : Function.Injective x) (hy : Function.Injective y) (hn : 2*K+4 ≤ n) :
    ∃ i j, i ≠ j ∧ K ≤ (x i).1 ∧ K ≤ (x j).1 ∧ x i ≠ y j ∧ x j ≠ y i := by
  let low := univ.filter fun i => (x i).1 < K
  let S := univ.filter fun i => ¬ (x i).1 < K
  have bound : low.card ≤ K*2 := by
    rw [← card_image_of_injective low hx]
    have sub : low.image x ⊆ (range K) ×ˢ (univ : Finset Bool) := by
      intro z hz
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
      exact mem_product.mpr ⟨mem_range.mpr (mem_filter.mp hi).2,mem_univ _⟩
    simpa using card_le_card sub
  have cnt : low.card + S.card = n := by
    simpa only [card_univ,Fintype.card_fin] using card_filter_add_card_filter_not (s := univ) (fun i => (x i).1 < K)
  obtain ⟨i,h⟩ := card_pos.mp (show 0 < S.card by omega)
  by_contra bad
  let T := S.erase i
  have rem : T.card = S.card - 1 := card_erase_of_mem h
  have first : (T.filter fun j => x i = y j).card ≤ 1 := by
    refine card_le_one.mpr fun j a k b => hy ?_
    exact (mem_filter.mp a).2.symm.trans (mem_filter.mp b).2
  have eq (j : Fin n) (m : j ∈ T.filter fun j => ¬ x i = y j) : x j = y i := by
    obtain ⟨tj,u⟩ := mem_filter.mp m
    obtain ⟨ne,sj⟩ := mem_erase.mp tj
    exact of_not_not fun w => bad ⟨i,j,ne.symm,le_of_not_gt (mem_filter.mp h).2,
      le_of_not_gt (mem_filter.mp sj).2,u,w⟩
  have sec : (T.filter fun j => ¬ x i = y j).card ≤ 1 :=
    card_le_one.mpr fun j a k b => hx ((eq j a).trans (eq k b).symm)
  have total := card_filter_add_card_filter_not (s := T) (fun j => x i = y j)
  omega

theorem tail_bound (o : Bool) (hc : 0 ≤ c) (hb : 0 ≤ B)
    (cut : ∀ i ≥ K, bonus o c i ≤ B/2) : B ∈ errors (dist o c) := by
  refine ⟨hb,2*K+4,by omega,?_⟩
  intro x y g
  have hx : Function.Injective x := by
    intro i j eq
    by_contra bad
    have l := g.swap bad
    simp only [loss,eq] at l
    linarith
  have hy : Function.Injective y := by
    intro i j eq
    by_contra bad
    have l := g.swap bad
    simp only [loss,eq] at l
    linarith
  obtain ⟨i,j,ne,s,t,a,b⟩ := positions x y hx hy (K := K) le_rfl
  have h := g.swap ne
  unfold loss at h
  linarith only [h,cut _ s,cut _ t,lower o hc a,lower o hc b,upper o hc (x i) (y i),
    upper o hc (x j) (y j)]

theorem obstruction (o : Bool) (h : ∀ i, B/2 < bonus o c i) :
    B ∉ errors (dist o c) := by
  rintro ⟨nn,n,_,adm⟩
  apply adm (fun i => (i.val,false)) (fun i => (i.val,true))
  intro p ne
  let v (i : Fin n) := bonus o c i.val - (if i.val = (p i).val then bonus o c i.val else 0)
  have cost : B < ∑ i, v i := by
    obtain ⟨i,lt⟩ := descent p ne
    have mv := p.injective.ne lt.ne
    have bound : ∑ j ∈ ({i,p i} : Finset (Fin n)), v j ≤ ∑ j, v j := by
      refine sum_le_sum_of_subset_of_nonneg (subset_univ _) ?_
      intro k _ _
      unfold v
      split
      · simp
      linarith [h k.val]
    apply lt_of_lt_of_le _ bound
    rw [sum_pair lt.ne']
    simp only [v,ite_eq_right (show i.val ≠ (p i).val from fun g => lt.ne' (Fin.ext g)),
      ite_eq_right (show (p i).val ≠ (p (p i)).val from fun g => mv.symm (Fin.ext g)),sub_zero]
    linarith only [h i.val,h (p i).val]
  have eq := Equiv.sum_comp p (fun i => rad c i.val)
  simp only [dist,Prod.mk.injEq,Bool.false_eq_true,and_false,ite_false,ite_true,sum_add_distrib]
  simp only [v,sum_sub_distrib] at cost
  linarith only [eq,cost]

end Bonus

end
end SumRank
