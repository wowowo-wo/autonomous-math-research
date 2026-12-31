import Entropic.Head

namespace Entropic.Regular
open Finset Classical
noncomputable section
variable {X : Type} [Fintype X] (G : Regular X) (E : Finset (X × X))

def reached (i : ℕ) := univ.filter fun p => G.directed E i p ≠ 0

theorem reach_size (valid : ∀ p ∈ E, p.2 ∈ G.N p.1) (t : ℕ) :
    ((G.reached E t).card : ℝ) ≤ E.card * G.q^t := by
  induction t with
  | zero =>
    have sub : G.reached E 0 ⊆ E := by
      intro p hp
      by_contra h
      exact (mem_filter.mp hp).2 (ite_eq_right h)
    rw [pow_zero,mul_one]
    exact Nat.cast_le.mpr (card_le_card sub)
  | succ i ih =>
    let B (p : X × X) := ((G.N p.2).erase p.1).image (fun y => (p.2,y))
    have sub : G.reached E (i+1) ⊆ (G.reached E i).biUnion B := by
      rintro ⟨x,y⟩ h
      have he : G.move (G.directed E i) (x,y) ≠ 0 := (mem_filter.mp h).2
      have hy : y ∈ G.N x := Classical.byContradiction fun hn => he (G.move_legal _ x y hn)
      have nz : ∃ z ∈ (G.N x).erase y, G.directed E i (z,x) ≠ 0 := by
        by_contra! hz
        simp only [move,ite_eq_left hy,sum_eq_zero hz,zero_div] at he
        contradiction
      obtain ⟨z,hz,hzx⟩ := nz
      exact mem_biUnion.mpr ⟨(z,x),mem_filter.mpr ⟨mem_univ _,hzx⟩,
        mem_image_of_mem _ (mem_erase.mpr ⟨Ne.symm (mem_erase.mp hz).1,hy⟩)⟩
    have h := (card_le_card sub).trans card_biUnion_le
    apply (Nat.cast_le (α := ℝ) |>.mpr h).trans
    rw [Nat.cast_sum,pow_succ,← mul_assoc]
    calc
      _ ≤ ∑ _p ∈ G.reached E i, G.q := by
        refine sum_le_sum fun p hp => ?_
        have ht : p.2 ∈ G.N p.1 := by
          by_contra hn
          exact (mem_filter.mp hp).2 (G.legal E valid i p.1 p.2 hn)
        apply (Nat.cast_le.mpr (card_image_le (f := fun y => (p.2,y))
          (s := (G.N p.2).erase p.1))).trans
        rw [card_erase_of_mem (G.flip.mp ht),G.card,Nat.cast_sub (by have := G.large; omega),
          Nat.cast_one,q]
      _ = ((G.reached E i).card : ℝ) * G.q := by rw [sum_const,nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right ih G.qp.le

end
end Entropic.Regular
