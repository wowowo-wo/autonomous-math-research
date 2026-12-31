import Entropic.Regular
import Mathlib.Algebra.Order.BigOperators.Group.Finset

namespace Entropic.Regular
open Finset Classical
noncomputable section
variable {X : Type} [Fintype X] (G : Regular X) (α : X → ℝ) (k : ℝ)

private theorem erased {x y : X} (h : y ∈ G.N x) :
    (((G.N x).erase y).card : ℝ) = G.q := by
  rw [card_erase_of_mem h,G.card,Nat.cast_sub (by have := G.large; omega),Nat.cast_one,q]

theorem edge_max (hk : 1 ≤ k) (hm : ∀ x, α x ≤ G.d / k)
    (i : ℕ) (x y : X) : G.edge α i x y ≤ 1/k := by
  have kp : 0 < k := by linarith
  induction i generalizing x y with
  | zero =>
    rw [edge]
    split
    · apply (div_le_iff₀ G.dp).mpr
      simpa [div_eq_mul_inv,mul_comm] using hm x
    positivity
  | succ i ih =>
    rw [edge]
    split
    · rename_i h
      apply (div_le_iff₀ G.qp).mpr
      apply le_trans (sum_le_sum (fun z _ => ih z x))
      rw [sum_const,nsmul_eq_mul,G.erased h,mul_comm]
    positivity

theorem maximum (hk : 1 ≤ k) (hm : ∀ x, α x ≤ G.d / k)
    (i : ℕ) (x : X) : G.K α i x ≤ G.d / k := by
  cases i with
  | zero => exact hm x
  | succ i =>
    rw [K]
    apply le_trans (sum_le_sum fun z _ => G.edge_max α k hk hm i z x)
    rw [sum_const,nsmul_eq_mul,G.card,← mul_div_assoc,mul_one]

def active (i : ℕ) := univ.filter fun p : X × X => G.edge α i p.1 p.2 ≠ 0

private theorem active_adj {i : ℕ} {x y : X} (h : G.edge α i x y ≠ 0) : y ∈ G.N x := by
  by_contra hn
  cases i <;> simp [edge,hn] at h

private theorem active_start (hs : ((univ.filter fun x => α x ≠ 0).card : ℝ) ≤ k) :
    ((G.active α 0).card : ℝ) ≤ k * G.d := by
  let S := univ.filter fun x => α x ≠ 0
  let B (x : X) := (G.N x).image (fun y => (x,y))
  have sub : G.active α 0 ⊆ S.biUnion B := by
    rintro ⟨x,y⟩ h
    have he : G.edge α 0 x y ≠ 0 := (mem_filter.mp h).2
    have hx : α x ≠ 0 := by intro e; simp [edge,e] at he
    exact mem_biUnion.mpr ⟨x,mem_filter.mpr ⟨mem_univ _,hx⟩,
      mem_image_of_mem _ (G.active_adj α he)⟩
  have bound : (G.active α 0).card ≤ S.card * G.d := by
    calc
      _ ≤ ∑ x ∈ S, (B x).card := (card_le_card sub).trans card_biUnion_le
      _ ≤ ∑ _x ∈ S, G.d := sum_le_sum fun x _ => card_image_le.trans_eq (G.card x)
      _ = _ := by simp
  exact (show ((G.active α 0).card : ℝ) ≤ (S.card : ℝ)*G.d by exact_mod_cast bound).trans
    (mul_le_mul_of_nonneg_right hs G.dp.le)

private theorem active_step (i : ℕ) :
    ((G.active α (i+1)).card : ℝ) ≤ (G.active α i).card * G.q := by
  let B (p : X × X) := ((G.N p.2).erase p.1).image (fun y => (p.2,y))
  have sub : G.active α (i+1) ⊆ (G.active α i).biUnion B := by
    rintro ⟨x,y⟩ h
    have he : G.edge α (i+1) x y ≠ 0 := (mem_filter.mp h).2
    have hy := G.active_adj α he
    have nz : ∃ z ∈ (G.N x).erase y, G.edge α i z x ≠ 0 := by
      by_contra! hz
      rw [edge,ite_eq_left hy,sum_eq_zero hz,zero_div] at he
      contradiction
    obtain ⟨z,hz,hzx⟩ := nz
    exact mem_biUnion.mpr ⟨(z,x),mem_filter.mpr ⟨mem_univ _,hzx⟩,
      mem_image_of_mem _ (mem_erase.mpr ⟨Ne.symm (mem_erase.mp hz).1,hy⟩)⟩
  have h := (card_le_card sub).trans card_biUnion_le
  apply (Nat.cast_le (α := ℝ) |>.mpr h).trans
  rw [Nat.cast_sum]
  calc
    _ ≤ ∑ _p ∈ G.active α i, G.q := by
      refine sum_le_sum fun p hp => ?_
      have ht : G.edge α i p.1 p.2 ≠ 0 := (mem_filter.mp hp).2
      exact (Nat.cast_le.mpr card_image_le).trans_eq (G.erased (G.flip.mp (G.active_adj α ht)))
    _ = _ := by rw [sum_const,nsmul_eq_mul]

theorem size (hk : 1 ≤ k) (hs : ((univ.filter fun x => α x ≠ 0).card : ℝ) ≤ k)
    (i : ℕ) : ((univ.filter fun x => G.K α i x ≠ 0).card : ℝ) ≤ 2*k*G.q^i := by
  have aux (j : ℕ) : ((G.active α j).card : ℝ) ≤ 2*k*G.q^(j+1) := by
    induction j with
    | zero =>
      apply (G.active_start α k hs).trans
      rw [pow_one]
      have h : (G.d : ℝ) ≤ 2*G.q := by unfold q; linarith [G.big]
      linarith [mul_le_mul_of_nonneg_left h (by linarith : 0 ≤ k)]
    | succ j ih =>
      rw [pow_succ G.q (j+1),← mul_assoc]
      exact (G.active_step α j).trans (mul_le_mul_of_nonneg_right ih G.qp.le)
  cases i with
  | zero =>
    rw [K,pow_zero]
    linarith
  | succ i =>
    have sub : (univ.filter fun x => G.K α (i+1) x ≠ 0) ⊆ (G.active α i).image Prod.snd := by
      intro x hx
      have he := (mem_filter.mp hx).2
      by_contra hn
      apply he
      rw [K]
      refine sum_eq_zero fun y _ => ?_
      by_contra h
      exact hn (mem_image.mpr ⟨(y,x),mem_filter.mpr ⟨mem_univ _,h⟩,rfl⟩)
    exact (Nat.cast_le.mpr ((card_le_card sub).trans card_image_le)).trans (aux i)

end
end Entropic.Regular
