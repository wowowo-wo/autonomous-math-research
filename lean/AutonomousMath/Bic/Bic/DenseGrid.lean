import Bic.GridChoice

/-! # Simultaneous good samples -/
noncomputable section
open Finset
namespace Bic.Rank.Grid

variable {X : Type*} [PseudoMetricSpace X] {a b : ℝ → X} {L D ε ρ κ e : ℝ}

theorem samples (H : Trial a b L D ε ρ κ e) :
    ∃ (S : Finset Idx) (w : Idx → ℝ),
      D^3 ≤ 8192*S.card*L*ρ*ε ∧ ∀ i ∈ S, Sample a b L D κ ε ρ i (w i) := by
  classical
  let A := rect L D ε ρ
  let f := mass a b L D κ ε ρ
  let good := fun i => f i ≤ 32768*ε
  let S := A.filter good
  have he := H.eps
  have ht : (A.card:ℝ) ≤ 2*S.card := by
    have hs : (∑ i ∈ A, (if good i then (32768*ε) else 0))+∑ i ∈ A, f i ≥
        ∑ _i ∈ A, (32768*ε) := by
      rw [← sum_add_distrib]
      apply sum_le_sum
      intro i hi
      split
      · exact le_add_of_nonneg_right (mass_test H hi).1
      · rename_i hn
        rw [zero_add]
        exact (not_le.mp hn).le
    rw [← sum_filter,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul] at hs
    change (S.card:ℝ)*(32768*ε) + ∑ i ∈ A, f i ≥ (A.card:ℝ)*(32768*ε) at hs
    have hm : ∑ i ∈ A, f i ≤ (A.card:ℝ)*(780*ε) := mass_bound H
    apply le_of_mul_le_mul_right _ he
    linarith only [hs,hm,mul_nonneg (Nat.cast_nonneg A.card) he.le]
  have hh (i : Idx) (hi : i ∈ S) : ∃ w, Sample a b L D κ ε ρ i w :=
    (mass_test H (mem_filter.mp hi).1).2 (mem_filter.mp hi).2
  choose! w hw using hh
  refine ⟨S,w,?_,hw⟩
  unfold A rect at ht
  rw [card_product,card_range,card_range,Nat.cast_mul] at ht
  have hL := H.len
  have hρ := H.mesh
  have hD := H.pos
  have hprod := mul_le_mul (row_lower (D := D) hL he) (col_lower (D := D) hρ)
    hD.le (by positivity)
  linarith only [hprod,mul_le_mul_of_nonneg_right ht (show 0 ≤ L*ρ*ε by positivity)]

end Bic.Rank.Grid
