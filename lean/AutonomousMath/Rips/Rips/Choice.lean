import Rips.Winner

namespace Rips
open Finset Classical
noncomputable section
variable {J X : Type}

theorem select_weighted (T : Finset J) (S : Finset X) (v : X → ℝ)
    (hv : ∀ x ∈ S, 0 ≤ v x) (h : 0 < ∑ x ∈ S, v x)
    (w b : J → ℝ) (hw : ∀ j ∈ T, 0 ≤ w j) (c : J → X → ℝ)
    (hc : ∀ j ∈ T, (∑ x ∈ S, v x*c j x) ≤ b j*(∑ x ∈ S, v x)) :
    ∃ x ∈ S, (∑ j ∈ T, w j*c j x) ≤ ∑ j ∈ T, w j*b j := by
  have hs : S.Nonempty := by
    by_contra hn
    rw [not_nonempty_iff_eq_empty.mp hn,sum_empty] at h
    exact lt_irrefl _ h
  obtain ⟨x,hx,hmin⟩ := exists_min_image S (fun x => ∑ j ∈ T, w j*c j x) hs
  refine ⟨x,hx,?_⟩
  apply le_of_mul_le_mul_left _ h
  calc
    _ ≤ ∑ y ∈ S, v y * ∑ j ∈ T, w j*c j y := by
      rw [sum_mul]
      exact sum_le_sum fun y hy => mul_le_mul_of_nonneg_left (hmin _ hy) (hv _ hy)
    _ ≤ _ := by
      simp only [mul_sum]
      rw [sum_comm]
      refine sum_le_sum fun j hj => ?_
      have a := mul_le_mul_of_nonneg_left (hc j hj) (hw j hj)
      simpa only [mul_sum,mul_left_comm,mul_comm,mul_assoc] using a

end
end Rips
