import SumRank.Basic

/-! # The score change from exchanging two columns -/


namespace SumRank
noncomputable section
open Finset Equiv

variable {n : ℕ} {A : Fin n → Fin n → ℝ} {B : ℝ}

def score (A : Fin n → Fin n → ℝ) (p : Perm (Fin n)) := ∑ i, A i (p i)

theorem exchange (A : Fin n → Fin n → ℝ) (p : Perm (Fin n))
    {i j : Fin n} (h : i ≠ j) :
    score A (p * swap i j) - score A p = A i (p j) + A j (p i) - A i (p i) - A j (p j) := by
  unfold score
  rw [← Finset.sum_sub_distrib]
  rw [← add_sum_erase _ _ (mem_univ i), ← add_sum_erase _ _
    (mem_erase.mpr ⟨Ne.symm h,mem_univ j⟩)]
  have van : ∑ k ∈ (univ.erase i).erase j, (A k ((p * swap i j) k) - A k (p k)) = 0 := by
    apply sum_eq_zero
    intro k hk
    simp only [mem_erase] at hk
    rw [Perm.mul_apply, swap_apply_of_ne_of_ne hk.2.1 hk.1, sub_self]
  rw [van, Perm.mul_apply, Perm.mul_apply, swap_apply_left, swap_apply_right]
  linarith

theorem Gap.swap (h : Gap A B) {i j : Fin n} (hij : i ≠ j) : B < loss A i j := by
  have ne : Equiv.swap i j ≠ (1 : Perm (Fin n)) := by
    intro eq
    have := Equiv.congr_fun eq i
    exact hij (by simpa using this.symm)
  have aux := h _ ne
  change B < score A 1 - score A (Equiv.swap i j) at aux
  have s := exchange A 1 hij
  rw [one_mul, Perm.one_apply, Perm.one_apply] at s
  unfold loss
  linarith

end
end SumRank
