import Quasiflats.Signs

/-! # The obstruction to small linear distortion on the cube -/


namespace Quasiflats
noncomputable section
open Finset Equiv

namespace Cube

theorem square_sum {n m : ℕ} (v : Fin n → Fin m → ℝ) :
    (∑ s : Choice n, ∑ j, (∑ i, sign s i * v i j)^2) =
      (Fintype.card (Choice n):ℝ) * ∑ i, ∑ j, (v i j)^2 := by
  rw [sum_comm]
  simp_rw [moment (fun i => v i _)]
  rw [← mul_sum]
  congr 1
  exact sum_comm

theorem fourth_power {n m : ℕ} (v : Fin n → Fin m → ℝ) {K : ℝ}
    (axis : ∀ i, 1 ≤ K^2 * ∑ j, (v i j)^2)
    (upper : ∀ s : Choice n, ∑ j, (∑ i, sign s i * v i j)^2 ≤ K^2) :
    (n:ℝ) ≤ K^4 := by
  have a := sum_le_sum (s := univ) (fun i _ => axis i)
  have b := sum_le_sum (s := univ) (fun s _ => upper s)
  rw [square_sum] at b
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, ← mul_sum] at a
  simp only [sum_const, card_univ, nsmul_eq_mul] at b
  have h : 0 < (Fintype.card (Choice n) : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  exact a.trans ((mul_le_mul_of_nonneg_left ((mul_le_mul_iff_right₀ h).mp b)
    (sq_nonneg K)).trans_eq (by ring))

end Cube

end
end Quasiflats
