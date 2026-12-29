import Quasiflats.Size
import Mathlib.Analysis.Real.Sqrt

/-! # Coordinate comparisons for Euclidean distance -/

namespace Quasiflats
noncomputable section
open Finset

def euclid {n : ℕ} (x y : Fin n → ℝ) := Real.sqrt (∑ i, (x i - y i)^2)

theorem euclid_le {n : ℕ} {x y : Fin n → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ i, |x i - y i| ≤ C) : euclid x y ≤ Real.sqrt n * C := by
  have bound : ∑ i, (x i - y i)^2 ≤ (n : ℝ) * C^2 := by
    calc
      _ ≤ ∑ _i : Fin n, C^2 := by
        apply sum_le_sum
        intro i _
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (h i) _
      _ = _ := by simp [nsmul_eq_mul]
  unfold euclid
  exact (Real.sqrt_le_sqrt bound).trans_eq (by
    rw [Real.sqrt_mul (Nat.cast_nonneg n), Real.sqrt_sq hC])

theorem sum_le {n : ℕ} (x y : Fin n → ℝ) :
    (∑ i, |x i - y i|) ≤ Real.sqrt n * euclid x y := by
  simpa [euclid, sq_abs] using
    Real.sum_mul_le_sqrt_mul_sqrt univ (fun _ : Fin n => 1) (fun i => |x i - y i|)

end
end Quasiflats
