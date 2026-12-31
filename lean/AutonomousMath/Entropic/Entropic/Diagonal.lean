import Mathlib.Analysis.InnerProductSpace.Spectrum

namespace Entropic
open Finset
open scoped RealInnerProductSpace
noncomputable section

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] {T : V →ₗ[ℝ] V} {r : ℝ}

/-- A one-sided eigenvalue bound suffices for the entropy argument. -/
theorem diagonal_upper (h : T.IsSymmetric)
    (bound : ∀ μ : ℝ, ∀ v : V, v ≠ 0 → T v = μ • v → μ ≤ r) (x : V) :
    ⟪x, T x⟫ ≤ r * ⟪x, x⟫ := by
  let b := h.eigenvectorBasis rfl
  rw [← b.sum_inner_mul_inner x (T x), ← b.sum_inner_mul_inner x x, mul_sum]
  apply sum_le_sum
  intro i _
  have e : T (b i) = h.eigenvalues rfl i • b i := h.apply_eigenvectorBasis rfl i
  have l := bound _ _ (b.orthonormal.ne_zero i) e
  rw [← h (b i), e, real_inner_smul_left, real_inner_comm (b i) x]
  nlinarith only [mul_le_mul_of_nonneg_right l (mul_self_nonneg ⟪b i, x⟫)]

/-- The two-sided bound controls the square norm used for mixing. -/
theorem diagonal_absolute (h : T.IsSymmetric)
    (bound : ∀ μ : ℝ, ∀ v : V, v ≠ 0 → T v = μ • v → |μ| ≤ r) (x : V) :
    ⟪T x, T x⟫ ≤ r ^ 2 * ⟪x, x⟫ := by
  let b := h.eigenvectorBasis rfl
  rw [← b.sum_inner_mul_inner (T x) (T x), ← b.sum_inner_mul_inner x x, mul_sum]
  apply sum_le_sum
  intro i _
  have e : T (b i) = h.eigenvalues rfl i • b i := h.apply_eigenvectorBasis rfl i
  have l := bound _ _ (b.orthonormal.ne_zero i) e
  rw [real_inner_comm (b i) (T x), ← h (b i), e, real_inner_smul_left,
    real_inner_comm (b i) x, mul_mul_mul_comm, ← sq]
  exact mul_le_mul_of_nonneg_right (sq_le_sq.mpr (l.trans (le_abs_self _))) (mul_self_nonneg _)

end
end Entropic
