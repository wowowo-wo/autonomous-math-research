import PlaneFit.Geometry

/-! A common unit for rational measurements and a finite dyadic search range. -/

namespace PlaneFit

/-- The reciprocal of the product of all denominators makes the readings
integral in the new unit, including when the table is empty. -/
theorem denominator {V : Type*} [Fintype V] (D : V → V → ℚ) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ i j, ∃ z : ℤ, (D i j : ℝ) / κ = (z : ℝ) := by
  let d (p : V × V) := (D p.1 p.2).den
  let m := ∏ p, d p
  have hm : 0 < m := Finset.prod_pos fun p _ => (D p.1 p.2).den_pos
  refine ⟨(m : ℝ)⁻¹, inv_pos.mpr (Nat.cast_pos.mpr hm), fun i j => ?_⟩
  have hd : (D i j).den ∣ m := Finset.dvd_prod_of_mem d (Finset.mem_univ (i, j))
  obtain ⟨n, hn⟩ := hd
  refine ⟨(D i j).num * n, ?_⟩
  have hp : (0 : ℝ) < (D i j).den := Nat.cast_pos.mpr (D i j).den_pos
  rw [div_inv_eq_mul, hn, Nat.cast_mul, Rat.cast_def, ← mul_assoc,
    div_mul_cancel₀ _ hp.ne', Int.cast_mul, Int.cast_natCast]

/-- Doubling any positive starting tolerance eventually reaches the target. -/
theorem dyadic_limit {β M : ℝ} (hβ : 0 < β) : ∃ n : ℕ, M ≤ β * 2^n := by
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (M / β) (by norm_num : (1 : ℝ) < 2)
  exact ⟨n, by rw [mul_comm]; exact (div_le_iff₀ hβ).mp hn.le⟩

end PlaneFit
