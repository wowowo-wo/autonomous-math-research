import Light.NetGrowth
import Light.NetMeasure
import Light.TwinGeo

namespace Light.Twin
open Filter Set UniformSpace
open scoped ENNReal

variable {M : ℕ → ℕ}

/-- At any exponent strictly above one, the last pure subdivision
eventually pays for the accumulated growth of total edge length. -/
theorem excess_power (h : Rapid M) {s : ℝ} (hs : 1 < s) (k : ℕ)
    (hk : 1 ≤ (k+1 : ℝ)*(s-1)) :
    d (plan M) (2*k+2) ^ (s-1) ≤ ((2:ℝ)^((2*k+2+4)^2))⁻¹ := by
  have hx : 0 ≤ s-1 := by linarith
  refine (Real.rpow_le_rpow (dp (plan M) _).le (mesh_bound M h k) hx).trans ?_
  rw [Real.inv_rpow (by positivity)]
  apply inv_anti₀ (by positivity)
  have e : (((2*k+2+4)^2 : ℕ) : ℝ) * ((k:ℝ)+1) ≤ (((k+4)^4 : ℕ) : ℝ) := by
    exact_mod_cast scale_exponents k
  have he : (((2*k+2+4)^2 : ℕ) : ℝ) ≤ (((k+4)^4 : ℕ) : ℝ) * (s-1) := by
    calc
      _ ≤ (((2*k+2+4)^2 : ℕ) : ℝ) * ((k+1 : ℝ)*(s-1)) := le_mul_of_one_le_right
        (by positivity) hk
      _ ≤ _ := by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right e hx
  rw [← Real.rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 2), ← Real.rpow_natCast]
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num) he

theorem stage_cost (h : Rapid M) {s : ℝ} (hs : 1 < s) (k : ℕ)
    (hk : 1 ≤ (k+1 : ℝ)*(s-1)) :
    ((2 * (edges (plan M) (2*k+2)).ncard : ℕ) : ℝ) *
      (8 * d (plan M) (2*k+2)) ^ s ≤ 2 * (8 : ℝ) ^ s := by
  let j := 2*k+2
  let r := d (plan M) j
  let n : ℝ := (edges (plan M) j).ncard
  have hp : 0 < r := dp _ _
  have ht : n * r * r ^ (s-1) ≤ 1 := by
    apply (mul_le_mul (length_bound M j) (excess_power h hs k hk)
      (by change 0 ≤ r ^ (s-1);positivity) (by positivity)).trans
    rw [show 2*k+2 = j from rfl,mul_inv_cancel₀ (by positivity)]
  have eq : r ^ s = r * r ^ (s-1) := by
    have := Real.rpow_add hp 1 (s-1)
    rw [Real.rpow_one,show 1+(s-1) = s by ring] at this
    exact this
  rw [Nat.cast_mul,Nat.cast_ofNat]
  change 2*n * (8*r)^s ≤ _
  rw [Real.mul_rpow (by norm_num) hp.le,eq]
  calc
    _ = (2 * (8 : ℝ) ^ s) * (n*r*r ^ (s-1)) := by ring
    _ ≤ _ := mul_le_of_le_one_right (by positivity) ht

theorem rapid_dimension (h : Rapid M) :
    dimH (univ : Set (Completion (X (plan M)))) = 1 := by
  refine le_antisymm (stage_dim_le_one (plan M) ?_)
    (one_le_dim (plan M) (geodesic (plan M)))
  intro s hs
  apply ne_of_lt
  refine lt_of_le_of_lt (liminf_le_of_frequently_le ?_)
    (ENNReal.ofReal_lt_top (r := 2 * (8:ℝ)^s))
  apply frequently_atTop.mpr
  intro i
  obtain ⟨N,hN⟩ := exists_nat_gt ((s-1)⁻¹)
  let k := i + N
  have hk : 1 ≤ (k+1 : ℝ)*(s-1) := by
    apply (div_le_iff₀ (by linarith : 0 < s-1)).mp
    rw [one_div]
    have hNK : (N:ℝ) ≤ k := Nat.cast_le.mpr (by omega)
    linarith
  refine ⟨2*k+2,by omega,?_⟩
  have hp := dp (plan M) (2*k+2)
  have hw := ENNReal.ofReal_le_ofReal (stage_cost h hs k hk)
  rw [ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_rpow_of_nonneg (by positivity) (by linarith)] at hw
  exact hw

theorem quartic_dimension :
    dimH (univ : Set (Completion (X (plan quartic)))) = 1 :=
  rapid_dimension rapid_quartic
end Light.Twin
