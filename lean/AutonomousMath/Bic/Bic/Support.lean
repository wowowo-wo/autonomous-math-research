import Bic.Sector
import Mathlib.Tactic.LinearCombination

/-! # A strict tangent inequality from the quadratic coefficient -/
noncomputable section
open Set Filter
open scoped Topology
namespace Bic.Sector

theorem support {d z w l q : ℝ} (hg : 0 < ell d z)
    (h : 0 < (z*w-d*l)^2 + 8*z*(ell d z)^2*q) :
    ∃ m δ : ℝ, 0 < δ ∧ ∀ u : ℝ, |u| < δ →
      ell d z + m*u ≤ cost (d+u*w) (z+u*l+u^2*q) := by
  let g := ell d z
  let m := (d*w/4+z*l)/g
  have hg0 : g ≠ 0 := ne_of_gt hg
  have hm : m*g = d*w/4+z*l := div_mul_cancel₀ _ hg0
  have hc : 0 < w^2/4 + l^2 + 2*z*q - m^2 := by
    apply pos_of_mul_pos_right _ (sq_nonneg g)
    have e : (w^2/4 + l^2 + 2*z*q - m^2)*g^2 =
        ((z*w-d*l)^2 + 8*z*g^2*q)/4 := by
      rw [sub_mul,← mul_pow,hm]
      dsimp [g]
      rw [ell_sq]
      ring
    rw [mul_comm,e]
    exact div_pos h (by norm_num)
  let a := fun u : ℝ => w^2/4 + l^2 + 2*z*q - m^2 + 2*u*l*q + u^2*q^2
  have ca : Continuous a := by unfold a; fun_prop
  have e : 0 < a 0 := by simpa [a] using hc
  obtain ⟨δ,hd,hn⟩ := Metric.eventually_nhds_iff.mp (ca.continuousAt.eventually
    (lt_mem_nhds e))
  refine ⟨m,δ,hd,fun u hu => le_trans ?_ (le_max_right _ _)⟩
  have au : 0 < a u := hn (by simpa [Real.dist_eq] using hu)
  have eq : (ell (d+u*w) (z+u*l+u^2*q))^2 - (g+m*u)^2 = u^2 * a u := by
    rw [ell_sq]
    unfold a
    linear_combination -(ell_sq d z) - 2*u*hm
  nlinarith only [eq,mul_nonneg (sq_nonneg u) au.le,
    ell_nonneg (d+u*w) (z+u*l+u^2*q)]
end Bic.Sector
