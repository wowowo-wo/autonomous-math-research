import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

namespace Light
open Set
variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- Only the existence of one differentiability point on each Lipschitz curve is needed.
This is a consequence of the interval differentiability formulation of RNP. -/
def CurveDerivative (Y : Type*) [NormedAddCommGroup Y] [NormedSpace ℝ Y] : Prop :=
  ∀ f : ℝ → Y, (∃ K, LipschitzWith K f) → ∃ t ∈ Ioo (0 : ℝ) 1, ∃ v, HasDerivAt f v t

/-- Small affine remainders at the two endpoints and the midpoint are
incompatible with midpoint defects of fixed relative size. -/
theorem no_derivative_of_midpoints (f : ℝ → Y) (t : ℝ) {c : ℝ} (hc : 0 < c)
    (bad : ∀ r : ℝ, 0 < r → ∃ a b : ℝ, a ≤ t ∧ t ≤ b ∧ b - a < r ∧
      c * (b - a) < dist (f ((a + b) / 2)) ((1/2 : ℝ) • (f a + f b))) :
    ∀ v : Y, ¬ HasDerivAt f v t := by
  intro v hv
  let e (x : ℝ) := f x - f t - (x - t) • v
  obtain ⟨r, hr, h⟩ := Metric.eventually_nhds_iff.mp
    (hv.isLittleO.bound (show 0 < c / 2 by positivity))
  obtain ⟨a, b, ha, hb, hl, hbad⟩ := bad r hr
  have small (x : ℝ) (ax : a ≤ x) (xb : x ≤ b) :
      ‖e x‖ ≤ c / 2 * (b - a) := by
    have le : |x - t| ≤ b - a := abs_le.mpr ⟨by linarith, by linarith⟩
    have hh := h (y := x) (by rw [Real.dist_eq]; exact le.trans_lt hl)
    exact hh.trans (mul_le_mul_of_nonneg_left (by simpa [Real.norm_eq_abs] using le)
      (by positivity))
  let m := (a + b) / 2
  have eq : f m - (1/2 : ℝ) • (f a + f b) =
      e m - (1/2 : ℝ) • (e a + e b) := by
    unfold e m
    module
  rw [dist_eq_norm, eq] at hbad
  apply (not_le.mpr hbad)
  apply (norm_sub_le _ _).trans
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0:ℝ) < 1/2)]
  have sm := small m (by unfold m; linarith) (by unfold m; linarith)
  linarith [small a le_rfl (ha.trans hb), small b (ha.trans hb) le_rfl, norm_add_le (e a) (e b)]

end Light
