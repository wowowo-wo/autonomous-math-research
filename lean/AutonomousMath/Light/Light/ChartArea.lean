import Light.CollapseArea

namespace Light
open MeasureTheory MeasureTheory.Measure Metric Set
open scoped ENNReal

variable {Y Z : Type*} [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    [MetricSpace Z] [MeasurableSpace Z] [BorelSpace Z]

/-- Finite-stage chart comparison. The unit ball constant m allows
any normalization of Hausdorff area. The forward and inverse charts
only need bounds on the two test balls. -/
theorem chart_area {f : Y → Z} {g : Z → Y} {Q : NNReal} {m R r : ℝ} {y : Y}
    (hm : 0 < m) (hq : 0 < (Q:ℝ)) (hr : 0 < r) (hR : 0 < R)
    (vol : ∀ s : ℝ, 0 < s → μH[2] (ball (f y) s) = ENNReal.ofReal (m*s^2))
    (ff : LipschitzOnWith Q f (ball y r))
    (gg : LipschitzOnWith Q g (ball (f y) (Q*R)))
    (small : ball (f y) (r/Q) ⊆ f '' ball y r)
    (large : ball y R ⊆ g '' ball (f y) (Q*R)) :
    ENNReal.ofReal (m*r^2/(Q:ℝ)^4) ≤ μH[2] (ball y r) ∧
    μH[2] (ball y R) ≤ ENNReal.ofReal (m*R^2*(Q:ℝ)^4) := by
  have eq : (↑Q : ℝ≥0∞) ^ (2:ℝ) = ENNReal.ofReal ((Q:ℝ)^2) := by
    rw [ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_coe_nnreal]
    simp
  constructor
  · have lo := (measure_mono small (μ := μH[2])).trans
      (ff.hausdorffMeasure_image_le (by norm_num : (0:ℝ) ≤ 2))
    rw [vol _ (by positivity), eq, mul_comm (ENNReal.ofReal ((Q:ℝ)^2))] at lo
    rw [show m*r^2/(Q:ℝ)^4 = m*(r/Q)^2/(Q:ℝ)^2 by field_simp,
      ENNReal.ofReal_div_of_pos (by positivity)]
    exact (ENNReal.div_le_iff (ENNReal.ofReal_ne_zero_iff.mpr (by positivity))
      ENNReal.ofReal_ne_top).mpr lo
  · refine (measure_mono large).trans
      ((gg.hausdorffMeasure_image_le (by norm_num : (0:ℝ) ≤ 2)).trans ?_)
    rw [eq, vol _ (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    exact le_of_eq (congrArg ENNReal.ofReal (by ring))

end Light
