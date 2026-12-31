import Light.CollapseArea

namespace Light
open MeasureTheory MeasureTheory.Measure Metric Filter
open scoped ENNReal

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]

/-- At moving centers, only the relative loss in radius and the area
added after the comparison stage need tend to zero. -/
theorem moving_density (x : ℕ → X) (r u Q a : ℕ → ℝ) {m : ℝ} (hm : 0 < m)
    (hr : ∀ n, 0 < r n) (ha : ∀ n, 0 ≤ a n)
    (hu : Tendsto (fun n => u n / r n) atTop (nhds 0))
    (ht : Tendsto (fun n => a n / (m*(r n)^2)) atTop (nhds 0))
    (hq : Tendsto Q atTop (nhds 1))
    (lo : ∀ᶠ n in atTop, ENNReal.ofReal (m*(r n-u n)^2/(Q n)^4) ≤ μH[2] (ball (x n) (r n)))
    (hi : ∀ᶠ n in atTop, μH[2] (ball (x n) (r n)) ≤
      ENNReal.ofReal (m*(r n)^2*(Q n)^4) + ENNReal.ofReal (a n)) :
    Tendsto (fun n => μH[2] (ball (x n) (r n)) / ENNReal.ofReal (m*(r n)^2))
      atTop (nhds 1) := by
  have lower : Tendsto (fun n => ENNReal.ofReal ((1 - u n/r n)^2/(Q n)^4))
      atTop (nhds 1) := by
    simpa using ENNReal.tendsto_ofReal (((tendsto_const_nhds (x := (1:ℝ)) |>.sub hu).pow 2).div
      (hq.pow 4) (by norm_num))
  have upper : Tendsto (fun n => ENNReal.ofReal ((Q n)^4+a n/(m*(r n)^2)))
      atTop (nhds 1) := by
    simpa using ENNReal.tendsto_ofReal ((hq.pow 4).add ht)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' lower upper ?_ ?_
  · filter_upwards [lo] with n hn
    have pos := hr n
    have eq : (1 - u n/r n)^2/(Q n)^4 = (m*(r n-u n)^2/(Q n)^4)/(m*(r n)^2) := by
      rw [div_right_comm]
      field_simp
    rw [eq, ENNReal.ofReal_div_of_pos (by positivity)]
    exact ENNReal.div_le_div_right hn _
  · filter_upwards [hi] with n hn
    have pos := hr n
    have eq : (Q n)^4+a n/(m*(r n)^2) = (m*(r n)^2*(Q n)^4+a n)/(m*(r n)^2) := by
      field_simp
    rw [eq, ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_add (by positivity) (ha n)]
    exact ENNReal.div_le_div_right hn _

end Light
