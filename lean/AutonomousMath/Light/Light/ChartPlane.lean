import Light.ChartCompact
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecificLimits.Basic

namespace Light.Charts
open Filter Topology Set

abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- The numerical tail estimate of the stage construction implies the
relative error condition required by Stages. -/
theorem geometric_tail {t b : ℕ → ℝ} (bp : ∀ j, 0 < b j)
    (tp : ∀ j, 0 ≤ t j) (ht : ∀ j, t j ≤ (1/2:ℝ)^(j+9)*b j) :
    Tendsto (fun j => t j / b j) atTop (𝓝 0) := by
  have hz := tendsto_pow_atTop_nhds_zero_of_lt_one
    (show (0:ℝ) ≤ 1/2 by norm_num) (by norm_num)
  have hh : Tendsto (fun j : ℕ => (1/2:ℝ)^(j+9)) atTop (𝓝 0) := by
    simpa only [pow_add,zero_mul] using hz.mul_const ((1/2:ℝ)^9)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hh
    (fun j => div_nonneg (tp j) (bp j).le) (fun j => (div_le_iff₀ (bp j)).mpr (ht j))

/-- Metric part of the moving-center assertion on the smoothed sphere.
The geometric construction supplies finite charts, the comparisons at the
exceptional label, and arbitrarily accurate regular charts elsewhere. -/
theorem moving_euclidean_plane {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    [CompactSpace Y] {f : Y ≃ₜ X} {o : Y} (S : Stages X Plane (f o))
    (hs : Asymptotic f o) (hreg : ∀ p : Y, p ≠ o → Regular Plane p)
    (x : ℕ → Y) {r : ℕ → ℝ} (hr : ∀ n, 0 < r n)
    (hz : Tendsto r atTop (𝓝 0)) :
    ∀ T : ℝ, 0 < T → ∀ ε : ℝ, 0 < ε →
      ∀ᶠ n in atTop, ∃ F : Y → Plane, BallApprox (x n) (r n) T ε F :=
  compact_moving_limit S hs hreg x hr hz

end Light.Charts
