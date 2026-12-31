import Light.MeasuredPlane

namespace Light.Charts
open Set Metric Filter Topology MeasureTheory MeasureTheory.Measure
open scoped ENNReal

variable {X Y : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]

theorem plane_factor :
    ((addHaarScalarFactor (volume : Measure Plane) μH[(2:ℕ)] : NNReal) : ℝ≥0∞) *
      ENNReal.ofReal planeMass = ENNReal.ofReal Real.pi := by
  have h := congrArg (fun m : Measure Plane => m (ball (0:Plane) 1))
    (EuclideanSpace.euclideanHausdorffMeasure_eq_volume 2)
  rw [euclideanHausdorffMeasure_def,smul_apply,ENNReal.smul_def,smul_eq_mul,
    EuclideanSpace.volume_ball_fin_two] at h
  have hd : (μH[(2:ℕ)] : Measure Plane) = μH[2] := by norm_num
  have heq : μH[(2:ℕ)] (ball (0:Plane) 1) = ENNReal.ofReal planeMass := by
    rw [hd,plane_area _ zero_lt_one,one_pow,mul_one]
  rw [heq] at h
  simpa using h

theorem zoom_eq (s : ℕ → ℝ) (n : ℕ) (hn : 0 < s n) :
    zoom (μH[2] : Measure X) planeMass s n =
      (ENNReal.ofReal ((s n)^2))⁻¹ • (μHE[2] : Measure X) := by
  rw [zoom,euclideanHausdorffMeasure_def,ENNReal.smul_def,smul_smul]
  have hd : (μH[(2:ℕ)] : Measure X) = μH[2] := by norm_num
  rw [hd]
  congr 1
  rw [ENNReal.ofReal_mul planeMass_pos.le,← plane_factor]
  let m := ENNReal.ofReal planeMass
  let b := ENNReal.ofReal ((s n)^2)
  have hp : m ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr planeMass_pos
  have hb : b ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr (by positivity)
  have hm : m ≠ ∞ := ENNReal.ofReal_ne_top
  have hbt : b ≠ ∞ := ENNReal.ofReal_ne_top
  have hmb : m*b ≠ ∞ := (ENNReal.mul_lt_top (lt_top_iff_ne_top.mpr hm) (lt_top_iff_ne_top.mpr hbt)).ne
  have h1 := ENNReal.inv_mul_cancel hb hbt
  let c : ℝ≥0∞ := (addHaarScalarFactor (volume : Measure Plane) μH[(2:ℕ)] : NNReal)
  change c*m/(m*b) = b⁻¹*c
  calc
    _ = ((b⁻¹*c)*(m*b))/(m*b) := by
      congr 1
      calc
        _ = (b⁻¹*b)*(c*m) := by rw [h1,one_mul]
        _ = _ := by ac_rfl
    _ = _ := by rw [ENNReal.div_eq_inv_mul,mul_comm _ (b⁻¹*c*(m*b)),mul_assoc,ENNReal.mul_inv_cancel (mul_ne_zero hp hb) hmb,mul_one]

/-- With the manuscript's Euclidean normalization of Hausdorff area,
the scaling factor is exactly the inverse square of the radius. -/
theorem measured_surface [CompactSpace Y] {f : Y ≃ₜ X} {o : Y}
    (S : Stages X Plane (f o)) (hs : Asymptotic f o)
    (hd : DensityAt (f o) planeMass) (hreg : ∀ p : Y, p ≠ o → Regular Plane p)
    (x : ℕ → Y) {r : ℕ → ℝ} (hr : ∀ n, 0 < r n) (hz : Tendsto r atTop (𝓝 0)) :
    ∃ A : Exhaustion x r, ∀ g : Plane → ℝ, Continuous g → HasCompactSupport g →
      Tendsto (fun n => ∫ z, g z ∂(A.push
        (fun i => (ENNReal.ofReal ((r i)^2))⁻¹ • μHE[2]) n)) atTop
        (𝓝 (∫ z, g z ∂volume)) := by
  have eq : zoom (μH[2] : Measure Y) planeMass r =
      (fun i => (ENNReal.ofReal ((r i)^2))⁻¹ • μHE[2]) := funext fun n => zoom_eq r n (hr n)
  rw [← eq]
  exact moving_measured_plane S hs hd hreg x hr hz

end Light.Charts
