import Light.MeasuredMass
import Light.MeasuredPort

namespace Light.Charts
open Set Metric Filter Topology MeasureTheory MeasureTheory.Measure
open scoped ENNReal

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]

/-- Normalize the plane unit disk mass m to π. -/
noncomputable def zoom (μ : Measure X) (m : ℝ) (r : ℕ → ℝ) (n : ℕ) : Measure X :=
  (ENNReal.ofReal Real.pi / ENNReal.ofReal (m * (r n)^2)) • μ

def AllDensities (μ : Measure X) (m : ℝ) : Prop :=
  ∀ (y : ℕ → X) (s : ℕ → ℝ), (∀ n, 0 < s n) → Tendsto s atTop (𝓝 0) →
    Tendsto (fun n => μ (ball (y n) (s n)) / ENNReal.ofReal (m*(s n)^2)) atTop (𝓝 1)

omit [BorelSpace X] in
theorem AllDensities.zoom_limit {μ : Measure X} {m : ℝ} (hd : AllDensities μ m)
    (hm : 0 < m) {r : ℕ → ℝ} (hr : ∀ n, 0 < r n) (hz : Tendsto r atTop (𝓝 0))
    (y : ℕ → X) (u : ℕ → ℝ) (a : ℝ) (ha : 0 < a) (hu : Tendsto u atTop (𝓝 a)) :
    Tendsto (fun n => zoom μ m r n (ball (y n) (u n*r n))) atTop
      (𝓝 (ENNReal.ofReal (Real.pi*a^2))) := by
  let s (n : ℕ) := max (a/2) (u n) * r n
  have sp (n : ℕ) : 0 < s n := mul_pos ((half_pos ha).trans_le (le_max_left _ _)) (hr n)
  have st : Tendsto s atTop (𝓝 0) := by
    simpa using ((tendsto_const_nhds (x := a/2)).max hu).mul hz
  have vt := ENNReal.tendsto_ofReal ((hu.pow 2).const_mul Real.pi)
  have lim := ENNReal.Tendsto.mul (hd y s sp st) (Or.inl one_ne_zero) vt (Or.inr ENNReal.one_ne_top)
  rw [one_mul] at lim
  apply lim.congr'
  filter_upwards [hu.eventually (lt_mem_nhds (half_lt_self ha))] with n hn
  have up := (half_pos ha).trans hn
  have rp := hr n
  have w : ENNReal.ofReal (m*(s n)^2) =
      ENNReal.ofReal (m*(r n)^2) * ENNReal.ofReal ((u n)^2) := by
    rw [← ENNReal.ofReal_mul (by positivity)]
    unfold s
    rw [max_eq_right hn.le]
    congr 1
    ring
  have su : s n = u n * r n := by unfold s;rw [max_eq_right hn.le]
  have identity : ENNReal.ofReal (Real.pi * u n^2) =
      ENNReal.ofReal (m*(s n)^2) * (ENNReal.ofReal Real.pi / ENNReal.ofReal (m*r n^2)) := by
    rw [w,ENNReal.ofReal_mul Real.pi_pos.le,mul_comm (ENNReal.ofReal (m*r n^2)),mul_assoc,
      ENNReal.mul_div_cancel (ENNReal.ofReal_ne_zero_iff.mpr (by positivity)) ENNReal.ofReal_ne_top,
      mul_comm]
  have hp := sp n
  rw [zoom,smul_apply,smul_eq_mul,identity,← mul_assoc,ENNReal.div_mul_cancel
    (ENNReal.ofReal_ne_zero_iff.mpr (by positivity)) ENNReal.ofReal_ne_top, su, mul_comm]

variable {x : ℕ → X} {r : ℕ → ℝ}

omit [BorelSpace X] in
theorem Exhaustion.volume_limit (A : Exhaustion x r) {μ : Measure X} {m : ℝ}
    (hd : AllDensities μ m) (hm : 0 < m) (hr : ∀ n, 0 < r n) (hz : Tendsto r atTop (𝓝 0))
    (v : Plane) (t : ℝ) (ht : 0 < t) :
    Tendsto (fun n => A.push (zoom μ m r) n (ball v t)) atTop (𝓝 (volume (ball v t))) := by
  rw [EuclideanSpace.volume_ball_fin_two,← ENNReal.ofReal_pow ht.le,mul_comm,
    ← ENNReal.ofReal_mul Real.pi_pos.le]
  exact A.ball_limit hr _ (hd.zoom_limit hm hr hz) (fun _ => v)
    (Eventually.of_forall fun _ => le_rfl) (fun _ => t) ht tendsto_const_nhds

theorem measured_limit [SecondCountableTopology X]
    (hs : PointedLimit Plane x r) {μ : Measure X} {m : ℝ}
    (hd : AllDensities μ m) (hm : 0 < m) (hr : ∀ n, 0 < r n) (hz : Tendsto r atTop (𝓝 0)) :
    ∃ A : Exhaustion x r, ∀ f : Plane → ℝ, Continuous f → HasCompactSupport f →
      Tendsto (fun n => ∫ z, f z ∂(A.push (zoom μ m r) n)) atTop
        (𝓝 (∫ z, f z ∂volume)) := by
  obtain ⟨A⟩ := measurable_exhaustion hr hs
  exact ⟨A,plane_tests (A.volume_limit hd hm hr hz)⟩

end Light.Charts
