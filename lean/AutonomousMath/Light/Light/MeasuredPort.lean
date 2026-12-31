import Light.MeasuredVitali
import Mathlib.MeasureTheory.Measure.Portmanteau

namespace Light.Charts
open Set Metric Filter Topology MeasureTheory
open scoped ENNReal

theorem mass_balance {u v : ℕ → ℝ≥0∞} {a b : ℝ≥0∞} (hb : b ≠ ∞)
    (l : a ≤ liminf u atTop) (r : b ≤ liminf v atTop)
    (h : Tendsto (fun n => u n + v n) atTop (𝓝 (a+b))) :
    Tendsto u atTop (𝓝 a) := by
  refine tendsto_order.mpr ⟨(fun _ hlt => eventually_lt_of_lt_liminf (hlt.trans_le l)),?_⟩
  intro c hc
  have lt : a+b < liminf (fun n => c+v n) atTop := by
    rw [liminf_const_add _ _ _ (by isBoundedDefault) (by isBoundedDefault)]
    exact ((ENNReal.add_lt_add_iff_right hb).mpr hc).trans_le (add_le_add le_rfl r)
  obtain ⟨q,lq,uq⟩ := exists_between lt
  filter_upwards [h.eventually (gt_mem_nhds lq),eventually_lt_of_lt_liminf uq] with n hn kn
  exact lt_of_not_ge (fun hn' => (hn.trans kn).not_ge (add_le_add hn' le_rfl))

theorem bounded_test {ν : ℕ → Measure Plane} {μ : Measure Plane}
    (hu : μ univ ≠ ∞)
    (ht : Tendsto (fun n => ν n univ) atTop (𝓝 (μ univ)))
    (hl : ∀ U, IsOpen U → μ U ≤ liminf (fun n => ν n U) atTop)
    (f : Plane → ℝ) (hf : Continuous f) {C : ℝ} (hc : ∀ x, ‖f x‖ ≤ C) :
    Tendsto (fun n => ∫ x, f x ∂ν n) atTop (𝓝 (∫ x, f x ∂μ)) := by
  let g (x : Plane) := f x + C
  let k (x : Plane) := C - f x
  have hg : Continuous g := hf.add continuous_const
  have hk : Continuous k := continuous_const.sub hf
  have posg : 0 ≤ g := fun x => by
    change 0 ≤ f x + C
    linarith [(abs_le.mp (show |f x| ≤ C from hc x)).1]
  have posk : 0 ≤ k := fun x =>
    sub_nonneg.mpr ((le_abs_self _).trans (hc x))
  let J (m : Measure Plane) (p : Plane → ℝ) := ∫⁻ x, ENNReal.ofReal (p x) ∂m
  have eq (m : Measure Plane) : J m g + J m k = ENNReal.ofReal (C+C) * m univ := by
    unfold J
    rw [← lintegral_add_left hg.measurable.ennreal_ofReal, ← lintegral_const]
    apply lintegral_congr
    intro x
    rw [← ENNReal.ofReal_add (posg x) (posk x)]
    congr 1
    unfold g k
    ring
  have fin : J μ g + J μ k < ∞ := by
    rw [eq]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (lt_top_iff_ne_top.mpr hu)
  have both : Tendsto (fun n => J (ν n) g + J (ν n) k) atTop (𝓝 (J μ g + J μ k)) := by
    simp only [eq]
    exact ENNReal.Tendsto.const_mul ht (Or.inr ENNReal.ofReal_ne_top)
  have tg : Tendsto (fun n => J (ν n) g) atTop (𝓝 (J μ g)) :=
    mass_balance (lt_of_le_of_lt le_add_self fin).ne
      (lintegral_le_liminf_lintegral_of_forall_isOpen_measure_le_liminf_measure hg posg hl)
      (lintegral_le_liminf_lintegral_of_forall_isOpen_measure_le_liminf_measure hk posk hl) both
  have cv (m : Measure Plane) (hm : m univ ≠ ∞) :
      (J m g).toReal - m.real univ * C = ∫ x, f x ∂m := by
    have : IsFiniteMeasure m := ⟨lt_top_iff_ne_top.mpr hm⟩
    have hi : Integrable f m :=
      Integrable.of_bound hf.aestronglyMeasurable C (Eventually.of_forall hc)
    have ie := integral_eq_lintegral_of_nonneg_ae (μ := m) (f := g)
      (Eventually.of_forall posg) hg.aestronglyMeasurable
    unfold J
    rw [← ie,show g = fun x => f x + C from rfl,integral_add hi (integrable_const _),
      integral_const,smul_eq_mul,add_sub_cancel_right]
  have tr := (ENNReal.tendsto_toReal (lt_of_le_of_lt le_self_add fin).ne |>.comp tg).sub
    ((ENNReal.tendsto_toReal hu |>.comp ht).mul_const C)
  rw [← cv μ hu]
  apply tr.congr'
  filter_upwards [ht.eventually (gt_mem_nhds (lt_top_iff_ne_top.mpr hu))] with n hn
  exact cv _ hn.ne

/-- Local weak convergence on every Euclidean open ball. -/
theorem ball_tests {ν : ℕ → Measure Plane}
    (h : ∀ v : Plane, ∀ t : ℝ, 0 < t →
      Tendsto (fun n => ν n (ball v t)) atTop (𝓝 (volume (ball v t))))
    (v : Plane) {R : ℝ} (hr : 0 < R)
    (f : Plane → ℝ) (hf : Continuous f) {C : ℝ} (hc : ∀ y, ‖f y‖ ≤ C) :
    Tendsto (fun n => ∫ y in ball v R, f y ∂ν n) atTop
      (𝓝 (∫ y in ball v R, f y ∂volume)) := by
  apply bounded_test _ _ _ f hf hc
  · rw [Measure.restrict_apply_univ]
    exact measure_ball_lt_top.ne
  · simpa only [Measure.restrict_apply_univ] using h v R hr
  intro U ho
  simp only [Measure.restrict_apply ho.measurableSet]
  exact plane_open_lower h _ (ho.inter isOpen_ball)

/-- Convergence of integrals of all real continuous compactly supported tests. -/
theorem plane_tests {ν : ℕ → Measure Plane}
    (h : ∀ v : Plane, ∀ t : ℝ, 0 < t →
      Tendsto (fun n => ν n (ball v t)) atTop (𝓝 (volume (ball v t))))
    (f : Plane → ℝ) (hf : Continuous f) (hc : HasCompactSupport f) :
    Tendsto (fun n => ∫ y, f y ∂ν n) atTop (𝓝 (∫ y, f y ∂volume)) := by
  obtain ⟨C,hC⟩ := hc.exists_bound_of_continuous hf
  obtain ⟨t,ht⟩ := hc.isCompact.isBounded.subset_ball 0
  let R := max 1 t
  have incl : tsupport f ⊆ ball 0 R := ht.trans (ball_subset_ball (le_max_right _ _))
  have eq (μ : Measure Plane) : (∫ y in ball 0 R, f y ∂μ) = ∫ y, f y ∂μ :=
    setIntegral_eq_integral_of_forall_compl_eq_zero
      (fun y hy => image_eq_zero_of_notMem_tsupport (fun hmem => hy (incl hmem)))
  have th := ball_tests h 0 (show 0 < R from zero_lt_one.trans_le (le_max_left _ _)) f hf hC
  simpa only [eq] using th

end Light.Charts
