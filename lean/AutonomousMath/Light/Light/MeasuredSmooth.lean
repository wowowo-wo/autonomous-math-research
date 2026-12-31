import Light.MeasuredArea

namespace Light.Charts
open Set Metric Filter Topology MeasureTheory MeasureTheory.Measure
open scoped ENNReal

variable {X Y : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]

noncomputable def ratio (x : X) (r m : ℝ) : ℝ≥0∞ :=
  μH[2] (ball x r) / ENNReal.ofReal (m*r^2)

/-- An inverse Lipschitz bound on the enlarged target ball costs two powers
in area and two in the change in normalizing radius. -/
theorem ratio_le {f : X → Y} {Q m r : ℝ} (hm : 0 < m) (hr : 0 < r) (hq : 0 < Q)
    {x : X} {W : Set X} (sub : ball x (Q*r) ⊆ W)
    (h : ∀ y ∈ W, ∀ z ∈ W, dist (f y) (f z) ≤ Q * dist y z)
    (large : ball (f x) r ⊆ f '' ball x (Q*r)) :
    ratio (f x) r m ≤ ratio x (Q*r) m * ENNReal.ofReal (Q^4) := by
  let K : NNReal := ⟨Q,hq.le⟩
  have lip : LipschitzOnWith K f (ball x (Q*r)) :=
    LipschitzOnWith.of_dist_le_mul fun _ hy _ hz => h _ (sub hy) _ (sub hz)
  have hh := (measure_mono large).trans (lip.hausdorffMeasure_image_le (by norm_num : (0:ℝ) ≤ 2))
  have eq : (↑K : ℝ≥0∞) ^ (2:ℝ) = ENNReal.ofReal (Q^2) := by
    change (↑K : ℝ≥0∞) ^ (2:ℝ) = ENNReal.ofReal ((K:ℝ)^2)
    rw [ENNReal.ofReal_pow (by positivity),ENNReal.ofReal_coe_nnreal]
    simp
  rw [eq] at hh
  unfold ratio
  rw [ENNReal.div_le_iff (ENNReal.ofReal_ne_zero_iff.mpr (by positivity)) ENNReal.ofReal_ne_top]
  apply hh.trans
  rw [mul_assoc,← ENNReal.ofReal_mul (by positivity),
    show Q^4 * (m*r^2) = m*(Q*r)^2*Q^2 by ring,
    ENNReal.ofReal_mul (show 0 ≤ m*(Q*r)^2 by positivity),← mul_assoc,ENNReal.div_mul_cancel
      (ENNReal.ofReal_ne_zero_iff.mpr (by positivity)) ENNReal.ofReal_ne_top,mul_comm]

variable {f : Y ≃ₜ X} {o : Y} {m : ℝ}

theorem Asymptotic.density (hs : Asymptotic f o) (hm : 0 < m) (h : DensityAt (f o) m) :
    DensityAt o m := by
  intro x r hx hr hz
  let y := f ∘ x
  have hy : Tendsto y atTop (𝓝 (f o)) := (f.continuous.continuousAt.tendsto.comp hx)
  let P (n : ℕ) (q : ℝ) :=
    ratio (x n) (r n) m ≤ ratio (y n) (q*r n) m * ENNReal.ofReal (q^4) ∧
    ratio (y n) (r n/q) m ≤ ratio (x n) (r n) m * ENNReal.ofReal (q^4)
  have hp (δ : ℝ) (d : 0 < δ) (d' : δ ≤ 1) : ∀ᶠ n in atTop, P n (1+δ) := by
    obtain ⟨W,hw,cmp⟩ := hs δ d
    have fW : f.symm ⁻¹' W ∈ 𝓝 (f o) :=
      f.symm.continuous.continuousAt.preimage_mem_nhds (by simpa using hw)
    let q := 1+δ
    have qp : 0 < q := by unfold q; positivity
    filter_upwards [small_balls hw hx hz 1,small_balls fW hy hz q] with n hW hf
    rw [one_mul] at hW
    have xn := hW (mem_closedBall_self (hr n).le)
    constructor
    · have upper : ∀ u ∈ f.symm ⁻¹' W, ∀ v ∈ f.symm ⁻¹' W,
          dist (f.symm u) (f.symm v) ≤ q*dist u v := by
        intro u hu v hv
        simpa using (cmp _ hu _ hv).2
      have sub : ball (y n) (q*r n) ⊆ f.symm ⁻¹' W := ball_subset_closedBall.trans hf
      have incl : ball (f.symm (y n)) (r n) ⊆ f.symm '' ball (y n) (q*r n) := by
        simp only [y,Function.comp_apply,Homeomorph.symm_apply_apply]
        intro v hv
        exact ⟨f v,mem_ball.mpr ((cmp _ (hW (ball_subset_closedBall hv)) _ xn).1.trans_lt
          (mul_lt_mul_of_pos_left (mem_ball.mp hv) qp)),f.symm_apply_apply _⟩
      simpa only [y,Function.comp_apply,Homeomorph.symm_apply_apply] using
        ratio_le hm (hr n) qp sub upper incl
    · have sub : ball (x n) (q*(r n/q)) ⊆ W := by
        rw [mul_div_cancel₀ _ qp.ne']
        exact ball_subset_closedBall.trans hW
      have incl : ball (f (x n)) (r n/q) ⊆ f '' ball (x n) (q*(r n/q)) := by
        rw [mul_div_cancel₀ _ qp.ne']
        intro v hv
        have le : r n/q ≤ q*r n :=
          (div_le_self (hr n).le (show 1 ≤ q by unfold q; linarith)).trans
            (le_mul_of_one_le_left (hr n).le (by unfold q;linarith))
        have fw : f.symm v ∈ W := hf (mem_closedBall.mpr ((mem_ball.mp hv).le.trans le))
        have distle := (cmp _ fw _ xn).2
        rw [Homeomorph.apply_symm_apply] at distle
        refine ⟨f.symm v,mem_ball.mpr (distle.trans_lt ?_),f.apply_symm_apply _⟩
        rw [mul_comm]
        exact (lt_div_iff₀ qp).mp (mem_ball.mp hv)
      have b := ratio_le hm (div_pos (hr n) qp) qp sub
        (fun _ hu _ hv => (cmp _ hu _ hv).1) incl
      rw [mul_div_cancel₀ _ qp.ne'] at b
      exact b
  obtain ⟨Q,le,t,p⟩ := select_distortion P hp
  have pos (n : ℕ) : 0 < Q n := zero_lt_one.trans_le (le n)
  have l := h y (fun n => r n/Q n) hy (fun n => div_pos (hr n) (pos n))
    (by simpa using! hz.div t one_ne_zero)
  have u := h y (fun n => Q n*r n) hy (fun n => mul_pos (pos n) (hr n))
    (by simpa using! t.mul hz)
  have q : Tendsto (fun n => ENNReal.ofReal (Q n ^4)) atTop (𝓝 1) := by
    simpa using ENNReal.tendsto_ofReal (t.pow 4)
  have lower := ENNReal.Tendsto.div l (Or.inl one_ne_zero) q (Or.inl ENNReal.one_ne_top)
  have upper := ENNReal.Tendsto.mul u (Or.inl one_ne_zero) q (Or.inr ENNReal.one_ne_top)
  rw [div_one] at lower
  rw [mul_one] at upper
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' lower upper ?_ (p.mono fun _ hn => hn.1)
  filter_upwards [p] with n hn
  exact (ENNReal.div_le_iff (ENNReal.ofReal_ne_zero_iff.mpr (pow_pos (pos n) 4))
    ENNReal.ofReal_ne_top).mpr hn.2

end Light.Charts
