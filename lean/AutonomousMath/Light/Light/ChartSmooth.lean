import Light.ChartMoving

namespace Light.Charts
open Filter Topology Set Metric

variable {X Y E : Type*} [MetricSpace X] [MetricSpace Y] [NormedAddCommGroup E]
  [NormedSpace ℝ E]

/-- Metric input for smoothing. The comparison is on ambient distances
inside a neighborhood, and its constant is allowed to depend on the neighborhood. -/
def Asymptotic (f : Y ≃ₜ X) (o : Y) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ W ∈ 𝓝 o, ∀ y ∈ W, ∀ z ∈ W,
    dist (f y) (f z) ≤ (1+δ)*dist y z ∧ dist y z ≤ (1+δ)*dist (f y) (f z)

variable {f : Y ≃ₜ X} {o : Y} {x : ℕ → Y} {r : ℕ → ℝ}

theorem small_balls {W : Set Y} (hw : W ∈ 𝓝 o) (hx : Tendsto x atTop (𝓝 o))
    (hz : Tendsto r atTop (𝓝 0)) (T : ℝ) :
    ∀ᶠ n in atTop, closedBall (x n) (T*r n) ⊆ W := by
  obtain ⟨a,ha,hs⟩ := Metric.mem_nhds_iff.mp hw
  have h0 : Tendsto (fun n => T*r n) atTop (𝓝 0) := by simpa using hz.const_mul T
  filter_upwards [h0.eventually_lt_const (half_pos ha),Metric.tendsto_nhds.mp hx _ (half_pos ha)]
    with n hr hn
  intro y hy
  exact hs (mem_ball.mpr (by linarith [dist_triangle y (x n) o,mem_closedBall.mp hy]))

theorem Asymptotic.transfer (h : Asymptotic f o) (hx : Tendsto x atTop (𝓝 o))
    (hr : ∀ n, 0 < r n) (hz : Tendsto r atTop (𝓝 0))
    (old : PointedLimit E (f ∘ x) r) : PointedLimit E x r := by
  intro T ht ε he
  let e := min (ε/8) (min (T/8) (1/4))
  have ep : 0 < e := by unfold e; positivity
  have e1 : e ≤ ε/8 := min_le_left _ _
  have e2 : e ≤ T/8 := (min_le_right _ _).trans (min_le_left _ _)
  have e3 : e ≤ 1/4 := (min_le_right _ _).trans (min_le_right _ _)
  let δ := e/(2*T)
  have dp : 0 < δ := by unfold δ; positivity
  have de : δ*(2*T) = e := div_mul_cancel₀ _ (by positivity)
  obtain ⟨W,hw,cmp⟩ := h δ dp
  have fW : f.symm ⁻¹' W ∈ 𝓝 (f o) := (f.symm.continuous.continuousAt.preimage_mem_nhds
    (by simpa using hw))
  have fx := (f.continuous.continuousAt (x := o)).tendsto.comp hx
  filter_upwards [small_balls hw hx hz T,small_balls fW fx hz T,
    old (T+1) (by linarith) e ep] with n hW hfW hF
  obtain ⟨F,app⟩ := hF
  change BallApprox (f (x n)) (r n) (T+1) e F at app
  have hn := hr n
  have hnW := hW (mem_closedBall_self (mul_pos ht hn).le)
  have mul : δ*(2*T*r n) = e*r n := by rw [← mul_assoc,de]
  have fw (y : Y) (hy : y ∈ closedBall (x n) (T*r n)) :
      f y ∈ closedBall (f (x n)) ((T+1)*r n) := by
    have h1 := (cmp _ (hW hy) _ hnW).1
    have h2 := mul_le_mul_of_nonneg_left (mem_closedBall.mp hy) dp.le
    rw [mem_closedBall]
    linarith [mem_closedBall.mp hy,mul_le_mul_of_nonneg_right e3 hn.le]
  have hpair (y : Y) (hy : y ∈ closedBall (x n) (T*r n))
      (z : Y) (hz' : z ∈ closedBall (x n) (T*r n)) :
      |dist (F (f y)) (F (f z)) - dist y z/r n| < ε := by
    have a := abs_lt.mp (app.2.1 _ (fw _ hy) _ (fw _ hz'))
    have hh : dist y z ≤ 2*T*r n := by
      linarith [dist_triangle_right y z (x n),mem_closedBall.mp hy,mem_closedBall.mp hz']
    have b := cmp _ (hW hy) _ (hW hz')
    have diff : |dist (f y) (f z) - dist y z| ≤ e*r n := by
      have h3 := mul_le_mul_of_nonneg_left hh dp.le
      apply abs_le.mpr
      constructor
      · rcases le_total (dist y z) (dist (f y) (f z)) with hle|hle
        · linarith [mul_pos ep hn]
        linarith [mul_le_mul_of_nonneg_left hle dp.le]
      linarith
    have h4 : |dist (f y) (f z)/r n - dist y z/r n| ≤ e := by
      rwa [← sub_div,abs_div,abs_of_pos hn,div_le_iff₀ hn]
    rw [abs_le] at h4
    rw [abs_lt]
    constructor <;> linarith
  refine ⟨F ∘ f,app.1,hpair,?_,?_⟩
  · rintro _ ⟨y,hy,rfl⟩
    have h1 := (abs_lt.mp (hpair y hy (x n) (mem_closedBall_self (mul_pos ht hn).le))).2
    rw [app.1] at h1
    exact mem_ball.mpr (by simp only [Function.comp_apply];linarith [(div_le_iff₀ hn).mpr (mem_closedBall.mp hy)])
  intro v hv
  obtain ⟨w,hw',hwv⟩ := inner_dense ht (show 0 < 7*e by linarith) (by linarith)
    (Subset.rfl : closedBall (0:E) (T-7*e/2) ⊆ _) v hv
  obtain ⟨z,hz',hzw⟩ := app.2.2.2 w (closedBall_subset_closedBall (by linarith) hw')
  have h1 := (abs_lt.mp (app.2.1 z hz' _ (mem_closedBall_self (by positivity)))).1
  rw [app.1] at h1
  have h2 : dist z (f (x n))/r n ≤ T-e := by
    linarith [dist_triangle (F z) w 0,mem_closedBall.mp hw']
  have h3 := (div_le_iff₀ hn).mp h2
  have h4 : f.symm z ∈ W := hfW (mem_closedBall.mpr (by
    simp only [Function.comp_apply];linarith [mul_pos ep hn]))
  have h5 := (cmp _ h4 _ hnW).2
  rw [f.apply_symm_apply] at h5
  have h6 := mul_le_mul_of_nonneg_left (show dist z (f (x n)) ≤ T*r n by
    linarith [mul_pos ep hn]) dp.le
  refine ⟨f.symm z,mem_closedBall.mpr (by linarith [mul_pos ep hn]),?_⟩
  rw [Function.comp_apply,f.apply_symm_apply]
  linarith [dist_triangle (F z) w v]

end Light.Charts
