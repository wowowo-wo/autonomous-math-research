import Light.ChartRescale
import Light.ChartSelect

namespace Light.Charts
open Filter Topology Set Metric
variable {X E : Type*} [MetricSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E]
  {x : ℕ → X} {r : ℕ → ℝ}

omit [NormedSpace ℝ E] in
theorem BallApprox.mono {p : X} {s T ε ε' : ℝ} {F : X → E}
    (h : BallApprox p s T ε F) (hle : ε ≤ ε') : BallApprox p s T ε' F := by
  refine ⟨h.1,fun y hy z hz => (h.2.1 y hy z hz).trans_le hle,
    h.2.2.1.trans (ball_subset_ball (by linarith)),?_⟩
  intro v hv
  obtain ⟨y,hy,hd⟩ := h.2.2.2 v hv
  exact ⟨y,hy,hd.trans_le hle⟩

/-- A single radius in the pointed criterion. A and K may vary independently.
The margin is inherited from the stage chart, using T*r ≤ b. -/
theorem moving_radius {T : ℝ} (ht : 0 < T) (hr : ∀ n, 0 < r n)
    {d d' : ℕ → X → X → ℝ} {A K u b : ℕ → ℝ}
    (hQ : Tendsto (fun n => A n*K n) atTop (𝓝 1))
    (hu : Tendsto (fun n => u n/r n) atTop (𝓝 0))
    (hc : ∀ᶠ n in atTop, Comparison (d n) (d' n) (K n) (u n) ∧
      1 ≤ A n ∧ T*r n ≤ b n ∧ ∃ φ : X → E, Nonempty (Chart (d n) (x n) (b n) (A n) φ))
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n in atTop, ∃ F : X → E, BallApprox (x n) (r n) T ε F := by
  let e := min ε (T/2)
  have hp : 0 < e := by unfold e; positivity
  have hel : e < T := (min_le_right _ _).trans_lt (by linarith)
  have lim : Tendsto (fun n => (A n*K n-1)*(2*T+u n/r n)+u n/r n) atTop (𝓝 0) := by
    simpa using ((hQ.sub_const 1).mul (hu.const_add (2*T))).add hu
  filter_upwards [hc,hQ.eventually_lt_const (show (1:ℝ)<2 by norm_num),
    hu.eventually_lt_const ht,lim.eventually_lt_const (half_pos hp)] with n hn hq hu' hlim
  obtain ⟨h,ha,hb,φ,⟨c⟩⟩ := hn
  have hk : K n < 2 := (le_mul_of_one_le_left (by linarith [h.one] : 0 ≤ K n) ha).trans_lt hq
  have h1 := (div_lt_iff₀ (hr n)).mp hu'
  have hm : K n*(T*r n+u n) < 100*b n := by
    have h2 := mul_pos ht (hr n)
    linarith [mul_lt_mul_of_pos_right hk (show 0 < T*r n+u n by linarith [h.nonneg])]
  exact ⟨_,(h.approx c ha ht (hr n) hm hp hel hlim).mono (min_le_left _ _)⟩

/-- Input data indexed by the actual stages. K j is the comparison from
stage j to j+1, and t j is the remaining additive tail at stage j.
The function α bounds the chart constants in neighborhoods of o. -/
structure Stages (X E : Type*) [MetricSpace X] [NormedAddCommGroup E] (o : X) where
  d : ℕ → X → X → ℝ
  b : ℕ → ℝ
  bpos : ∀ j, 0 < b j
  mono : Antitone b
  shrink : Tendsto b atTop (𝓝 0)
  K : ℕ → ℝ
  K_lim : Tendsto K atTop (𝓝 1)
  t : ℕ → ℝ
  tail : Tendsto (fun j => t j / b j) atTop (𝓝 0)
  compare : ∀ j, Comparison (d j) (d (j+1)) (K j) (t (j+1))
  U : ℕ → Set X
  near : ∀ m, 1 ≤ m → U m ∈ 𝓝 o
  α : ℕ → ℝ
  α_lim : Tendsto α atTop (𝓝 1)
  charts : ∀ j m, 1 ≤ m → m ≤ j → ∀ p ∈ U m, 1 ≤ α m ∧
    ∃ φ : X → E, Nonempty (Chart (d j) p (b j) (α m) φ)

theorem Stages.moving_limit {o : X} (S : Stages X E o)
    (hx : Tendsto x atTop (𝓝 o)) (hr : ∀ n, 0 < r n)
    (hz : Tendsto r atTop (𝓝 0)) : PointedLimit E x r := by
  intro T ht ε he
  obtain ⟨j,hj,hb⟩ := select_scale S.bpos S.mono S.shrink hr hz ht
  obtain ⟨m,hm,hU⟩ := select_chart hx S.near hj
  have hj' : Tendsto (fun n => j n+1) atTop atTop :=
    tendsto_atTop_mono (fun _ => Nat.le_succ _) hj
  have hu : Tendsto (fun n => S.t (j n+1)/r n) atTop (𝓝 0) := by
    have h0 : Tendsto (fun n => (S.t (j n+1)/S.b (j n+1))*T) atTop (𝓝 0) := by
      simpa [Function.comp_def] using (S.tail.comp hj').mul_const T
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h0
    · exact Eventually.of_forall fun n => div_nonneg (S.compare (j n)).nonneg (hr n).le
    filter_upwards [hb] with n hn
    have h := mul_le_mul_of_nonneg_left hn.1 (S.compare (j n)).nonneg
    rw [div_le_iff₀ (hr n)]
    have hpos := S.bpos (j n+1)
    field_simp
    linarith
  have hQ : Tendsto (fun n => S.α (m n)*S.K (j n)) atTop (𝓝 1) := by
    simpa [Function.comp_def] using (S.α_lim.comp hm).mul (S.K_lim.comp hj)
  refine moving_radius ht hr (d := fun n => S.d (j n)) (d' := fun n => S.d (j n+1))
    (A := fun n => S.α (m n)) (K := fun n => S.K (j n)) (u := fun n => S.t (j n+1))
    (b := fun n => S.b (j n)) hQ hu ?_ he
  filter_upwards [hb,hU] with n hn h
  obtain ⟨ha,hh⟩ := S.charts _ _ h.1 h.2.1 _ h.2.2
  exact ⟨S.compare _,ha,hn.2,hh⟩

end Light.Charts
