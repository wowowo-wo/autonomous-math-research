import Light.MeasuredMaps

namespace Light.Charts
open Set Metric Filter Topology MeasureTheory MeasureTheory.Measure
open scoped ENNReal

variable {X : Type*} [MetricSpace X] [MeasurableSpace X]
variable {x : ℕ → X} {r : ℕ → ℝ}

namespace Exhaustion

noncomputable def push (A : Exhaustion x r) (μ : ℕ → Measure X) (n : ℕ) : Measure Plane :=
  Measure.map (A.F n) ((μ n).restrict (closedBall (x n) (A.T n * r n)))

omit [MeasurableSpace X] in
theorem sandwich {p y : X} {s T e t : ℝ} {F : X → Plane} {v : Plane}
    (a : BallApprox p s T e F) (hs : 0 < s)
    (hy : y ∈ closedBall p (T*s)) (hd : dist (F y) v < e)
    (ht : dist v 0 + t ≤ T) :
    ball y ((t-2*e)*s) ⊆ F ⁻¹' ball v t ∩ closedBall p (T*s) ∧
    F ⁻¹' ball v t ∩ closedBall p (T*s) ⊆ ball y ((t+2*e)*s) := by
  have d := (abs_lt.mp (a.2.1 y hy p (mem_closedBall_self
    (le_trans dist_nonneg (mem_closedBall.mp hy))))).1
  rw [a.1] at d
  constructor
  · intro z hz
    have zz := (div_lt_iff₀ hs).mpr (mem_ball.mp hz)
    have hz' : z ∈ closedBall p (T*s) := by
      apply mem_closedBall.mpr
      apply (dist_triangle z y p).trans
      rw [← div_le_iff₀ hs,add_div]
      linarith [dist_triangle (F y) v 0]
    refine ⟨show dist (F z) v < t from ?_,hz'⟩
    apply (dist_triangle (F z) (F y) v).trans_lt
    linarith [(abs_lt.mp (a.2.1 z hz' y hy)).2]
  · rintro z ⟨hz,hz'⟩
    apply mem_ball.mpr
    rw [← div_lt_iff₀ hs]
    have lt : dist (F z) v < t := mem_ball.mp hz
    rw [dist_comm] at hd
    linarith [(abs_lt.mp (a.2.1 z hz' y hy)).1,dist_triangle (F z) v (F y)]

/-- The pushforwards here use one choice of maps, independent of the centers and radii. -/
theorem ball_limit (A : Exhaustion x r) (hr : ∀ n, 0 < r n) (μ : ℕ → Measure X)
    {m : ℝ}
    (density : ∀ (y : ℕ → X) (u : ℕ → ℝ) (a : ℝ), 0 < a → Tendsto u atTop (𝓝 a) →
      Tendsto (fun n => μ n (ball (y n) (u n*r n))) atTop (𝓝 (ENNReal.ofReal (m*a^2))))
    (v : ℕ → Plane) {B : ℝ} (hv : ∀ᶠ n in atTop, dist (v n) 0 ≤ B)
    (t : ℕ → ℝ) {a : ℝ} (ha : 0 < a) (ht : Tendsto t atTop (𝓝 a)) :
    Tendsto (fun n => A.push μ n (ball (v n) (t n))) atTop (𝓝 (ENNReal.ofReal (m*a^2))) := by
  classical
  have good : ∀ᶠ n in atTop, BallApprox (x n) (r n) (A.T n) (A.e n) (A.F n) ∧
      dist (v n) 0 + t n ≤ A.T n ∧ 0 < t n := by
    filter_upwards [A.approx,A.large.eventually (eventually_ge_atTop (B+a+1)),hv,
      ht.eventually (gt_mem_nhds (show a < a+1 by linarith)),ht.eventually (lt_mem_nhds ha)]
      with n hn l b u p
    exact ⟨hn,by linarith,p⟩
  have ex : ∀ n, ∃ y : X, (BallApprox (x n) (r n) (A.T n) (A.e n) (A.F n) ∧
      dist (v n) 0 + t n ≤ A.T n ∧ 0 < t n) →
      y ∈ closedBall (x n) (A.T n*r n) ∧ dist (A.F n y) (v n) < A.e n := by
    intro n
    by_cases h : BallApprox (x n) (r n) (A.T n) (A.e n) (A.F n) ∧
        dist (v n) 0 + t n ≤ A.T n ∧ 0 < t n
    · obtain ⟨z,hz,hd⟩ := h.1.2.2.2 (v n) (mem_closedBall.mpr (by linarith [h.2.1,h.2.2]))
      exact ⟨z,fun _ => ⟨hz,hd⟩⟩
    exact ⟨x n,fun h' => (h h').elim⟩
  choose y hy using ex
  have bounds : ∀ᶠ n in atTop, μ n (ball (y n) ((t n-2*A.e n)*r n)) ≤
      A.push μ n (ball (v n) (t n)) ∧ A.push μ n (ball (v n) (t n)) ≤
      μ n (ball (y n) ((t n+2*A.e n)*r n)) := by
    filter_upwards [good] with n hn
    obtain ⟨l,u⟩ := sandwich hn.1 (hr n) (hy n hn).1 (hy n hn).2 hn.2.1
    rw [push, Measure.map_apply (A.meas n) measurableSet_ball,
      Measure.restrict_apply ((A.meas n) measurableSet_ball)]
    exact ⟨measure_mono l,measure_mono u⟩
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (density y (fun n => t n-2*A.e n) a ha ?_)
    (density y (fun n => t n+2*A.e n) a ha ?_)
    (bounds.mono fun _ h => h.1) (bounds.mono fun _ h => h.2)
  · simpa using ht.sub (A.small.const_mul 2)
  · simpa using ht.add (A.small.const_mul 2)

end Exhaustion
end Light.Charts
