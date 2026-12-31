import Light.TwinFiber

namespace Light.Twin
open Set Metric Filter UniformSpace
variable {B Y : Type*} [MetricSpace B] [MetricSpace Y]

/-- The basepoint and scales are fixed before testing any proper model.
Only the forward distortion estimate on the ball of radius A+1 is needed. -/
theorem dense_curves [CompleteSpace B] (P : MeshSystem B) (hd : Dense P.vertices)
    (rows : Rows P) {U : Set B} (ho : IsOpen U)
    {f : U → Y} {C : ℝ} {A : NNReal}
    (hf : LipschitzWith A f) (hc : 0 < C) (h : Controls f C) :
    Dense {w : U | ∃ r : ℕ → ℝ, (∀ i, 0 < r i) ∧ Tendsto r atTop (nhds 0) ∧
      ∀ (Z : Type*) [MetricSpace Z] [ProperSpace Z] (o : Z),
      (∀ e : ℝ, 0 < e → ∃ᶠ i in atTop, Models (f w) o A (r i) e) →
        MidpointCurve o A C} := by
  refine (repeated_rows P hd rows ho hf).mono ?_
  intro w hw
  change Repeated f A (f w) at hw
  choose a r hr ha up hs using hw
  have hz : Tendsto r atTop (nhds 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      tendsto_one_div_add_atTop_nhds_zero_nat (fun i => (hr i).le) (fun i => (up i).le)
  exact ⟨r,hr,hz,fun _ _ _ _ good => fiber_curve hf hc h hr ha hs good⟩

/-- For a Lipschitz light map on an open part of the constructed space,
a dense set of points forces entire light curves in midpoint sets. -/
theorem dense_midpoint_curves (M : ℕ → ℕ) {U : Set (Limit M)} (ho : IsOpen U)
    {f : U → Y} {C : ℝ} {A : NNReal}
    (hf : LipschitzWith A f) (hc : 0 < C) (h : Controls f C) :
    Dense {w : U | ∃ r : ℕ → ℝ, (∀ i, 0 < r i) ∧ Tendsto r atTop (nhds 0) ∧
      ∀ (Z : Type*) [MetricSpace Z] [ProperSpace Z] (o : Z),
      (∀ e : ℝ, 0 < e → ∃ᶠ i in atTop, Models (f w) o A (r i) e) →
        MidpointCurve o A C} :=
  dense_curves ((system M).transported Completion.coe_isometry)
    ((system M).transported_dense Completion.coe_isometry Completion.denseRange_coe (dense M))
    (limit_rows M) ho hf hc h

end Light.Twin
