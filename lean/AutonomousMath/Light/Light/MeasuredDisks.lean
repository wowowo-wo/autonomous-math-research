import Light.MeasuredSurface

namespace Light.Charts
open Set Metric Filter Topology MeasureTheory MeasureTheory.Measure
open scoped ENNReal

variable {X Y : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]

/-- One finite stage used for the area estimate. Its underlying space and
the decomposition of old faces are allowed to vary at each scale. -/
structure AreaStage (x : X) (r u Q a : ℝ) where
  Z : Type
  [metric : MetricSpace Z]
  [meas : MeasurableSpace Z]
  [borel : BorelSpace Z]
  p : X → Z
  lipschitz : LipschitzWith 1 p
  onto : Function.Surjective p
  near : ∀ v w, dist v w ≤ dist (p v) (p w) + u
  old : ℕ → Set X
  iso : ∀ i, Isometry ((old i).domRestrict p)
  measurable : ∀ i, MeasurableSet (p '' old i)
  disjoint : Pairwise fun i j => Disjoint (p '' old i) (p '' old j)
  extra : Set X
  cover : ∀ y, y ∈ extra ∨ ∃ i, y ∈ old i
  budget : μH[2] extra ≤ ENNReal.ofReal a
  b : ℝ
  φ : Z → Plane
  chart : Chart dist (p x) b Q φ
  margin : Q*r < 100*b
  one : 1 ≤ Q
  error : 0 ≤ u ∧ u < r

attribute [local instance] AreaStage.metric AreaStage.meas AreaStage.borel

theorem AreaStage.bounds {x : X} {r u Q a : ℝ} (S : AreaStage x r u Q a) :
    ENNReal.ofReal (planeMass*(r-u)^2/Q^4) ≤ μH[2] (ball x r) ∧
    μH[2] (ball x r) ≤ ENNReal.ofReal (planeMass*r^2*Q^4) + ENNReal.ofReal a := by
  have hr := S.error.1.trans_lt S.error.2
  have small := S.chart.mass S.one (sub_pos.mpr S.error.2)
    ((mul_le_mul_of_nonneg_left (sub_le_self _ S.error.1)
      (zero_le_one.trans S.one)).trans_lt S.margin) planeMass_pos plane_area
  have large := S.chart.mass S.one hr S.margin planeMass_pos plane_area
  exact ⟨small.1.trans (collapse_lower (by norm_num) S.lipschitz S.onto S.near x r),
    (collapse_upper (by norm_num) S.lipschitz S.old S.iso S.measurable S.disjoint S.cover x r).trans
      (add_le_add large.2 S.budget)⟩

def AreaStages (p : X) : Prop :=
  ∀ (x : ℕ → X) (r : ℕ → ℝ), Tendsto x atTop (𝓝 p) → (∀ n, 0 < r n) → Tendsto r atTop (𝓝 0) →
    ∃ u Q a : ℕ → ℝ, (∀ n, 0 ≤ a n) ∧ Tendsto (fun n => u n/r n) atTop (𝓝 0) ∧
      Tendsto (fun n => a n/(planeMass*(r n)^2)) atTop (𝓝 0) ∧ Tendsto Q atTop (𝓝 1) ∧
      ∀ᶠ n in atTop, Nonempty (AreaStage (x n) (r n) (u n) (Q n) (a n))

theorem AreaStages.density {p : X} (h : AreaStages p) : DensityAt p planeMass := by
  intro x r hx hr hz
  obtain ⟨u,Q,a,ha,hu,ht,hq,s⟩ := h x r hx hr hz
  exact moving_density x r u Q a planeMass_pos hr ha hu ht hq
    (s.mono fun _ h => h.some.bounds.1) (s.mono fun _ h => h.some.bounds.2)

theorem measured_from_stages [CompactSpace Y] {f : Y ≃ₜ X} {o : Y}
    (S : Stages X Plane (f o)) (hs : Asymptotic f o)
    (ha : AreaStages (f o)) (hreg : ∀ p : Y, p ≠ o → Regular Plane p)
    (x : ℕ → Y) {r : ℕ → ℝ} (hr : ∀ n, 0 < r n) (hz : Tendsto r atTop (𝓝 0)) :
    ∃ A : Exhaustion x r, ∀ g : Plane → ℝ, Continuous g → HasCompactSupport g →
      Tendsto (fun n => ∫ z, g z ∂(A.push
        (fun i => (ENNReal.ofReal ((r i)^2))⁻¹ • μHE[2]) n)) atTop
        (𝓝 (∫ z, g z ∂volume)) :=
  measured_surface S hs ha.density hreg x hr hz

end Light.Charts
