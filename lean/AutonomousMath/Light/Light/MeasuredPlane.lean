import Light.MeasuredSmooth
import Mathlib.Geometry.Euclidean.Volume.Measure

namespace Light.Charts
open Set Metric Filter Topology MeasureTheory MeasureTheory.Measure
open scoped ENNReal

variable {X Y : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]

theorem compact_density [CompactSpace X] {m : ℝ}
    (hd : ∀ p : X, DensityAt p m) : AllDensities (μH[2] : Measure X) m := by
  intro x r hr hz
  rw [Filter.tendsto_def]
  intro U hU
  by_contra h
  obtain ⟨i,hi,bad⟩ := Nat.exists_strictMono_subsequence
    (frequently_atTop'.mp (not_eventually.mp h))
  obtain ⟨p,_,j,hj,hp⟩ := isCompact_univ.tendsto_subseq
    (x := x ∘ i) (fun _ => mem_univ _)
  let k := i ∘ j
  have hk := hd p (x ∘ k) (r ∘ k) hp (fun n => hr _) (hz.comp (hi.comp hj).tendsto_atTop)
  obtain ⟨n,hn⟩ := (hk.eventually (show ∀ᶠ z in 𝓝 (1 : ℝ≥0∞), z ∈ U from hU)).exists
  exact bad (j n) hn

noncomputable def planeMass : ℝ := (μH[2] (ball (0:Plane) 1)).toReal

private theorem planeHaar : (μH[2] : Measure Plane).IsAddHaarMeasure := by
  simpa [Plane] using MeasureTheory.isAddHaarMeasure_hausdorffMeasure (E := Plane)

attribute [local instance] planeHaar

theorem planeMass_pos : 0 < planeMass :=
  ENNReal.toReal_pos (measure_ball_pos μH[2] (0:Plane) zero_lt_one).ne' measure_ball_lt_top.ne

theorem plane_area (s : ℝ) (hs : 0 < s) :
    μH[2] (ball (0:Plane) s) = ENNReal.ofReal (planeMass*s^2) := by
  rw [addHaar_ball_of_pos μH[2] _ hs,ENNReal.ofReal_mul planeMass_pos.le,planeMass,
    ENNReal.ofReal_toReal measure_ball_lt_top.ne,mul_comm]
  simp [Plane]

/-- Measured conclusion on the compact surface. Only the density at the
singular point in the *unsmoothed* space remains as an area hypothesis. -/
theorem moving_measured_plane [CompactSpace Y] {f : Y ≃ₜ X} {o : Y}
    (S : Stages X Plane (f o)) (hs : Asymptotic f o)
    (hd : DensityAt (f o) planeMass) (hreg : ∀ p : Y, p ≠ o → Regular Plane p)
    (x : ℕ → Y) {r : ℕ → ℝ} (hr : ∀ n, 0 < r n) (hz : Tendsto r atTop (𝓝 0)) :
    ∃ A : Exhaustion x r, ∀ g : Plane → ℝ, Continuous g → HasCompactSupport g →
      Tendsto (fun n => ∫ z, g z ∂(A.push (zoom μH[2] planeMass r) n)) atTop
        (𝓝 (∫ z, g z ∂volume)) := by
  apply measured_limit (moving_euclidean_plane S hs hreg x hr hz) _ planeMass_pos hr hz
  apply compact_density
  intro p
  by_cases eq : p = o
  · subst p
    exact hs.density planeMass_pos hd
  exact (hreg _ eq).density planeMass_pos plane_area

end Light.Charts
