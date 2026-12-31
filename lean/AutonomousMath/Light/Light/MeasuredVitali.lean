import Light.MeasuredMaps
import Mathlib.MeasureTheory.Covering.BesicovitchVectorSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

namespace Light.Charts
open Set Metric Filter Topology MeasureTheory
open scoped ENNReal

/-- In the plane the masses of open balls suffice for the lower
Portmanteau inequality. We exhaust an open set in measure by disjoint
closed balls and use the open interiors for the approximating measures. -/
theorem plane_open_lower {ν : ℕ → Measure Plane}
    (h : ∀ v : Plane, ∀ t : ℝ, 0 < t →
      Tendsto (fun n => ν n (ball v t)) atTop (𝓝 (volume (ball v t))))
    (U : Set Plane) (ho : IsOpen U) :
    volume U ≤ liminf (fun n => ν n U) atTop := by
  classical
  let f (x : Plane) := {t : ℝ | closedBall x t ⊆ U}
  have small : ∀ x ∈ U, ∀ δ > 0, (f x ∩ Ioo 0 δ).Nonempty := by
    intro x hx d hd
    obtain ⟨e,he,hs⟩ := Metric.mem_nhds_iff.mp (ho.mem_nhds hx)
    obtain ⟨r,hr,hr'⟩ := exists_between (lt_min hd he)
    exact ⟨r,(closedBall_subset_ball (lt_min_iff.mp hr').2).trans hs,hr,(lt_min_iff.mp hr').1⟩
  obtain ⟨s,r,hc,_,good,cover,disj⟩ :=
    Besicovitch.exists_disjoint_closedBall_covering_ae volume f U small (fun _ => 1)
      (fun _ _ => zero_lt_one)
  have sub : volume U ≤ volume (⋃ x ∈ s, closedBall x (r x)) := by
    apply measure_mono_ae
    exact ae_subset.mpr cover
  rw [measure_biUnion hc disj (fun _ _ => measurableSet_closedBall),tsum_eq_iSup_sum] at sub
  refine sub.trans (iSup_le fun I => ?_)
  have t : Tendsto (fun n => ∑ x ∈ I, ν n (ball x.val (r x.val))) atTop
      (𝓝 (∑ x ∈ I, volume (closedBall x.val (r x.val)))) := by
    apply tendsto_finsetSum
    intro x _
    rw [MeasureTheory.Measure.addHaar_closedBall_eq_addHaar_ball]
    exact h _ _ (good _ x.property).2.1
  rw [← t.liminf_eq]
  refine liminf_le_liminf (Eventually.of_forall fun n => ?_)
  have dis : (↑I : Set s).PairwiseDisjoint (fun x => ball x.val (r x.val)) := by
    intro a _ b _ ne
    exact (disj a.property b.property (fun he => ne (Subtype.ext he))).mono
      ball_subset_closedBall ball_subset_closedBall
  rw [← measure_biUnion_finset dis (fun _ _ => measurableSet_ball)]
  exact measure_mono (iUnion₂_subset fun x _ => ball_subset_closedBall.trans (good _ x.property).1)

end Light.Charts
