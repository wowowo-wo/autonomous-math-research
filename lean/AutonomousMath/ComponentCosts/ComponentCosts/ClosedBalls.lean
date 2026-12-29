import ComponentCosts.Resolution

namespace ComponentCosts.Observations

open scoped Classical

variable (P : Input 1) {q : ℝ}

/-- A smallest observed subrange containing two points lies in every
internal ball containing both. Every member is therefore a possible center. -/
theorem resolved_cut (hq : 1 ≤ q)
    (cut : letI := P.metric
           ∀ i (z : P.X) (r : ℝ), z ∈ P.R i → 0 ≤ r →
             ∃ j, P.R j = P.R i ∩ Metric.closedBall z r) : P.resolved q := by
  let := P.metric
  let := P.fin
  let := Fintype.ofEquiv (Fin P.m) (P.loc.trans (Equiv.prodUnique P.X (Fin 1)))
  intro i x hx y hy
  let S := Finset.univ.filter fun j => P.R j ⊆ P.R i ∧ x ∈ P.R j ∧ y ∈ P.R j
  obtain ⟨k,hk,least⟩ := S.exists_min_image (fun j => (P.R j).toFinset.card)
    ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _,Set.Subset.rfl,hx,hy⟩⟩
  obtain ⟨sub,hxk,hyk⟩ := (Finset.mem_filter.mp hk).2
  have within (z : P.X) (hz : z ∈ P.R k) (dx : dist x z ≤ dist x y)
      (dy : dist y z ≤ dist x y) : ∀ u ∈ P.R k, dist u z ≤ dist x y := by
    obtain ⟨j,hj⟩ := cut k z (dist x y) hz dist_nonneg
    have hsub : P.R j ⊆ P.R k := by rw [hj]; exact Set.inter_subset_left
    have hjS : j ∈ S := by
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _, hsub.trans sub, ?_⟩
      rw [hj]
      exact ⟨⟨hxk,Metric.mem_closedBall.mpr dx⟩,⟨hyk,Metric.mem_closedBall.mpr dy⟩⟩
    have eq := Finset.eq_of_subset_of_card_le (Set.toFinset_subset_toFinset.mpr hsub)
      (least j hjS)
    intro u hu
    have mem : u ∈ P.R j := Set.mem_toFinset.mp (eq.symm ▸ Set.mem_toFinset.mpr hu)
    rw [hj] at mem
    exact Metric.mem_closedBall.mp mem.2
  have fromX := within x hxk (by rw [dist_self]; exact dist_nonneg) (by rw [dist_comm])
  have fromY := within y hyk le_rfl (by rw [dist_self]; exact dist_nonneg)
  refine ⟨k,sub,hxk,hyk,?_⟩
  intro u hu v hv
  have dx : dist x v ≤ dist x y := by rw [dist_comm]; exact fromX v hv
  have dy : dist y v ≤ dist x y := by rw [dist_comm]; exact fromY v hv
  exact (within v hv dx dy u hu).trans (le_mul_of_one_le_left dist_nonneg hq)

theorem resolved_balls (hq : 1 ≤ q) (closed : P.closedRanges)
    (balls : letI := P.metric
             ∀ (x : P.X) (r : ℝ), 0 ≤ r → ∃ i, P.R i = Metric.closedBall x r) :
    P.resolved q := by
  let := P.metric
  apply resolved_cut P hq
  intro i z r hz hr
  obtain ⟨j,hj⟩ := balls z r hr
  rw [← hj]
  exact closed.2 i j ⟨z,hz,by rw [hj,Metric.mem_closedBall,dist_self]; exact hr⟩

theorem cut_uniform
    (cut : letI := P.metric
           ∀ i (z : P.X) (r : ℝ), z ∈ P.R i → 0 ≤ r →
             ∃ j, P.R j = P.R i ∩ Metric.closedBall z r) :
    ∃ n : ℕ, ∀ (μ : ℝ) (hμ : 1 ≤ μ) (K : Type) [Field K] (d r : ℕ),
      P.Budget hμ K d r ↔ n*d ≤ r := by
  obtain ⟨n,h⟩ := resolved_uniform P
  exact ⟨n, fun μ hμ => h μ hμ (resolved_cut P (one_le_mul_of_one_le_of_one_le hμ hμ) cut)⟩

theorem balls_cost {μ : ℝ} (hμ : 1 ≤ μ) (closed : P.closedRanges)
    (balls : letI := P.metric
             ∀ (x : P.X) (r : ℝ), 0 ≤ r → ∃ i, P.R i = Metric.closedBall x r) :
    P.linearCost hμ :=
  resolved_cost P hμ (resolved_balls P (one_le_mul_of_one_le_of_one_le hμ hμ) closed balls)

end ComponentCosts.Observations
