import Light.TwinOpen

namespace Light.Twin
open Filter Metric Set

/-- In a proper target, two separated approximate midpoints at vanishing
error give distinct exact midpoints of one nondegenerate pair. -/
theorem compact_midpoints {Z : Type*} [MetricSpace Z] [ProperSpace Z] (o : Z) {L c : ℝ}
    (hc : 0 < c) {e : ℕ → ℝ} (he : Tendsto e atTop (nhds 0))
    (h : ∀ n, ∃ b u v : Z, dist o b ≤ L ∧ c ≤ dist u v + e n ∧
      dist o u ≤ dist o b / 2 + e n ∧ dist u b ≤ dist o b / 2 + e n ∧
      dist o v ≤ dist o b / 2 + e n ∧ dist v b ≤ dist o b / 2 + e n) :
    ∃ b u v : Z, o ≠ b ∧ c ≤ dist u v ∧
      dist o u = dist o b / 2 ∧ dist u b = dist o b / 2 ∧
      dist o v = dist o b / 2 ∧ dist v b = dist o b / 2 := by
  choose b u v H using h
  let T (n : ℕ) := (b n,u n,v n)
  let S := closedBall o (L+1)
  have hs : IsCompact S := isCompact_closedBall _ _
  have ht : ∀ᶠ n in atTop, T n ∈ S ×ˢ S ×ˢ S := by
    filter_upwards [he.eventually (gt_mem_nhds (show (0:ℝ) < 1 by norm_num))] with n hn
    obtain ⟨hb,_,hu,_,hv,_⟩ := H n
    change e n < 1 at hn
    have hL := dist_nonneg.trans hb
    refine ⟨?_,?_,?_⟩ <;> dsimp [T,S] <;> rw [mem_closedBall,dist_comm] <;> linarith
  obtain ⟨⟨B,U,V⟩,_,φ,hφ,hT⟩ := (hs.prod (hs.prod hs)).tendsto_subseq' (x:=T) ht.frequently
  have hb : Tendsto (b ∘ φ) atTop (nhds B) := hT.fst_nhds
  have hu : Tendsto (u ∘ φ) atTop (nhds U) := hT.snd_nhds.fst_nhds
  have hv : Tendsto (v ∘ φ) atTop (nhds V) := hT.snd_nhds.snd_nhds
  have hε := he.comp hφ.tendsto_atTop
  have ho := tendsto_const_nhds (f:=atTop (α:=ℕ)) (x:=o)
  have hm := ((ho.dist hb).div_const 2).add hε
  have sep : c ≤ dist U V + 0 := le_of_tendsto_of_tendsto tendsto_const_nhds
    ((hu.dist hv).add hε) (Eventually.of_forall fun i => (H (φ i)).2.1)
  have a := le_of_tendsto_of_tendsto (ho.dist hu) hm
    (Eventually.of_forall fun i => (H (φ i)).2.2.1)
  have a' := le_of_tendsto_of_tendsto (hu.dist hb) hm
    (Eventually.of_forall fun i => (H (φ i)).2.2.2.1)
  have d := le_of_tendsto_of_tendsto (ho.dist hv) hm
    (Eventually.of_forall fun i => (H (φ i)).2.2.2.2.1)
  have d' := le_of_tendsto_of_tendsto (hv.dist hb) hm
    (Eventually.of_forall fun i => (H (φ i)).2.2.2.2.2)
  have pos : 0 < dist o B := by linarith [dist_triangle_left U V o]
  exact ⟨B,U,V,dist_pos.mp pos,by simpa using sep,by linarith [dist_triangle o U B],
    by linarith [dist_triangle o U B],by linarith [dist_triangle o V B],
    by linarith [dist_triangle o V B]⟩

end Light.Twin
