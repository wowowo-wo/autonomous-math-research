import Light.TwinOpen

namespace Light.Twin
open Set Filter Topology Metric

/-- One cofinal filter suffices for the whole family, without an
equicontinuity assumption on its parametrizations. Properness gives
compactness of the two closed balls used to extract the limits. -/
theorem curve_limit {Z : Type*} [MetricSpace Z] [ProperSpace Z] (o : Z)
    {L : ℝ} {e : ℕ → ℝ} (he : Tendsto e atTop (nhds 0))
    (b : ℕ → Z) (u : ℕ → Set.Icc (0:ℝ) 1 → Z)
    (h : ∀ n, dist o (b n) ≤ L ∧ ∀ t, dist o (u n t) ≤ dist o (b n)/2 + e n ∧
      dist (u n t) (b n) ≤ dist o (b n)/2 + e n) :
    ∃ (l : Filter ℕ) (_ : l.NeBot) (B : Z) (v : Set.Icc (0:ℝ) 1 → Z), l ≤ atTop ∧
      (∀ t, Tendsto (fun n => u n t) l (nhds (v t))) ∧
      (∀ t, dist o (v t) = dist o B/2 ∧ dist (v t) B = dist o B/2) := by
  let U : Ultrafilter ℕ := Ultrafilter.of atTop
  let l : Filter ℕ := U
  have hl : l ≤ atTop := Ultrafilter.of_le atTop
  have hn : l.NeBot := U.neBot
  have extract (x : ℕ → Z) (R : ℝ) (hx : ∀ᶠ n in atTop, dist o (x n) ≤ R) :
      ∃ z, Tendsto x l (𝓝 z) := by
    have bounded : ∀ᶠ n in l, x n ∈ closedBall o R := by
      filter_upwards [hx.filter_mono hl] with n en
      exact mem_closedBall.mpr ((dist_comm _ _).trans_le en)
    obtain ⟨z,_,hz⟩ := (isCompact_closedBall o R).ultrafilter_le_nhds (U.map x)
      (show map x l ≤ 𝓟 (closedBall o R) from le_principal_iff.mpr (mem_map.mpr bounded))
    exact ⟨z,hz⟩
  obtain ⟨B,hB⟩ := extract b L (Eventually.of_forall fun n => (h n).1)
  have lim (t : Icc (0:ℝ) 1) : ∃ y, Tendsto (fun n => u n t) l (𝓝 y) := by
    apply extract _ (L/2+1)
    filter_upwards [he.eventually_lt_const zero_lt_one] with n en
    linarith [(h n).1,((h n).2 t).1]
  choose v hv using lim
  refine ⟨l,hn,B,v,hl,hv,?_⟩
  intro t
  have ho := tendsto_const_nhds (x := o) (f := l)
  have hd := ((ho.dist hB).div_const 2).add (he.mono_left hl)
  have left := le_of_tendsto_of_tendsto (ho.dist (hv t)) hd
    (Eventually.of_forall fun n => ((h n).2 t).1)
  have right := le_of_tendsto_of_tendsto ((hv t).dist hB) hd
    (Eventually.of_forall fun n => ((h n).2 t).2)
  constructor <;> linarith [dist_triangle o (v t) B]

end Light.Twin
