import Light.EndpointCover
namespace Light.Sharp.Limit
open Set Filter Topology

theorem component_trace (m : ℕ) (x y : G m) : Traces x y (dist x y) := by
  obtain ⟨f,hx,hy,hf⟩ := geo m x y
  have hl : LipschitzOnWith 1 f (Icc 0 (dist x y)) := by
    apply LipschitzOnWith.of_dist_le_mul
    intro u hu v hv
    rw [hf u hu v hv,NNReal.coe_one,one_mul]
  have h := trace_interval hl (show 0 ∈ Icc (0:ℝ) (dist x y) from ⟨le_rfl,dist_nonneg⟩)
    (show dist x y ∈ Icc (0:ℝ) (dist x y) from ⟨dist_nonneg,le_rfl⟩)
  rwa [hx,hy,Real.dist_eq,zero_sub,abs_neg,abs_of_nonneg dist_nonneg] at h

theorem section_trace (x y : Stream) : Traces (x:X) (y:X) (dist (x:X) (y:X)) := by
  choose f hf hx hy using fun m => component_trace m (x.get m) (y.get m)
  let F (t : ℝ) : Stream := ⟨fun m => f m (t*2^m)⟩
  have hh (u v : ℝ) (m : ℕ) : d (F u) (F v) m ≤ dist u v := by
    apply (div_le_iff₀ (by positivity : (0:ℝ)<2^m)).mpr
    have h := (hf m).dist_le_mul (u*2^m) (v*2^m)
    rw [NNReal.coe_one,one_mul,Real.dist_eq,← sub_mul,abs_mul,
      abs_of_pos (by positivity : (0:ℝ)<2^m)] at h
    exact h
  refine ⟨fun t => (F t:X),LipschitzWith.of_dist_le_mul ?_,?_,?_⟩
  · intro u v
    rw [NNReal.coe_one,one_mul]
    exact le_of_tendsto_of_tendsto (td (F u) (F v)) tendsto_const_nhds
      (Eventually.of_forall (hh u v))
  · have h0 : F 0 = x := by
      cases x
      unfold F
      congr
      funext m
      rw [zero_mul,hx]
    change (F 0:X) = (x:X); rw [h0]
  · let D := dist (x:X) (y:X)
    have hlim := (tendsto_const_nhds (x := D)).dist (td x y)
    change Tendsto _ L (𝓝 (dist D D)) at hlim
    rw [dist_self] at hlim
    have h0 : dist (F D:X) (y:X) ≤ 0 := by
      apply le_of_tendsto_of_tendsto (td (F D) y) hlim
      apply Eventually.of_forall
      intro m
      have h := hh D (d x y m) m
      change d (F D) y m ≤ dist D (d x y m)
      unfold d at h ⊢
      exact (by simpa only [F,div_mul_cancel₀ _ (by positivity : (2:ℝ)^m ≠ 0),hy] using h)
    exact dist_eq_zero.mp (le_antisymm h0 dist_nonneg)

theorem endpoint_geodesic : Geodesic X := by
  intro x y
  let D := dist x y
  let A : Set (ℝ → X) := {f | LipschitzWith 1 f}
  have ha : IsCompact A := (isClosed_setOfPred_lipschitzWith 1).isCompact
  have hn : A.Nonempty := ⟨fun _ => x,(LipschitzWith.const x).weaken zero_le_one⟩
  let err (f : ℝ → X) := dist x (f 0) + dist y (f D)
  obtain ⟨f,hf,hmin⟩ := ha.exists_isMinOn hn (f := err)
    (((continuous_const.dist (continuous_apply 0)).add
      (continuous_const.dist (continuous_apply D))).continuousOn)
  have he : err f ≤ 0 := by
    by_contra! h
    obtain ⟨u,hu⟩ := dense x (show 0 < err f/5 by linarith)
    obtain ⟨v,hv⟩ := dense y (show 0 < err f/5 by linarith)
    obtain ⟨g,hg,hg0,hg1⟩ := section_trace u v
    have hm : err f ≤ err g := hmin (show g ∈ A from hg)
    unfold err at hm
    rw [hg0] at hm
    have h1 := hg.dist_le_mul D (dist (u:X) (v:X))
    rw [hg1,NNReal.coe_one,one_mul,Real.dist_eq] at h1
    have h2 : |D-dist (u:X) (v:X)| ≤ dist x (u:X)+dist y (v:X) := by
      rw [← Real.dist_eq]
      exact dist_dist_dist_le _ _ _ _
    change err f ≤ _ at hm
    linarith [dist_triangle_right y (g D) (v:X)]
  unfold err at he
  have h0 : f 0 = x := (dist_eq_zero.mp (by
    linarith [dist_nonneg (x := x) (y := f 0), dist_nonneg (x := y) (y := f D)])).symm
  have h1 : f D = y := (dist_eq_zero.mp (by
    linarith [dist_nonneg (x := x) (y := f 0), dist_nonneg (x := y) (y := f D)])).symm
  exact ⟨f,h0,h1,Traces.minimizing hf h0 h1⟩

end Light.Sharp.Limit
