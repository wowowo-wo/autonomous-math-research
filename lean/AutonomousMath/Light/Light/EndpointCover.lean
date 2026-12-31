import Light.EndpointBase
namespace Light.Sharp.Limit
open Filter Topology Metric Set UniformSpace Real

theorem dense (x : X) {r : ℝ} (hr : 0 < r) : ∃ y : Stream, dist x (y:X) < r :=
  Metric.denseRange_iff.mp Completion.denseRange_coe x r hr

theorem section_cover (p : Stream) {R r : ℝ} (hr : 0 < r) (hR : r ≤ R) :
    ∃ n : ℕ, (n:ℝ) ≤ 1088*(R/r)*(1+log (R/r)) ∧
      ∃ f : Fin n → Stream, ∀ x : Stream, dist (p:X) (x:X) < R →
        ∃ i, dist (x:X) (f i:X) ≤ r := by
  let B := 1088*(R/r)*(1+log (R/r))
  let N := ⌊B⌋₊
  have ht := (one_le_div hr).mpr hR
  have hb : 0 ≤ B := by have := log_nonneg ht; unfold B; positivity
  have h (m : ℕ) : ∃ f : Fin N → G m, ∀ x : G m,
      dist (p.get m) x < R*2^m → ∃ i, dist x (f i) < r*2^m := by
    have hg : CoverProfile (G m) := graph_profile m 0
    obtain ⟨n,hn,f,hf⟩ := hg (p.get m) (R*2^m) (r*2^m) (by positivity)
      (mul_le_mul_of_nonneg_right hR (by positivity))
    rw [mul_div_mul_right _ _ (by positivity)] at hn
    have hle : n ≤ N := Nat.le_floor hn
    refine ⟨fun i => if hi : i.val < n then f ⟨i.val,hi⟩ else root m,fun x hx => ?_⟩
    obtain ⟨i,hi⟩ := hf x hx
    exact ⟨i.castLE hle,by simpa using hi⟩
  choose f hf using h
  let F (i : Fin N) : Stream := ⟨fun m => f m i⟩
  refine ⟨N,Nat.floor_le hb,F,?_⟩
  intro x hx
  have he : ∀ᶠ m in L, ∃ i, d x (F i) m ≤ r := by
    filter_upwards [(td p x).eventually (gt_mem_nhds hx)] with m hm
    obtain ⟨i,hi⟩ := hf m (x.get m) ((div_lt_iff₀ (by positivity : (0:ℝ)<2^m)).mp hm)
    exact ⟨i,(div_le_iff₀ (by positivity : (0:ℝ)<2^m)).mpr hi.le⟩
  obtain ⟨i,hi⟩ := frequently_exists.mp he.frequently
  exact ⟨i,le_of_tendsto_of_tendsto_of_frequently (td x (F i)) tendsto_const_nhds hi⟩

theorem endpoint_cover (p : X) {R r : ℝ} (hr : 0 < r) (hR : r ≤ R) :
    ∃ n : ℕ, (n:ℝ) ≤ 17408*(R/r)*(1+log (R/r)) ∧
      ∃ f : Fin n → X, ∀ x : X, dist p x < R → ∃ i, dist x (f i) < r := by
  obtain ⟨q,hq⟩ := dense p (show 0 < r/2 by positivity)
  obtain ⟨n,hn,F,hF⟩ := section_cover q (show 0 < r/2 by positivity)
    (show r/2 ≤ 2*R by linarith)
  refine ⟨n,?_,fun i => F i,?_⟩
  · rw [show 2*R/(r/2) = 4*(R/r) by ring,
      log_mul (by norm_num) (by have := (one_le_div hr).mpr hR; linarith)] at hn
    have ht := (one_le_div hr).mpr hR
    have h4 := log_le_sub_one_of_pos (show (0:ℝ)<4 by norm_num)
    linarith [mul_le_mul_of_nonneg_left h4 (show 0 ≤ R/r by linarith),
      mul_nonneg (show 0 ≤ R/r by linarith) (log_nonneg ht)]
  intro x hx
  obtain ⟨y,hy⟩ := dense x (show 0 < r/2 by positivity)
  obtain ⟨i,hi⟩ := hF y (by linarith [dist_triangle_left (q:X) (y:X) p, dist_triangle p x (y:X)])
  exact ⟨i,by linarith [dist_triangle x (y:X) (F i:X)]⟩

theorem radius (x : X) : dist origin x ≤ 1 := by
  by_contra! h
  obtain ⟨y,hy⟩ := dense x (sub_pos.mpr h)
  have hh : dist origin (y:X) ≤ 1 := by
    apply le_of_tendsto_of_tendsto (td ⟨root⟩ y) tendsto_const_nhds
    exact Eventually.of_forall fun m => (div_le_iff₀ (by positivity : (0:ℝ)<2^m)).mpr
      (by rw [one_mul];exact root_dist _)
  linarith [dist_triangle_right origin x (y:X)]

instance compact : CompactSpace X := by
  apply isCompact_univ_iff.mp
  refine isCompact_iff_totallyBounded_isComplete.mpr ⟨Metric.totallyBounded_iff.mpr ?_,
    isClosed_univ.isComplete⟩
  intro ε he
  obtain ⟨n,_,F,hF⟩ := endpoint_cover origin (show 0 < ε by exact he)
    (show ε ≤ ε+2 by linarith)
  refine ⟨range F,finite_range F,?_⟩
  intro x _
  obtain ⟨i,hi⟩ := hF x (by linarith [radius x])
  exact mem_iUnion₂.mpr ⟨F i,mem_range_self i,hi⟩
end Light.Sharp.Limit
