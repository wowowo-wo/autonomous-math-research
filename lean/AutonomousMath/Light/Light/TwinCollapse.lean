import Light.TwinLens
import Light.Target
import Light.ChartPlane
namespace Light.Twin
open Set
noncomputable section
variable {p : Plan} {x y z : V} {j : ℕ}

open Charts Filter Metric
variable {Y H : Type*} [MetricSpace Y] [NormedAddCommGroup H]
    {K c δ r : ℝ} {a b u v : Y}

theorem squeeze_mid (K c δ D m s t : ℝ) (hk : 0 ≤ K) (_hc : 0 < c)
    (he : δ ≤ c/4) (ep : 0 < δ) (small : 128*(K+1)*δ ≤ c^2)
    (hb : K-2*δ ≤ D) (hs : |s| ≤ K/2+δ) (ht : |t| ≤ K/2+δ)
    (hm : m^2 ≤ (s^2+t^2)/2-D^2/4) : m ≤ c/3 := by
  have h1 : s^2 ≤ (K/2+δ)^2 := by
    simpa using pow_le_pow_left₀ (abs_nonneg s) hs 2
  have h2 : t^2 ≤ (K/2+δ)^2 := by
    simpa using pow_le_pow_left₀ (abs_nonneg t) ht 2
  have low : K^2-4*K*δ ≤ D^2 := by
    nlinarith only [sq_nonneg (D-K),mul_le_mul_of_nonneg_left hb hk]
  have hi := pow_le_pow_left₀ ep.le he 2
  have upper : m^2 ≤ (c/3)^2 := by linarith only [hm,h1,h2,low,hi,small,ep,sq_nonneg c]
  nlinarith

theorem exclude_lens (h : Lens K c δ r a b u v) (hk : 0 ≤ K) (hc : 0 < c)
    (he : δ ≤ c/4) (ep : 0 < δ) (small : 128*(K+1)*δ ≤ c^2)
    (hr : 0 < r) {F : Y → H} (good : BallApprox a r (K+1) δ F) (cn : CN H) : False := by
  obtain ⟨lb,ab,uv,au,ub,av,vb⟩ := h
  have ha : a ∈ closedBall a ((K+1)*r) := mem_closedBall.mpr (by rw [dist_self];positivity)
  have hb : b ∈ closedBall a ((K+1)*r) := mem_closedBall.mpr (by rw [dist_comm];linarith)
  have hu : u ∈ closedBall a ((K+1)*r) := mem_closedBall.mpr (by rw [dist_comm];nlinarith)
  have hv : v ∈ closedBall a ((K+1)*r) := mem_closedBall.mpr (by rw [dist_comm];nlinarith)
  have bound (x y : Y) (hx : x ∈ closedBall a ((K+1)*r))
      (hy : y ∈ closedBall a ((K+1)*r)) (hxy : dist x y ≤ K*r/2) :
      |dist (F x) (F y)| ≤ K/2+δ := by
    rw [abs_of_nonneg dist_nonneg]
    have hq : dist x y / r ≤ K/2 := (div_le_iff₀ hr).mpr (by linarith)
    linarith [(abs_lt.mp (good.2.1 x hx y hy)).2]
  have front : K-2*δ ≤ dist (F a) (F b) := by
    linarith [(abs_lt.mp (good.2.1 a ha b hb)).1, (lt_div_iff₀ hr).mpr lb]
  obtain ⟨m,_,_,g⟩ := cn (F a) (F b)
  have step := squeeze_mid K c δ _ _ _ _ hk hc he ep small front
    (bound a u ha hu au) (bound u b hu hb ub) (g (F u))
  have next := squeeze_mid K c δ _ _ _ _ hk hc he ep small front
    (bound a v ha hv av) (bound v b hv hb vb) (g (F v))
  linarith [(abs_lt.mp (good.2.1 u hu v hv)).1,(lt_div_iff₀ hr).mpr uv,
    dist_triangle_right (F u) (F v) m]

end
end Light.Twin
