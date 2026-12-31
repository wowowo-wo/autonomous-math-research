import Light.TwinModels

namespace Light.Twin
open Set Metric

/-- Carry a whole family of near-midpoints into a single pointed model.
The same approximation controls all pairs in the parametrized family. -/
theorem model_curve {D Y Z : Type*} [MetricSpace D] [MetricSpace Y] [MetricSpace Z]
    {f : D → Y} {z a b : Y} {o : Z} {K L e r : ℝ} (q : Set.Icc (0:ℝ) 1 → D)
    (hk : 0 ≤ K) (kl : K ≤ L) (ep : 0 < e) (es : e ≤ 1) (rp : 0 < r)
    (az : dist a z < e*r) (low : (K-e)*r < dist a b) (up : dist a b ≤ K*r)
    (cap : ∀ s, dist a (f (q s)) ≤ K*r/2 ∧ dist (f (q s)) b ≤ K*r/2)
    (g : Models z o L r e) :
    ∃ B : Z, ∃ v : Set.Icc (0:ℝ) 1 → Z, (dist o B ≤ L+2 ∧
      ∀ s, dist o (v s) ≤ dist o B/2 + 4*e ∧ dist (v s) B ≤ dist o B/2 + 4*e) ∧
      ∀ s t, |dist (v s) (v t) - dist (f (q s)) (f (q t))/r| < e := by
  obtain ⟨F,rfl,d⟩ := g
  have le := mul_le_mul_of_nonneg_right kl rp.le
  have ke := mul_nonneg hk rp.le
  have inside (t) (ht : dist a t ≤ K*r) : t ∈ closedBall z ((L+1)*r) := by
    rw [mem_closedBall]
    linarith only [az,ht,le,mul_le_mul_of_nonneg_right es rp.le,dist_triangle_left t z a]
  have hz : z ∈ closedBall z ((L+1)*r) := by
    rw [mem_closedBall,dist_self]
    linarith only [ke,le,rp]
  have hb := inside b up
  have hv (s) := inside (f (q s)) (by linarith only [(cap s).1,ke])
  have bound := abs_lt.mp (d z hz b hb)
  have low' : K-2*e ≤ dist z b/r :=
    (le_div_iff₀ rp).mpr (by linarith only [low,az,dist_triangle a z b])
  have top : dist z b/r ≤ L+e :=
    (div_le_iff₀ rp).mpr (by linarith only [az,up,le,dist_triangle_left z b a])
  refine ⟨F b,fun s => F (f (q s)),⟨by linarith only [top,bound.2,es],?_⟩,
    fun s t => d _ (hv s) _ (hv t)⟩
  intro s
  have left : dist z (f (q s))/r ≤ K/2+e :=
    (div_le_iff₀ rp).mpr (by linarith only [(cap s).1,az,dist_triangle_left z (f (q s)) a])
  have right : dist (f (q s)) b/r ≤ K/2 :=
    (div_le_iff₀ rp).mpr (by linarith only [(cap s).2])
  constructor
  · linarith only [left,ep,bound.1,low',(abs_lt.mp (d z hz _ (hv s))).2]
  · linarith only [right,ep,bound.1,low',(abs_lt.mp (d _ (hv s) b hb)).2]

end Light.Twin
