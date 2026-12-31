import Light.TwinCenters

namespace Light.Twin
open Set Metric Filter
variable {Y Z : Type*} [MetricSpace Y] [MetricSpace Z]

/-- Distortion control on a single ball suffices. There is no use of
density in the target or of larger balls. -/
def Models (z : Y) (o : Z) (L r e : ℝ) :=
  ∃ F : Y → Z, F z = o ∧
    ∀ x ∈ closedBall z ((L+1)*r), ∀ y ∈ closedBall z ((L+1)*r),
      |dist (F x) (F y) - dist x y/r| < e

theorem model_midpoints {a b u v z : Y} {o : Z} {K L c e r : ℝ} (kr : 0 ≤ K)
    (kl : K ≤ L) (rp : 0 < r) (ep : 0 < e) (es : e ≤ 1) (az : dist a z < e*r)
    (q : Lens K c e r a b u v) (g : Models z o L r e) :
    ∃ b u v : Z, dist o b ≤ L+2 ∧ c ≤ dist u v + 4*e ∧
      dist o u ≤ dist o b/2 + 4*e ∧ dist u b ≤ dist o b/2 + 4*e ∧
      dist o v ≤ dist o b/2 + 4*e ∧ dist v b ≤ dist o b/2 + 4*e := by
  obtain ⟨F,rfl,d⟩ := g
  obtain ⟨low,ab,uv,au,ub,av,vb⟩ := q
  have le := mul_le_mul_of_nonneg_right kl rp.le
  have ke := mul_nonneg kr rp.le
  have inside (t) (ht : dist a t ≤ K*r) : t ∈ closedBall z ((L+1)*r) := by
    rw [mem_closedBall]
    linarith only [az,ht,le,mul_le_mul_of_nonneg_right es rp.le,dist_triangle_left t z a]
  have hz : z ∈ closedBall z ((L+1)*r) := by
    rw [mem_closedBall,dist_self];linarith
  have hb := inside b ab
  have hu := inside u (by linarith only [au,ke])
  have hv := inside v (by linarith only [av,ke])
  have D := abs_lt.mp (d z hz b hb)
  have low' : K-2*e ≤ dist z b/r :=
    (le_div_iff₀ rp).mpr (by linarith only [low,az,dist_triangle a z b])
  have top : dist z b/r ≤ L+e :=
    (div_le_iff₀ rp).mpr (by linarith only [az,ab,le,dist_triangle_left z b a])
  have half (x) (hx : x ∈ closedBall z ((L+1)*r))
      (ha : dist a x ≤ K*r/2) (hh : dist x b ≤ K*r/2) :
      dist (F z) (F x) ≤ dist (F z) (F b)/2 + 4*e ∧
        dist (F x) (F b) ≤ dist (F z) (F b)/2 + 4*e := by
    have left : dist z x/r ≤ K/2+e :=
      (div_le_iff₀ rp).mpr (by linarith only [ha,az,dist_triangle_left z x a])
    have right : dist x b/r ≤ K/2 := (div_le_iff₀ rp).mpr (by linarith only [hh])
    constructor
    · linarith only [left,ep,D.1,low',(abs_lt.mp (d z hz x hx)).2]
    · linarith only [right,ep,D.1,low',(abs_lt.mp (d x hx b hb)).2]
  refine ⟨F b,F u,F v,by linarith only [top,D.2,es],?_,(half u hu au ub).1,
    (half u hu au ub).2,half v hv av vb⟩
  linarith only [ep,(lt_div_iff₀ rp).mpr uv,(abs_lt.mp (d u hu v hv)).1]

end Light.Twin
