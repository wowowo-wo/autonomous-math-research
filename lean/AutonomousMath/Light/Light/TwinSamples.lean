import Light.TwinPhysical
import Light.TwinRow

namespace Light.Twin
open Set Metric UniformSpace

variable {B Y : Type*} [MetricSpace B] [MetricSpace Y]

abbrev Interval := Set.Icc (0:ℝ) 1

/-- Ordered transverse samples with error measured against the parent
edge length. Each sample lies on a replacement path at its midpoint. -/
def Rows (P : MeshSystem B) : Prop :=
  ∀ j, P.good j → ∀ x y, P.E j x y → ∃ q : Interval → B,
    (∀ s t, |dist (q s) (q t)/P.d j - dist s t| ≤ 2*P.ε j) ∧
    ∀ s, ∃ T, MeshRoute (P.E (j+1)) (P.d (j+1)) 0 (P.d j) x y T ∧
      ((0+P.d j)/2,q s) ∈ T

/-- Near-extremality applies to every sample simultaneously. -/
def Samples {D : Type*} [MetricSpace D] (f : D → Y) (L e r : ℝ) (a : Y) : Prop :=
  ∃ K : ℝ, 0 ≤ K ∧ K ≤ L ∧ ∃ b : Y, ∃ q : Interval → D,
    (K-e)*r < dist a b ∧ dist a b ≤ K*r ∧
    (∀ s, dist a (f (q s)) ≤ K*r/2 ∧ dist (f (q s)) b ≤ K*r/2) ∧
    ∀ s t, |dist (q s) (q t)/r - dist s t| ≤ 2*e

theorem ball_samples (P : MeshSystem B) (hd : Dense P.vertices) (hrows : Rows P)
    (o : B) {R e : ℝ} (rp : 0 < R) (ep : 0 < e) {f : closedBall o R → Y} {L : NNReal}
    (hf : LipschitzWith L f) :
    ∃ x : closedBall o R, ∃ r : ℝ, 0 < r ∧ r < e ∧ Samples f L e r (f x) := by
  obtain ⟨j,hj,sm,he,K,hk,kl,x,y,xy,low,cap⟩ := physical_edge P hd o rp ep hf
  obtain ⟨q,hq,paths⟩ := hrows j hj _ _ xy.1
  have guard : dist x.val o + (P.d j - 0) ≤ R := by rw [sub_zero]; exact xy.2
  have sub (s) : q s ∈ closedBall o R := by
    obtain ⟨_,p,h⟩ := paths s
    exact p.bounded guard h
  let w (s) : closedBall o R := ⟨q s,sub s⟩
  have mid (s) : dist (f x) (f (w s)) ≤ K*P.d j/2 ∧ dist (f (w s)) (f y) ≤ K*P.d j/2 := by
    obtain ⟨_,p,h⟩ := paths s
    obtain ⟨T,g,inc⟩ := p.rescale zero_lt_one le_rfl guard x.property y.property
    have z := inc _ _ h (sub s)
    simp only [div_one] at z g
    obtain ⟨p₁,p₂⟩ := path_slopes g cap _ _ z
    exact ⟨p₁.trans_eq (by ring),p₂.trans_eq (by ring)⟩
  refine ⟨x,_,P.level_pos j,sm,K,hk,kl,f y,w,low,?_,mid,fun s t =>
    (hq s t).trans (mul_le_mul_of_nonneg_left he (by norm_num))⟩
  obtain ⟨a,b⟩ := mid ⟨0,le_rfl,zero_le_one⟩
  exact (dist_triangle _ _ _).trans ((add_le_add a b).trans_eq (by ring))

theorem limit_rows (M : ℕ → ℕ) : Rows ((system M).transported Completion.coe_isometry) := by
  rintro j good _ _ ⟨x,y,e,rfl,rfl⟩
  obtain ⟨a,ha,he⟩ := row_param M e good
  let q (s : Interval) := leaf (plan M) j x y (a s)
  refine ⟨fun s => (q s : Limit M),fun s t => ?_,?_⟩
  · rw [Completion.dist_eq]
    exact he s t
  intro s
  obtain ⟨_,p,h⟩ := edge.path e (sub_zero (d (plan M) j)) (ha s)
  exact ⟨_,p.transport Completion.coe_isometry,_,h,rfl⟩

end Light.Twin
