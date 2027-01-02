import Bic.ContinuityAtInfinity
import Mathlib.Topology.Order.MonotoneConvergence

/-! # Preservation of the asymptotic distance of rays -/
noncomputable section
open Filter Set Topology
namespace Bic.Rank.Radial
variable {X Y : Type*} [MetricSpace X] [MetricSpace Y] {o : X} {p : Y}
  {A : Radial X o} {B : Radial Y p}

def ratio (v w : A.Boundary) (t : ℝ) := dist (v.val.val t) (w.val.val t)/t
def asymptotic (v w : A.Boundary) := ⨆ t : ℝ, ratio v w t

lemma ratio_zero (v w : A.Boundary) {t : ℝ} (ht : t ≤ 0) : ratio v w t = 0 := by
  unfold ratio
  rw [← v.val.property t t le_rfl,← w.val.property t t le_rfl,
    A.start _ _ ht,A.start _ _ ht,dist_self,zero_div]

lemma ratio_mono (v w : A.Boundary) : Monotone (ratio v w) := by
  intro t s h
  rcases le_or_gt t 0 with ht|ht
  · rw [ratio_zero v w ht]
    rcases le_or_gt s 0 with hs|hs
    · rw [ratio_zero v w hs]
    exact div_nonneg dist_nonneg hs.le
  rw [ratio,ratio,div_le_div_iff₀ ht (ht.trans_le h)]
  linarith only [A.ray_contract v w ht.le h]

lemma ratio_bdd (v w : A.Boundary) : BddAbove (range (ratio v w)) := by
  refine ⟨2,?_⟩
  rintro _ ⟨t,rfl⟩
  rcases le_or_gt t 0 with ht|ht
  · rw [ratio_zero v w ht]; norm_num
  rw [ratio,div_le_iff₀ ht]
  linarith only [dist_triangle_left (v.val.val t) (w.val.val t) o,
    v.property t ht.le,w.property t ht.le]

theorem asymptotic_limit (v w : A.Boundary) :
    Tendsto (ratio v w) atTop (𝓝 (asymptotic v w)) :=
  tendsto_atTop_ciSup (ratio_mono v w) (ratio_bdd v w)

lemma asymptotic_separates {v w : A.Boundary} (h : asymptotic v w = 0) : v = w := by
  refine Subtype.ext (Subtype.ext (funext fun t => ?_))
  rcases le_or_gt t 0 with ht|ht
  · rw [← v.val.property t t le_rfl,← w.val.property t t le_rfl,
      A.start _ _ ht,A.start _ _ ht]
  have hh : ratio v w t ≤ asymptotic v w := le_ciSup (ratio_bdd v w) t
  rw [h,ratio,div_le_iff₀ ht,zero_mul] at hh
  exact dist_eq_zero.mp (le_antisymm hh dist_nonneg)

theorem asymptotic_preserved {F : X → Y} {e : ℝ} (hf : Rough F e)
    {v w : A.Boundary} {v' w' : B.Boundary}
    (hv : Follows F v.val v'.val) (hw : Follows F w.val w'.val) :
    asymptotic v w = asymptotic v' w' := by
  suffices h : Tendsto (fun t => ratio v w t - ratio v' w' t) atTop (𝓝 0) by
    exact sub_eq_zero.mp (tendsto_nhds_unique ((asymptotic_limit v w).sub
      (asymptotic_limit v' w')) h)
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [hv (ε/4) (by linarith),hw (ε/4) (by linarith),
    eventually_ge_atTop (4*e/ε),eventually_gt_atTop (0:ℝ)] with t h₁ h₂ h₃ ht
  rw [Real.dist_eq,sub_zero,ratio,ratio,← sub_div,abs_div,abs_of_pos ht,
    div_lt_iff₀ ht,abs_lt]
  have he := (div_le_iff₀ hε).mp h₃
  have hp := mul_pos hε ht
  constructor
  · linarith only [h₁,h₂,he,hp,hf.le (v.val.val t) (w.val.val t),
      dist_comm (v'.val.val t) (F (v.val.val t)),
      dist_triangle4 (v'.val.val t) (F (v.val.val t)) (F (w.val.val t)) (w'.val.val t)]
  · linarith only [h₁,h₂,he,hp,hf.ge (v.val.val t) (w.val.val t),
      dist_comm (w'.val.val t) (F (w.val.val t)),
      dist_triangle4 (F (v.val.val t)) (v'.val.val t) (w'.val.val t) (F (w.val.val t))]

end Bic.Rank.Radial
