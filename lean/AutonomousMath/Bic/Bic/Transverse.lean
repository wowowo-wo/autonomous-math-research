import Bic.Sector
import Bic.Ray

/-! # Improved transverse estimate for extremal profiles -/
noncomputable section
namespace Bic.Sector

theorem curved_decrease {d x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y)
    (h : |d| < cost d (x-y)) :
    cost d (x-y) + x/2 ≤ cost d (0-y) := by
  have he : |d| < ell d (x-y) := lt_of_not_ge (fun he => h.not_ge (max_le le_rfl he))
  have hn := ell_nonneg d (x-y)
  have hu := ell_sq d (x-y)
  have hd : d^2 < (ell d (x-y))^2 := by nlinarith [abs_nonneg d,sq_abs d]
  have hy : ell d (x-y) ≤ 2*(y-x) := by nlinarith
  rw [cost,max_eq_right he.le]
  refine le_trans ?_ (le_max_right _ _)
  apply (sq_le_sq₀ (by positivity) (ell_nonneg d (0-y))).mp
  rw [ell_sq d (0-y)]
  nlinarith [mul_le_mul_of_nonneg_right hy hx]

theorem cost_diff (d z : ℝ) : cost d z ≤ max |d| (|d|/2 + |z|) := by
  refine max_le_max le_rfl (ell_le (by positivity) ?_)
  nlinarith [sq_abs d,sq_abs z,mul_nonneg (abs_nonneg d) (abs_nonneg z)]

variable {X : Type*} [MetricSpace X] {i : Sector → X}

theorem transverse (hi : ∀ p q, dist (i p) (i q) = gauge p q)
    (h : Hyper X) (ht : Tight i) {z : X} {R : ℝ} (hR : 0 ≤ R) (hz : dist z (i o) = R) :
    100 * dist z (i (axis R hR)) ≤ R := by
  have hc : ∀ u : Sector, |R-u.r| ≤ dist z (i u) := by
    intro u
    have he := abs_dist_sub_le z (i u) (i o)
    rwa [hz,hi,gauge_o] at he
  suffices dist z (i (axis R hR)) ≤ R/100 by linarith
  apply ht.test h _ _ (by positivity)
  intro u
  rw [hi]
  change cost (R-u.r) (0-u.x) ≤ _
  apply (cost_diff _ _).trans
  rw [zero_sub,abs_neg,abs_of_nonneg u.pos]
  have := hc u
  exact max_le (by linarith) (by linarith [u.thin,neg_le_abs (R-u.r),abs_nonneg (R-u.r)])


theorem improve_axis (hi : ∀ p q, dist (i p) (i q) = gauge p q)
    (h : Hyper X) (ht : Tight i) {z : X} {R : ℝ} (hR : 0 ≤ R) (hz : dist z (i o) = R)
    (p : Sector) (hp : p.r = R) :
    dist z (i p) ≤ max p.x (dist z (i (axis R hR))-p.x/2) := by
  apply ht.test h _ _ (p.pos.trans (le_max_left _ _))
  intro u
  have hu := abs_dist_sub_le z (i u) (i o)
  rw [hz,hi,gauge_o] at hu
  rw [hi,gauge,hp]
  rcases le_total p.x u.x with hxy|hxy
  · rcases le_or_gt (cost (R-u.r) (p.x-u.x)) |R-u.r| with hv|hv
    · linarith [p.pos, le_max_left p.x (dist z (i (axis R hR))-p.x/2)]
    · have e := dist_triangle_left (i (axis R hR)) (i u) z
      rw [hi] at e
      change cost (R-u.r) (0-u.x) ≤ _ at e
      linarith only [e,curved_decrease p.pos hxy hv,
        le_max_right p.x (dist z (i (axis R hR))-p.x/2)]
  · have e := cost_le (R-u.r) (p.x-u.x)
    rw [abs_of_nonneg (sub_nonneg.mpr hxy)] at e
    linarith [u.pos,le_max_left p.x (dist z (i (axis R hR))-p.x/2)]
end Bic.Sector
