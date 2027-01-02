import Bic.Parabola
import Bic.Ray

/-! # Two coherent radial prescriptions on the sector -/
open Set
noncomputable section
namespace Bic.Sector

theorem scale (d z : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    cost (t*d) (t*z) = t*cost d z := by
  simp only [cost,ell,abs_mul,abs_of_nonneg ht,mul_max_of_nonneg _ _ ht]
  rw [show (t*d)^2/4+(t*z)^2 = t^2*(d^2/4+z^2) by ring,
    Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq ht]

theorem linear (r x s y : ℝ) :
    SqConvex (fun u v => cost (u*r-v*s) (u*x-v*y)) := by
  intro a _ b _ e _ f _ t ht
  have eq (r s : ℝ) : mix a b t*r - mix e f t*s =
      (1-t)*(a*r-e*s) + t*(b*r-f*s) := by unfold mix; ring
  dsimp only
  rw [eq,eq]
  apply (cost_tri _ _ _ _).trans
  rw [scale _ _ ht.1,scale _ _ (sub_nonneg.mpr ht.2)]
  exact le_rfl

theorem quadratic (a b r s : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hr : 0 ≤ r) (hs : 0 ≤ s)
    (ha' : 100*(a*r) ≤ 1) (hb' : 100*(b*s) ≤ 1) :
    SqConvex (fun u v => cost (u*r-v*s) (a*(u*r)^2-b*(v*s)^2)) := by
  apply sqConvex_of_centered_above _ (show SqConvex (fun u v => |u*r-v*s|) from ?_)
  · exact fun _ _ _ _ => le_max_left _ _
  · intro u hu v hv h
    exact centered a b r s ha hb hr hs ha' hb' u v hu hv h
  · unfold SqContinuousOn cost ell
    exact Continuous.continuousOn (by fun_prop)
  · have e (d : ℝ) : cost d 0 = |d| := cost_dominated (by simp)
    simpa only [mul_zero,sub_zero,e] using linear r 0 s 0

variable {X : Type*} [MetricSpace X] {i : Sector → X}

def Model (i : Sector → X) : Prop := ∀ a b, dist (i a) (i b) = gauge a b

theorem Model.joint (hi : Model i) (e : Bool) (p q : Sector) :
    Joint (i ∘ shrink e p) (i ∘ shrink e q) := by
  intro x hx y hy u hu v hv t ht
  have hxy := mix_mem hx hy ht
  have huv := mix_mem hu hv ht
  simp only [Function.comp_apply,hi _ _,gauge,shrink,hx,hy,hu,hv,hxy,huv,↓reduceDIte]
  cases e
  · exact linear p.r p.x q.r q.x x hx y hy u hu v hv t ht
  · obtain ⟨a,ha,ha',ea⟩ := coeff p
    obtain ⟨b,hb,hb',eb⟩ := coeff q
    have ep (z : ℝ) : a*(z*p.r)^2 = z^2*p.x := by rw [← ea]; ring
    have eq (z : ℝ) : b*(z*q.r)^2 = z^2*q.x := by rw [← eb]; ring
    simpa only [ep,eq,ite_true] using quadratic a b p.r q.r ha hb p.radial q.radial ha' hb'
      x hx y hy u hu v hv t ht

theorem shrink_one (e : Bool) (p : Sector) : shrink e p 1 = p := by
  cases e <;> simp [shrink,oneI]
theorem Model.start (hi : Model i) (e : Bool) (p : Sector) : i (shrink e p 0) = i o := by
  apply dist_eq_zero.mp
  simp [hi _ _,gauge_o,shrink,zeroI]

end Bic.Sector
