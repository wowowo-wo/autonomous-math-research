import Bic.Endpoint

/-! # Stopped paths issued from a fixed point -/
noncomputable section
open Set
namespace Bic.Rank

/-- Only the segments from o are needed. The data are weaker than
a consistent convex geodesic bicombing. Times ≤ 0 mean the initial point. -/
structure Radial (X : Type*) [MetricSpace X] (o : X) where
  path : X → ℝ → X
  start : ∀ x t, t ≤ 0 → path x t = o
  stop : ∀ x t, dist o x ≤ t → path x t = x
  test : ∀ x, TestPath (path x) (dist o x)
  nested : ∀ x t s, t ≤ s → path (path x s) t = path x t
  contract : ∀ x y R t, dist o x = R → dist o y = R → 0 ≤ t → t ≤ R →
    R * dist (path x t) (path y t) ≤ t * dist x y

namespace Radial

variable {X : Type*} [MetricSpace X] {o : X}
variable (A : Radial X o)

@[simp] lemma zero (x : X) : A.path x 0 = o := A.start x 0 le_rfl
@[simp] lemma last (x : X) : A.path x (dist o x) = x := A.stop x _ le_rfl

lemma position (x : X) {t : ℝ} (ht : 0 ≤ t) (hr : t ≤ dist o x) :
    dist o (A.path x t) = t ∧ dist (A.path x t) x = dist o x - t := by
  have hs := (A.test x).speed 0 ⟨le_rfl,dist_nonneg⟩ t ⟨ht,hr⟩
  have he := (A.test x).speed t ⟨ht,hr⟩ (dist o x) ⟨dist_nonneg,le_rfl⟩
  rw [A.zero,zero_sub,abs_neg,abs_of_nonneg ht] at hs
  rw [A.last,abs_of_nonpos (sub_nonpos.mpr hr)] at he
  have h := dist_triangle o (A.path x t) x
  constructor <;> linarith

lemma radius (x : X) {t : ℝ} (ht : 0 ≤ t) :
    dist o (A.path x t) = min t (dist o x) := by
  rcases le_total t (dist o x) with hr|hr
  · rw [min_eq_left hr]; exact (A.position x ht hr).1
  · rw [min_eq_right hr,A.stop x t hr]

lemma segment (x : X) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ dist o x) :
    dist (A.path x s) (A.path x t) = t-s := by
  have h := (A.test x).speed s ⟨hs,hst.trans ht⟩ t ⟨hs.trans hst,ht⟩
  rw [abs_of_nonpos (sub_nonpos.mpr hst)] at h
  linarith only [h,dist_triangle o (A.path x s) (A.path x t),
    (A.position x hs (hst.trans ht)).1,(A.position x (hs.trans hst) ht).1]

private lemma ordered (x y : X) {t : ℝ} (ht : 0 ≤ t) (hr : t ≤ dist o y)
    (hxy : dist o y ≤ dist o x) :
    dist o y * dist (A.path x t) (A.path y t) ≤ 2*t*dist x y := by
  obtain ⟨h₁,h₂⟩ := A.position x dist_nonneg hxy
  have h := A.contract _ y _ _ h₁ rfl ht hr
  rw [A.nested _ _ _ hr] at h
  have hh : dist (A.path x (dist o y)) y ≤ 2*dist x y := by
    linarith only [h₂,dist_triangle (A.path x (dist o y)) x y,dist_triangle_right o x y]
  linarith only [h,mul_le_mul_of_nonneg_left hh ht]

lemma radial_bound (x y : X) {R t : ℝ} (ht : 0 ≤ t) (hr : t ≤ R)
    (hx : R ≤ dist o x) (hy : R ≤ dist o y) :
    R * dist (A.path x t) (A.path y t) ≤ 2*t*dist x y := by
  rcases le_total (dist o y) (dist o x) with h|h
  · exact (mul_le_mul_of_nonneg_right hy dist_nonneg).trans (A.ordered x y ht (hr.trans hy) h)
  rw [dist_comm x y,dist_comm (A.path x t)]
  exact (mul_le_mul_of_nonneg_right hx dist_nonneg).trans (A.ordered y x ht (hr.trans hx) h)

private lemma late (x y : X) {t : ℝ} (ht : 0 ≤ t) (hy : dist o y ≤ t) :
    dist (A.path x t) (A.path y t) ≤ 2 * dist x y := by
  rw [A.stop y _ hy]
  rcases le_total (dist o x) t with hx|hx
  · rw [A.stop x _ hx]; linarith [dist_nonneg (x := x) (y := y)]
  linarith only [(A.position x ht hx).2,dist_triangle (A.path x t) x y,
    dist_triangle_right o x y,hy]

theorem projection (t : ℝ) (x y : X) :
    dist (A.path x t) (A.path y t) ≤ 2 * dist x y := by
  rcases le_or_gt t 0 with ht|ht
  · rw [A.start _ _ ht,A.start _ _ ht,dist_self]; positivity
  rcases le_or_gt (dist o y) t with hy|hy
  · exact A.late x y ht.le hy
  rcases le_or_gt (dist o x) t with hx|hx
  · rw [dist_comm x y,dist_comm (A.path x t)]; exact A.late y x ht.le hx
  apply le_of_mul_le_mul_left _ ht
  linarith only [A.radial_bound x y ht.le le_rfl hx.le hy.le]

theorem uniform_projection (t : ℝ) : UniformContinuous (fun x => A.path x t) := by
  apply LipschitzWith.uniformContinuous (K := 2)
  apply LipschitzWith.of_dist_le_mul
  intro x y
  simpa using A.projection t x y

end Radial
end Bic.Rank
