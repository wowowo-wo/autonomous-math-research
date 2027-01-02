import Bic.Local
import Mathlib.Analysis.Real.Sqrt

/-! # A sector in a normed plane -/
noncomputable section
namespace Bic

structure Sector where
  r : ℝ
  x : ℝ
  pos : 0 ≤ x
  thin : 100 * x ≤ r

namespace Sector
open Set
open scoped Classical
theorem radial (p : Sector) : 0 ≤ p.r := by linarith [p.thin,p.pos]
def o : Sector := ⟨0,0,le_rfl,by norm_num⟩
def axis (r : ℝ) (h : 0 ≤ r) : Sector := ⟨r,0,le_rfl,by linarith⟩
def ell (d z : ℝ) := Real.sqrt (d^2/4+z^2)
def cost (d z : ℝ) := max |d| (ell d z)
def gauge (p q : Sector) := cost (p.r - q.r) (p.x - q.x)
def shrink (quad : Bool) (p : Sector) (t : ℝ) : Sector :=
  if h : t ∈ I then
    ⟨t*p.r,if quad then t^2*p.x else t*p.x,by
      have := h.1
      have := p.pos
      split <;> positivity,by
      have a := mul_le_mul_of_nonneg_left p.thin h.1
      split
      · have := mul_le_mul_of_nonneg_right (show t^2 ≤ t by nlinarith [h.1,h.2]) p.pos
        linarith
      · linarith⟩
  else o

variable {d z r s : ℝ}
theorem ell_nonneg (d z : ℝ) : 0 ≤ ell d z := Real.sqrt_nonneg _
theorem ell_sq (d z : ℝ) : (ell d z)^2 = d^2/4+z^2 := Real.sq_sqrt (by positivity)
theorem ell_bound (d z : ℝ) : |z| ≤ ell d z := by
  nlinarith [ell_nonneg d z,ell_sq d z,sq_abs z,sq_nonneg d]
theorem ell_le (h : 0 ≤ r) (he : d^2/4+z^2 ≤ r^2) : ell d z ≤ r :=
  (sq_le_sq₀ (ell_nonneg d z) h).mp ((ell_sq d z).trans_le he)

theorem cost_le (d z : ℝ) : cost d z ≤ |d| + |z| :=
  max_le (by simp) (ell_le (by positivity) (by
    nlinarith [sq_abs d,sq_abs z,mul_nonneg (abs_nonneg d) (abs_nonneg z),sq_nonneg d]))

theorem cost_dominated (h : 2*|z| ≤ |d|) : cost d z = |d| := by
  refine max_eq_left (ell_le (abs_nonneg d) ?_)
  nlinarith [sq_abs d,sq_abs z,sq_nonneg z,abs_nonneg z]

theorem cost_neg (d z : ℝ) : cost (-d) (-z) = cost d z := by simp [cost,ell]
theorem cost_zero : cost 0 0 = 0 := by norm_num [cost,ell]

theorem cost_tri (d z D Z : ℝ) : cost (d+D) (z+Z) ≤ cost d z + cost D Z := by
  refine max_le ((abs_add_le _ _).trans (add_le_add (le_max_left _ _) (le_max_left _ _))) ?_
  refine le_trans ?_ (add_le_add (le_max_right _ _) (le_max_right _ _))
  have a := ell_nonneg d z
  have b := ell_nonneg D Z
  have c : d*D/4+z*Z ≤ ell d z * ell D Z := by
    have m : (ell d z * ell D Z)^2 = (d^2/4+z^2)*(D^2/4+Z^2) := by
      rw [mul_pow,ell_sq,ell_sq]
    nlinarith [sq_nonneg (d*Z-z*D),mul_nonneg a b]
  exact ell_le (add_nonneg a b) (by nlinarith [ell_sq d z,ell_sq D Z])

theorem gauge_self (p : Sector) : gauge p p = 0 := by simp [gauge,cost_zero]
theorem gauge_comm (p q : Sector) : gauge p q = gauge q p := by
  simpa only [neg_sub,gauge] using (cost_neg (p.r-q.r) (p.x-q.x)).symm

theorem gauge_tri (p q z : Sector) : gauge p z ≤ gauge p q + gauge q z := by
  simpa only [gauge,sub_add_sub_cancel] using cost_tri (p.r-q.r) (p.x-q.x) (q.r-z.r) (q.x-z.x)

theorem gauge_o (p : Sector) : gauge p o = p.r := by
  simp only [gauge,o,sub_zero]
  rw [cost_dominated,abs_of_nonneg p.radial]
  rw [abs_of_nonneg p.pos,abs_of_nonneg p.radial]
  linarith [p.thin,p.pos]
end Sector
end Bic
