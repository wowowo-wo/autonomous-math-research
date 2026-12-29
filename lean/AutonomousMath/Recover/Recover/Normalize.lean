import Recover.Optimum

/-! # Changing units without changing either budget -/
namespace Recover
open Finset
open scoped Classical
variable {X : Type} {d : Table X} {F : Finset (X × X)} {H : ℝ} {k : ℕ}

theorem Metric.div (m : Metric d) (h : 0 < H) : Metric (fun x y => d x y / H) where
  diag x := by simp [m.diag]
  symm x y := by rw [m.symm]
  pos e := div_pos (m.pos e) h
  tri x z y := by
    rw [← add_div]
    exact div_le_div_of_nonneg_right (m.tri x z y) h.le

theorem Cert.div (c : Cert d F) (h : 0 < H) : Cert (fun x y => d x y / H) F := by
  intro e m g
  have mf := m.div (inv_pos.mpr h)
  have eq := c _ mf (by
    intro q hq
    rw [g q hq,div_inv_eq_mul,div_mul_cancel₀ _ h.ne'])
  funext x y
  simp only [← eq,div_inv_eq_mul,mul_div_cancel_right₀ _ h.ne']

theorem Realized.div (r : Realized d k) (h : 0 < H) :
    Realized (fun x y => d x y / H) k := by
  obtain ⟨g,w,hw,a⟩ := r
  refine ⟨g,fun i => w i/H,fun i => div_pos (hw i) h,fun x y => ?_⟩
  obtain ⟨⟨E,t,u⟩,b⟩ := a x y
  refine ⟨⟨E,t,by simp only [u,Finset.sum_div]⟩,?_⟩
  intro B q
  rw [← Finset.sum_div]
  exact div_le_div_of_nonneg_right (b B q) h.le

end Recover
