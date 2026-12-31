import Entropic.Directed

namespace Entropic.Regular
open Finset Classical
noncomputable section
variable {X : Type} [Fintype X] (G : Regular X)

def bar (f : X × X → ℝ) (x : X) := head f x / G.d
def residual (f : X × X → ℝ) :=
  ∑ x, ∑ y ∈ G.N x, (f (y,x) - G.bar f x)^2

theorem residual_nn (f : X × X → ℝ) : 0 ≤ G.residual f :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _

theorem reverse_sum (F : X → X → ℝ) :
    ∑ x, ∑ y ∈ G.N x, F y x = ∑ x, ∑ y ∈ G.N x, F x y := by
  simp only [N,sum_filter]
  rw [sum_comm]
  exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by rw [G.sym]

theorem rows_sq {f : X × X → ℝ} (legal : G.Legal f) :
    ip f f = ∑ x, ∑ y ∈ G.N x, f (x,y)^2 := by
  rw [ip,Fintype.sum_prod_type]
  simp only [sq]
  refine sum_congr rfl fun x _ => ?_
  symm
  exact sum_subset (subset_univ _) fun y _ hy => by simp [legal x y hy]

theorem bar_eq (f : X × X → ℝ) (x : X) : (G.d:ℝ)*G.bar f x = head f x :=
  mul_div_cancel₀ _ G.dp.ne'

theorem variance (a : X → ℝ) (b : ℝ) (x : X)
    (ha : (∑ y ∈ G.N x, a y) = (G.d:ℝ)*b) :
    ∑ y ∈ G.N x, a y ^ 2 =
      (G.d:ℝ)*(b*b) + ∑ y ∈ G.N x, (a y - b)^2 := by
  simp only [sub_sq,sum_add_distrib,sum_sub_distrib,← sum_mul,← mul_sum,
    ha,sum_const,nsmul_eq_mul,G.card]
  ring

theorem split_norm {f : X × X → ℝ} (legal : G.Legal f) :
    ip f f = (G.d:ℝ)*ip (G.bar f) (G.bar f) + G.residual f := by
  rw [G.rows_sq legal,← G.reverse_sum (fun x y => f (x,y)^2)]
  unfold ip residual
  rw [mul_sum,← sum_add_distrib]
  exact sum_congr rfl fun x _ => G.variance (fun y => f (y,x)) _ x
    ((G.head_neigh legal x).symm.trans (G.bar_eq f x).symm)

theorem move_center {f : X × X → ℝ} (legal : G.Legal f) (x y : X) (hy : y ∈ G.N x) :
    G.q * (G.move f (x,y) - G.bar f x) = -(f (y,x) - G.bar f x) := by
  have h : G.q * G.move f (x,y) = head f x - f (y,x) := by
    simp only [move,ite_eq_left hy,mul_div_cancel₀ _ G.qp.ne',G.head_neigh legal]
    exact eq_sub_of_add_eq (sum_erase_add _ _ hy)
  rw [mul_sub,h,q]
  linarith only [G.bar_eq f x]

theorem move_row {f : X × X → ℝ} (legal : G.Legal f) (x : X) :
    ∑ y ∈ G.N x, G.move f (x,y) = (G.d:ℝ)*G.bar f x := by
  have h := sum_congr (s₁ := G.N x) rfl (fun y hy => G.move_center legal x y hy)
  rw [← mul_sum,sum_sub_distrib,sum_neg_distrib,sum_sub_distrib,sum_const,nsmul_eq_mul,
    G.card,← G.head_neigh legal,G.bar_eq,sub_self,neg_zero] at h
  rw [G.bar_eq]
  exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left G.qp.ne')

theorem move_variance {f : X × X → ℝ} (legal : G.Legal f) :
    G.q^2 * (∑ x, ∑ y ∈ G.N x, (G.move f (x,y) - G.bar f x)^2) = G.residual f := by
  unfold residual
  simp only [mul_sum]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y hy => ?_
  rw [← mul_pow,G.move_center legal x y hy,neg_sq]

theorem loss {f : X × X → ℝ} (legal : G.Legal f) :
    3 * G.residual f ≤ 4*(ip f f - ip (G.move f) (G.move f)) := by
  have h : ip (G.move f) (G.move f) = (G.d:ℝ)*ip (G.bar f) (G.bar f) +
      ∑ x, ∑ y ∈ G.N x, (G.move f (x,y) - G.bar f x)^2 := by
    rw [G.rows_sq (G.move_legal f),ip,mul_sum,← sum_add_distrib]
    exact sum_congr rfl fun x _ => G.variance (fun y => G.move f (x,y)) _ x (G.move_row legal x)
  have hv := G.move_variance legal
  have hn : 0 ≤ ∑ x, ∑ y ∈ G.N x, (G.move f (x,y) - G.bar f x)^2 :=
    sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
  have hq : (4:ℝ) ≤ G.q^2 := by nlinarith [G.q_two]
  linarith only [h,hv,G.split_norm legal,mul_le_mul_of_nonneg_right hq hn]

end
end Entropic.Regular
