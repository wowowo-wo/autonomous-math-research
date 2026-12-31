import Entropic.EdgeLoss

namespace Entropic.Regular
open Finset Classical
noncomputable section
variable {X : Type} [Fintype X] (G : Regular X)

private theorem average_lower (a b : X → ℝ) :
    (G.d:ℝ)*(ip a a - ip (G.kernel.act a) (G.kernel.act a)) ≤
      ∑ x, ∑ y ∈ G.N x, (a y - b x)^2 := by
  have eq : (G.d:ℝ)*ip a a = ∑ x, ∑ y ∈ G.N x, a y ^ 2 := by
    rw [G.reverse_sum (fun x _ => a x ^ 2)]
    simp only [ip,sum_const,nsmul_eq_mul,G.card,mul_sum,sq]
  rw [mul_sub,eq,ip,mul_sum,← sum_sub_distrib]
  refine sum_le_sum fun x _ => ?_
  simp only [sub_sq,sum_add_distrib,sum_sub_distrib,← sum_mul,← mul_sum,
    sum_const,nsmul_eq_mul,G.card]
  rw [← G.act a x]
  linarith only [mul_nonneg G.dp.le (sq_nonneg (G.kernel.act a x - b x))]

private theorem average_upper {f : X × X → ℝ} (legal : G.Legal f) :
    (∑ x, ∑ y ∈ G.N x, (G.bar f y - G.bar (G.move f) x)^2) ≤
      2*G.residual f + 2*G.residual (G.move f) := by
  unfold residual
  rw [← G.reverse_sum (fun x y => (G.bar f y - G.bar (G.move f) x)^2),
      G.reverse_sum (fun x y => (G.move f (x,y) - G.bar (G.move f) y)^2)]
  simp only [mul_sum,← sum_add_distrib]
  refine sum_le_sum fun x _ => sum_le_sum fun y hy => ?_
  have h := congrArg (fun t : ℝ => t^2) (G.move_center legal x y hy)
  simp only [mul_pow,neg_sq] at h
  have hq : (1:ℝ) ≤ G.q^2 := by nlinarith [G.q_two]
  linarith only [h,mul_le_mul_of_nonneg_right hq (sq_nonneg (G.move f (x,y) - G.bar f x)),
    sq_nonneg (G.bar f x + G.bar (G.move f) y - 2*G.move f (x,y))]

theorem two_step (γ : ℝ) (hγ : 0 < γ) (hu : γ ≤ 1)
    (gap : ∀ a : X → ℝ, mass a = 0 →
      ip (G.kernel.act a) (G.kernel.act a) ≤ (1-γ)*ip a a)
    (f : X × X → ℝ) (legal : G.Legal f) (hf : mass f = 0) :
    ip (G.move (G.move f)) (G.move (G.move f)) ≤ (1-γ/8)*ip f f := by
  have h0 : mass (G.bar f) = 0 := by
    unfold mass bar
    simp only [div_eq_mul_inv,← sum_mul]
    change mass (head f) * _ = _
    rw [head_mass,hf,zero_mul]
  have h := (G.average_lower (G.bar f) (G.bar (G.move f))).trans (G.average_upper legal)
  have g := mul_le_mul_of_nonneg_left (gap _ h0) G.dp.le
  have hs := congrArg (fun t => γ*t) (G.split_norm legal)
  have hu' := mul_le_mul_of_nonneg_right hu (G.residual_nn f)
  have hn := G.residual_nn (G.move f)
  have hp := mul_nonneg hγ.le (G.residual_nn f)
  linarith only [h,g,hs,hu',hn,hp,G.loss legal,G.loss (G.move_legal f),G.residual_nn f]

end
end Entropic.Regular
