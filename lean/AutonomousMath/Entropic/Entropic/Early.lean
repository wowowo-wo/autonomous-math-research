import Entropic.LowerTail

namespace Entropic.Regular
open Finset Classical
noncomputable section
variable {X : Type} [Fintype X] (G : Regular X)

theorem early (f : X × X → ℝ) (legal : G.Legal f) (hf : Law f)
    (t : ℕ) (u ε : ℝ) (hp : 0 ≤ u) (small : G.space.card*u ≤ ε) :
    G.tv (G.walk f t) ≤ G.tail f u + ε := by
  have pt (p) : f p ≤ (if u < f p then f p else 0) + u := by
    split
    · exact le_add_of_nonneg_right hp
    · rename_i h
      rw [zero_add]
      exact le_of_not_gt h
  have h := sum_le_sum (s := G.space) fun p _ => pt p
  rw [G.space_total legal,hf.total,sum_add_distrib,sum_const,nsmul_eq_mul] at h
  refine le_trans ?_ (h.trans (add_le_add_right small _))
  let U := 1/(G.space.card:ℝ)
  have hn := G.space_pos legal hf
  have su : ∑ _p ∈ G.space, U = 1 := by
    rw [sum_const,nsmul_eq_mul,mul_div_cancel₀ _ hn.ne']
  have b := sum_le_sum (s := G.space) fun p _ =>
    (abs_sub (G.walk f t p) U).trans_eq (congrArg₂ (· + ·)
      (abs_of_nonneg (G.walk_pos hf.pos t p)) (abs_of_nonneg (show 0 ≤ U by unfold U; positivity)))
  rw [sum_add_distrib,G.walk_total legal t,hf.total,su] at b
  change (∑ p ∈ G.space, |G.walk f t p - U|)/2 ≤ 1
  linarith only [b]

end
end Entropic.Regular
