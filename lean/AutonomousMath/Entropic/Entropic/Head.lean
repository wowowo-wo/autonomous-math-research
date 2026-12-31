import Entropic.Directed
namespace Entropic.Regular
open Real Finset Classical
noncomputable section
variable {X : Type} [Fintype X]

theorem entropy_head {f : X × X → ℝ} (hl : Law f) : entropy (head f) ≤ entropy f := by
  unfold entropy ip
  simp only [neg_le_neg_iff,Function.comp_apply]
  rw [Fintype.sum_prod_type,sum_comm]
  refine sum_le_sum fun y _ => ?_
  rw [show head f y * log (head f y) = ∑ x, f (x,y)*log (head f y) by rw [← sum_mul]; rfl]
  refine sum_le_sum fun x _ => ?_
  rcases (hl.pos (x,y)).eq_or_lt with e|e
  · simp [← e]
  exact mul_le_mul_of_nonneg_left (log_le_log e (single_le_sum (f := fun t => f (t,y))
    (fun _ _ => hl.pos _) (mem_univ x))) e.le

private theorem point {a b N : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hn : 0 < N)
    (h : a ≤ 2*b) :
    a * log a + a * log N ≤ a*log 2 + 2*(b*log b + b*log N + 1/N) := by
  have low : 0 ≤ b*log b + b*log N + 1/N := by
    rcases hb.eq_or_lt with e|e
    · rw [← e]; simp [hn.le]
    have t := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (inv_pos.mpr (mul_pos e hn))) e.le
    rw [log_inv,log_mul e.ne' hn.ne',mul_sub,mul_inv_rev,← mul_assoc,mul_comm b N⁻¹,
      mul_assoc,mul_inv_cancel₀ e.ne',mul_one] at t
    rw [one_div]
    linarith
  rcases ha.eq_or_lt with e|e
  · rw [← e]; linarith
  have t := log_le_log e h
  rw [log_mul (by norm_num) (by linarith : b ≠ 0)] at t
  have u := mul_le_mul_of_nonneg_left t e.le
  rcases le_total 0 (log b + log N) with g|g
  · linarith [mul_le_mul_of_nonneg_right h g,one_div_pos.mpr hn]
  linarith [mul_nonpos_of_nonneg_of_nonpos e.le g]

theorem entropy_dom {f g : X → ℝ} (hf : Law f) (hg : Law g) (h : ∀ x, f x ≤ 2*g x)
    (hn : 0 < (Fintype.card X : ℝ)) :
    log (Fintype.card X) - entropy f ≤ log 2 + 2*(log (Fintype.card X) - entropy g + 1) := by
  have ht := sum_le_sum (s := univ) fun x _ => point (hf.pos x) (hg.pos x) hn (h x)
  have sf : ∑ x, f x = 1 := hf.total
  have sg : ∑ x, g x = 1 := hg.total
  simp only [sum_add_distrib,← mul_sum,← sum_mul,sf,sg,sum_const,nsmul_eq_mul,
    card_univ,mul_div_cancel₀ _ hn.ne'] at ht
  simp only [entropy,ip,Function.comp_apply]
  linarith only [ht]

variable (G : Regular X) (E : Finset (X × X))

def directed : ℕ → X × X → ℝ
  | 0 => fun p => if p ∈ E then 1/E.card else 0
  | i+1 => G.move (directed i)

variable (hne : E.Nonempty) (valid : ∀ p ∈ E, p.2 ∈ G.N p.1)

include valid in
theorem legal (i : ℕ) : G.Legal (G.directed E i) := by
  cases i
  · intro x y hn
    exact ite_eq_right (show (x,y) ∉ E from fun h => hn (valid _ h))
  exact G.move_legal _

include hne valid in
theorem directed_law (i : ℕ) : Law (G.directed E i) := by
  induction i with
  | zero =>
    constructor
    · intro x; simp only [directed]; split <;> positivity
    have hp : (E.card:ℝ) ≠ 0 := by exact_mod_cast (card_pos.mpr hne).ne'
    simp [directed,mass,hp]
  | succ i ih => exact G.move_law (G.legal E valid i) ih

include hne valid in
theorem directed_mono : Monotone fun i => entropy (G.directed E i) :=
  monotone_nat_of_le_succ fun i => G.move_entropy (G.legal E valid i) (G.directed_law E hne valid i)

end
end Entropic.Regular
