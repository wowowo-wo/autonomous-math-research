import Entropic.Kernel

namespace Entropic
open Real Finset Classical
noncomputable section
variable {X : Type} [Fintype X]

private theorem tail_point (N M a : ℝ) (hn : 0 < N) (ha : 0 ≤ a) :
    M * (a - (if a ≤ exp M / N then a else 0)) ≤
      a*log a + log N*a + 1/N := by
  rcases ha.eq_or_lt with e|e
  · rw [← e,ite_eq_left (div_nonneg (exp_pos M).le hn.le)]
    simpa using (one_div_pos.mpr hn).le
  split
  · have t := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (inv_pos.mpr (mul_pos e hn))) e.le
    rw [log_inv,log_mul e.ne' hn.ne',mul_sub,mul_inv_rev,← mul_assoc,mul_comm a N⁻¹,
      mul_assoc,mul_inv_cancel₀ e.ne',mul_one] at t
    rw [one_div]
    linarith
  rename_i h
  have k := log_le_log (exp_pos M) ((div_lt_iff₀ hn).mp (lt_of_not_ge h)).le
  rw [log_exp,log_mul e.ne' hn.ne'] at k
  linarith [mul_le_mul_of_nonneg_right k e.le,one_div_pos.mpr hn]

private theorem tail_control (S : Finset X) (hs : S.Nonempty) (f : X → ℝ) (hf : Law f)
    (supp : ∀ x ∉ S, f x = 0) (M D : ℝ) (hm : 0 < M)
    (hd : log S.card - entropy f ≤ D) :
    let h := fun x => if f x ≤ exp M / S.card then f x else 0
    1 - mass h ≤ (D+1)/M := by
  intro h
  have hn : 0 < (S.card:ℝ) := Nat.cast_pos.mpr (card_pos.mpr hs)
  have t := sum_le_sum (s := S) fun x _ => tail_point S.card M (f x) hn (hf.pos x)
  have sf : ∑ x ∈ S, f x = 1 :=
    (sum_subset (subset_univ _) (fun x _ hx => supp x hx)).trans hf.total
  have sh : ∑ x ∈ S, h x = mass h := by
    apply sum_subset (subset_univ _)
    intro x _ hx
    simp [h,supp x hx]
  have se : ∑ x ∈ S, f x * log (f x) = -entropy f := by
    rw [entropy,neg_neg]
    apply sum_subset (subset_univ _)
    intro x _ hx
    simp [supp x hx]
  rw [← mul_sum,sum_sub_distrib,sum_add_distrib,sum_add_distrib,← mul_sum,
    sf,se,sum_const,nsmul_eq_mul,mul_div_cancel₀ _ hn.ne'] at t
  change M * (1 - ∑ x ∈ S, h x) ≤ _ at t
  rw [sh] at t
  rw [le_div_iff₀ hm]
  linarith

theorem truncate_tv (S : Finset X) (hs : S.Nonempty) (f g : X → ℝ) (hf : Law f)
    (hg : Law g) (sf : ∀ x ∉ S, f x = 0) (sg : ∀ x ∉ S, g x = 0)
    (W : (X → ℝ) → X → ℝ) (L M D : ℝ) (hl : 0 ≤ L) (hm : 0 < M)
    (hd : log S.card - entropy f ≤ D)
    (contract : ∀ h : X → ℝ, (∀ x, 0 ≤ h x ∧ h x ≤ f x) →
      (∀ x ∈ S, W h x ≤ g x) ∧ (∑ x ∈ S, W h x) = mass h ∧
      (∑ x ∈ S, (W h x - mass h / S.card)^2) ≤ L^2 * ∑ x ∈ S, h x ^ 2) :
    (∑ x ∈ S, |g x - 1/S.card|)/2 ≤ (D+1)/M + L*exp (M/2)/2 := by
  let N : ℝ := S.card
  have hn : 0 < N := Nat.cast_pos.mpr (card_pos.mpr hs)
  let h := fun x => if f x ≤ exp M / S.card then f x else 0
  have hh (x) : 0 ≤ h x ∧ h x ≤ f x := by
    unfold h
    split <;> simp [hf.pos x]
  obtain ⟨le,tot,cs⟩ := contract h hh
  have sg' : ∑ x ∈ S, g x = 1 :=
    (sum_subset (subset_univ _) (fun x _ hx => sg x hx)).trans hg.total
  have h1 : mass h ≤ 1 := by rw [← tot,← sg']; exact sum_le_sum le
  have light : (∑ x ∈ S, h x ^ 2) ≤ exp M / N := by
    calc
      _ ≤ ∑ x ∈ S, (exp M/N)*f x := by
        refine sum_le_sum fun x _ => ?_
        rw [sq]
        have hu : h x ≤ exp M/N := by
          unfold h
          split
          · assumption
          exact div_nonneg (exp_pos M).le hn.le
        exact mul_le_mul hu (hh x).2 (hh x).1 (div_nonneg (exp_pos M).le hn.le)
      _ = _ := by
        rw [← mul_sum, sum_subset (subset_univ _) (fun x _ hx => sf x hx)]
        change _ * mass f = _
        rw [hf.total,mul_one]
  let dev := fun x => |W h x - mass h/N|
  have l1 : ∑ x ∈ S, dev x ≤ L * exp (M/2) := by
    apply le_of_sq_le_sq _ (by positivity)
    have c := sum_mul_sq_le_sq_mul_sq S (fun _ => (1:ℝ)) dev
    simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one,dev,sq_abs] at c
    apply c.trans
    apply le_trans (mul_le_mul_of_nonneg_left
      (cs.trans (mul_le_mul_of_nonneg_left light (sq_nonneg L))) hn.le)
    rw [mul_left_comm N,mul_div_cancel₀ _ hn.ne',mul_pow,← exp_nat_mul]
    norm_num
    exact le_of_eq (by congr 2; ring)
  have per (x) (hx : x ∈ S) :
      |g x - 1/N| ≤ dev x + (g x - W h x) + (1-mass h)/N := by
    have a := abs_le.mp (le_refl (dev x))
    have b := div_nonneg (sub_nonneg.mpr h1) hn.le
    rw [sub_div] at b ⊢
    exact abs_le.mpr ⟨by linarith [le x hx],by linarith [le x hx]⟩
  have t := sum_le_sum per
  rw [sum_add_distrib,sum_add_distrib,sum_sub_distrib,sg',tot,sum_const,nsmul_eq_mul,
    mul_div_cancel₀ _ hn.ne'] at t
  have tail : 1 - mass h ≤ (D+1)/M := tail_control S hs f hf sf M D hm hd
  change (∑ x ∈ S, |g x - 1/N|)/2 ≤ _
  linarith only [t,l1,tail]

end
end Entropic
