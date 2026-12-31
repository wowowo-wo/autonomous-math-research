import Entropic.LowerTail

namespace Entropic.Regular
open Finset Classical
noncomputable section
variable {X : Type} [Fintype X] (G : Regular X)

theorem upper_tail (f : X × X → ℝ) (legal : G.Legal f) (hf : Law f)
    (t : ℕ) (u ε : ℝ) (he : 0 < ε) (k : ℕ) (hk : 1 ≤ k) (hs : k ≤ G.space.card)
    (hku : k = 1 ∨ k*u ≤ ε)
    (uniform : ∀ E : Finset (X × X), (∀ p ∈ E, p.2 ∈ G.N p.1) →
      E.card = k → G.tv (G.directed E t) ≤ ε) :
    G.tv (G.walk f t) ≤ G.tail f u + ε := by
  let U := 1/(G.space.card:ℝ)
  have hn := G.space_pos legal hf
  have su : ∑ _p ∈ G.space, U = 1 := by
    rw [sum_const,nsmul_eq_mul,mul_div_cancel₀ _ hn.ne']
  have sf := (G.walk_total legal t).trans hf.total
  have ht : 0 ≤ G.tail f u := by
    apply sum_nonneg
    intro p _
    split
    · exact hf.pos _
    · exact le_rfl
  rcases hku with rfl | hku
  · have cap (p) : f p ≤ 1/(↑(1:ℕ):ℝ) := by
      simpa using ((single_le_sum (fun i _ => hf.pos i) (mem_univ p)).trans_eq hf.total)
    exact (G.capped_tv 1 t ε hk hs uniform f legal hf cap).trans (le_add_of_nonneg_left ht)
  let a := 1 - G.tail f u
  have ha : a ≤ 1 := sub_le_self _ ht
  by_cases low : a ≤ ε
  · have b := sum_le_sum (s := G.space) fun p _ =>
      (abs_sub (G.walk f t p) U).trans_eq (congrArg₂ (· + ·)
        (abs_of_nonneg (G.walk_pos hf.pos t p)) (abs_of_nonneg (show 0 ≤ U by unfold U; positivity)))
    rw [sum_add_distrib,sf,su] at b
    change (∑ p ∈ G.space, |G.walk f t p - U|)/2 ≤ _
    unfold a at low
    linarith
  have ap := he.trans (lt_of_not_ge low)
  let g := fun p => if u < f p then 0 else f p/a
  have lg : G.Legal g := by
    intro x y h
    simp [g,legal x y h]
  have ag (p) : a*g p = f p - (if u < f p then f p else 0) := by
    unfold g
    split
    · simp
    · rw [mul_div_cancel₀ _ ap.ne',sub_zero]
  have hg : Law g := by
    constructor
    · intro p
      unfold g
      split
      · exact le_rfl
      · exact div_nonneg (hf.pos _) ap.le
    rw [← G.space_total lg]
    apply mul_left_cancel₀ ap.ne'
    rw [mul_sum,sum_congr rfl (fun p _ => ag p),sum_sub_distrib,G.space_total legal,hf.total,mul_one]
    rfl
  have cap (p) : g p ≤ 1/(k:ℝ) := by
    unfold g
    split
    · positivity
    rename_i h
    apply (div_le_div_iff₀ ap (Nat.cast_pos.mpr hk : (0:ℝ) < k)).mpr
    rw [mul_comm,one_mul]
    exact (mul_le_mul_of_nonneg_left (le_of_not_gt h) (Nat.cast_nonneg _)).trans
      (hku.trans (le_of_not_ge low))
  have cg := G.capped_tv k t ε hk hs uniform g lg hg cap
  have cmp (p) : a * G.walk g t p ≤ G.walk f t p := by
    have e (x) : g x ≤ a⁻¹ * f x := by
      rw [← div_eq_inv_mul,le_div_iff₀ ap,mul_comm,ag]
      apply sub_le_self
      split
      · exact hf.pos _
      · exact le_rfl
    have b := G.walk_le_scaled e t p
    rw [← div_eq_inv_mul,le_div_iff₀ ap,mul_comm] at b
    exact b
  have pt (p) : |G.walk f t p - U| ≤ G.walk f t p - a * G.walk g t p +
      a * |G.walk g t p - U| + (1-a)*U := by
    have e := mul_nonneg (sub_nonneg.mpr ha) (show 0 ≤ U by unfold U; positivity)
    apply abs_le.mpr
    constructor
    · linarith only [cmp p,mul_le_mul_of_nonneg_left (neg_le_abs (G.walk g t p - U)) ap.le]
    · linarith only [e,mul_le_mul_of_nonneg_left (le_abs_self (G.walk g t p - U)) ap.le]
  have b := sum_le_sum (s := G.space) fun p _ => pt p
  rw [sum_add_distrib,sum_add_distrib,sum_sub_distrib,← mul_sum,← mul_sum,← mul_sum,
    sf,G.walk_total lg,hg.total,su] at b
  change (∑ p ∈ G.space, |G.walk f t p - U|)/2 ≤ _
  change (∑ p ∈ G.space, |G.walk g t p - U|)/2 ≤ ε at cg
  linarith only [b,mul_le_mul_of_nonneg_left cg ap.le,
    mul_le_mul_of_nonneg_right ha he.le,show a = 1 - G.tail f u from rfl]

end
end Entropic.Regular
