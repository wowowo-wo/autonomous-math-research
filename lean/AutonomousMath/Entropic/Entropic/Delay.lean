import Entropic.AllKL
namespace Entropic
open Real
noncomputable section

def lag (C D γ : ℝ) := 16*(D+C+2)/γ

theorem delay (C D γ : ℝ) (hc : 0 < C) (hd : 0 ≤ D) (hg : 0 < γ) (hu : γ ≤ 1)
    (x ε : ℝ) (hx : 0 ≤ x) (he : 0 < ε) :
    ∃ b : ℕ, (b:ℝ) ≤ lag C D γ * ((1+x)/ε) + 1 ∧
      ∃ M : ℝ, 0 < M ∧ (D+C*x+1)/M + (√(1-γ/8))^b*exp (M/2)/2 ≤ ε := by
  let a := lag C D γ * ((1+x)/ε)
  let b := ⌈a⌉₊
  let M := 2*(D+C*x+1)/ε
  have ha : 0 ≤ a := by unfold a lag; positivity
  have hm : 0 < M := by unfold M; positivity
  refine ⟨b,(Nat.ceil_lt_add_one ha).le,M,hm,?_⟩
  have ht : (D+C*x+1)/M = ε/2 := by
    rw [div_eq_iff hm.ne']
    unfold M
    field_simp
  have hq : √(1-γ/8) ≤ exp (-γ/16) := by
    apply le_of_sq_le_sq _ (exp_pos _).le
    rw [sq_sqrt (by linarith : 0 ≤ 1-γ/8),sq,← exp_add]
    linarith only [add_one_le_exp (-γ/16 + -γ/16)]
  have hb : M/2 + 1/ε ≤ (b:ℝ)*(γ/16) := by
    apply le_trans _ (mul_le_mul_of_nonneg_right (Nat.le_ceil a) (by positivity))
    unfold M a lag
    field_simp
    nlinarith
  have hl : -log ε ≤ 1/ε := by
    have t := log_le_sub_one_of_pos (one_div_pos.mpr he)
    rw [one_div,log_inv] at t
    rw [one_div]
    linarith
  have hs : (√(1-γ/8))^b*exp (M/2) ≤ ε := by
    apply le_trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀
      (sqrt_nonneg _) hq b) (exp_pos _).le)
    rw [← exp_nat_mul,← exp_add]
    exact (exp_le_exp.mpr (by linarith only [hl,hb] :
      (b:ℝ)*(-γ/16)+M/2 ≤ log ε)).trans_eq (exp_log he)
  linarith only [ht,hs]

end
end Entropic
