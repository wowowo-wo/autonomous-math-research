import Entropic.Shift

namespace Entropic
open Real
noncomputable section

theorem selection (n : ℕ) (q ε u : ℝ) (s : ℕ) (hn : 0 < (n:ℝ))
    (hq : 2 ≤ q) (hu : 0 < u) (h : n*u ≤ q^s*(ε/2)) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ n ∧ (k=1 ∨ k*u ≤ ε) ∧ (n:ℝ) ≤ k*q^(s+1) := by
  have hp : 0 < q := by linarith
  let a := (n:ℝ)/q^s
  have ha : 0 < a := by unfold a; positivity
  have eq : a*q^s = n := div_mul_cancel₀ _ (pow_pos hp _).ne'
  have h1 : 1 ≤ q^s := one_le_pow₀ (by linarith)
  have h2 : 1 ≤ ⌈a⌉₊ := Nat.ceil_pos.mpr ha
  refine ⟨⌈a⌉₊,h2,Nat.ceil_le.mpr ?_,?_,?_⟩
  · exact (le_mul_of_one_le_right ha.le h1).trans_eq eq
  · by_cases e : a ≤ 1
    · exact Or.inl (le_antisymm (Nat.ceil_le.mpr (by simpa using e)) h2)
    right
    have hb : (⌈a⌉₊:ℝ) ≤ 2*a := by linarith [Nat.ceil_lt_add_one ha.le]
    have ht : a*u ≤ ε/2 := by
      apply le_of_mul_le_mul_left _ (pow_pos hp s)
      rwa [mul_left_comm,← mul_assoc,eq]
    linarith only [ht,mul_le_mul_of_nonneg_right hb hu.le]
  rw [← eq]
  exact mul_le_mul (Nat.le_ceil a) (pow_le_pow_right₀ (by linarith) (by omega))
    (pow_pos hp _).le (by positivity)

end
end Entropic
