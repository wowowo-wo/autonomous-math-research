import Recover.WeightLinear

/-! # One prior for all description sizes -/

namespace Recover

open Finset

private theorem level_bound {n A j B : ℕ} (hn : 2 ≤ n) (han : A ≤ n)
    (hj : 0 < j) (count : B ≤ n^(9*j)) :
    (B:ℝ) * (1/(n:ℝ)^(18*j) * (4*(A:ℝ))^j) ≤ 1/(n:ℝ)^2 := by
  have n2 : 2 ≤ (n:ℝ) := by exact_mod_cast hn
  have np : 0 < (n:ℝ) := by linarith
  have bound : (B:ℝ) ≤ (n:ℝ)^(9*j) := by exact_mod_cast count
  have small : (4*(A:ℝ))^j ≤ ((n:ℝ)^3)^j := by
    have an : (A:ℝ) ≤ n := by exact_mod_cast han
    have sq : 4 ≤ (n:ℝ)^2 := by nlinarith
    apply pow_le_pow_left₀ (by positivity)
    rw [pow_succ]
    exact mul_le_mul sq an (by positivity) (by positivity)
  apply le_trans (mul_le_mul bound
    (mul_le_mul_of_nonneg_left small (by positivity)) (by positivity) (by positivity))
  rw [← pow_mul, div_mul_eq_mul_div, one_mul, ← mul_div_assoc]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  rw [one_mul, ← pow_add, ← pow_add]
  exact pow_le_pow_right₀ (by linarith) (by omega)

/-- Mix all positive model sizes up to `n^2`. The initial total of each
size is at most `1/n^2`, regardless of the number of distinct descriptions
of any given table. -/
theorem model_mass {X : Type} {U : Domain X} {A n : ℕ}
    (hn : 2 ≤ n) (ha : 2 ≤ A) (han : A ≤ n)
    (I : ℕ → Type) [∀ j, Fintype (I j)]
    (L : ∀ j, I j → (Fin j → ℝ) →ₗ[ℝ] Table X)
    (bound : ∀ j, j ≤ n^2 → Fintype.card (I j) ≤ n^(9*j))
    (cover : ∀ d ∈ U, ∃ j, 0 < j ∧ j ≤ n^2 ∧ ∃ i v, L j i v = d) :
    ∃ W : Mass U A, ∀ j, 0 < j → j ≤ n^2 → ∀ i v, 1/(n:ℝ)^(18*j) ≤ W.w {L j i v} := by
  let J := Σ t : Fin (n^2), I (t.val+1)
  let k (s : J) := s.1.val+1
  let model (s : J) := L (k s) s.2
  let q (s : J) := 1/(n:ℝ)^(18*k s)
  have np : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have pos (s : J) : 0 < q s := by
    dsimp [q]
    positivity
  have total : ∑ s : J, q s * (4*(A:ℝ))^(k s) ≤ 1 := by
    rw [Fintype.sum_sigma]
    calc
      _ ≤ ∑ _t : Fin (n^2), 1/(n:ℝ)^2 := by
        apply sum_le_sum
        intro t _
        dsimp only [q, k]
        rw [sum_const, card_univ, nsmul_eq_mul]
        exact level_bound hn han (Nat.succ_pos _) (bound _ t.isLt)
      _ = 1 := by
        rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow,
          mul_comm, one_div_mul_cancel (by positivity)]
  have covers (d) (hd : d ∈ U) : ∃ s : J, ∃ v, model s v = d := by
    obtain ⟨j, hj, js, i, v, eq⟩ := cover d hd
    cases j with
    | zero => omega
    | succ u => exact ⟨⟨⟨u, js⟩, i⟩, v, eq⟩
  obtain ⟨W, floor⟩ := linear_mass ha k model q pos total covers
  refine ⟨W, ?_⟩
  intro j hj js i v
  cases j with
  | zero => omega
  | succ u => exact floor ⟨⟨u, js⟩, i⟩ v

end Recover
