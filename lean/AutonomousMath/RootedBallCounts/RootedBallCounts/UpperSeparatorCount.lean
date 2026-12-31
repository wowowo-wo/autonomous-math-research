import RootedBallCounts.UpperGlue
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! A finite recurrence for the number of graph types. -/
namespace RootedBallCounts.Glue
open Finset Real
noncomputable section
open scoped Classical

variable {T : ℕ → Type*} [∀ n, Fintype (T n)] {n k : ℕ}

def entropy (T : ℕ → Type*) [∀ n, Fintype (T n)] (n : ℕ) :=
  log (max 1 (Fintype.card (T n) : ℝ))

theorem entropy_nonneg (T : ℕ → Type*) [∀ n, Fintype (T n)] (n : ℕ) :
    0 ≤ entropy T n := log_nonneg (le_max_left _ _)

theorem log_recurrence (x a b : ℕ)
    (bound : x ≤ (n+1)^2 * (a * (b * (n*n+1)^k))) :
    log (max 1 (x:ℝ)) ≤ (2+2*(k:ℝ))*log ((n:ℝ)+1) +
      log (max 1 (a:ℝ)) + log (max 1 (b:ℝ)) := by
  let A := max 1 (a:ℝ)
  let B := max 1 (b:ℝ)
  let N := (n:ℝ)+1
  have ha : 1 ≤ A := le_max_left _ _
  have hb : 1 ≤ B := le_max_left _ _
  have hn : 1 ≤ N := le_add_of_nonneg_left (Nat.cast_nonneg _)
  have ap : 0 < A := by linarith
  have bp : 0 < B := by linarith
  have np : 0 < N := by linarith
  have le : max 1 (x:ℝ) ≤ N^2 * (A * (B * (N^2)^k)) := by
    apply max_le
    · exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ hn)
        (one_le_mul_of_one_le_of_one_le ha
          (one_le_mul_of_one_le_of_one_le hb (one_le_pow₀ (one_le_pow₀ hn))))
    · have cast := (Nat.cast_le (α := ℝ)).mpr bound
      push_cast at cast
      apply cast.trans
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply mul_le_mul (le_max_right _ _) _ (by positivity) ap.le
      apply mul_le_mul (le_max_right _ _) _ (by positivity) bp.le
      apply pow_le_pow_left₀ (by positivity)
      unfold N
      linarith [Nat.cast_nonneg (α := ℝ) n]
  have z := log_le_log (lt_of_lt_of_le zero_lt_one (le_max_left (1:ℝ) x)) le
  rw [log_mul (by positivity) (by positivity), log_mul ap.ne' (by positivity),
    log_mul bp.ne' (by positivity),log_pow,log_pow,log_pow] at z
  push_cast at z
  change _ ≤ (2+2*(k:ℝ))*log N + log A + log B
  linarith only [z]

theorem recurrence (T : ℕ → Type*) [∀ n, Fintype (T n)]
    (n k : ℕ) (pos : 0 < Fintype.card (T n))
    (bound : Fintype.card (T n) ≤ ∑ p : Sizes n k, Fintype.card (Data T n k p)) :
    ∃ p : Sizes n k, entropy T n ≤ (2+2*(k:ℝ))*log ((n:ℝ)+1) +
      entropy T p.val.1.val + entropy T p.val.2.val := by
  have hn : (univ : Finset (Sizes n k)).Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty.mp h,sum_empty] at bound
    exact pos.not_ge bound
  obtain ⟨p,_,best⟩ := exists_max_image univ (fun p => Fintype.card (Data T n k p)) hn
  have estimate := bound.trans (sum_le_sum best)
  rw [sum_const,smul_eq_mul,card_univ] at estimate
  have size : Fintype.card (Sizes n k) ≤ (n+1)^2 := by
    simpa only [Fintype.card_prod,Fintype.card_fin,pow_two] using
      Fintype.card_le_of_injective (fun p : Sizes n k => p.val) Subtype.val_injective
  refine ⟨p,log_recurrence (k := k) _ _ _ (estimate.trans (Nat.mul_le_mul size ?_))⟩
  simp only [Data,Fintype.card_prod,Fintype.card_option,Fintype.card_fun,Fintype.card_fin]
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
    (Nat.succ_le_succ (Nat.mul_le_mul (Nat.le_of_lt_succ p.val.1.isLt)
      (Nat.le_of_lt_succ p.val.2.isLt))) k))

end
end RootedBallCounts.Glue
