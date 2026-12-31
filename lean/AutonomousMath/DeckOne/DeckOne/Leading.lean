import DeckOne.Sharp
import DeckOne.Entropy

/-! Uniform leading logarithm and explicit errors in natural logarithms. -/

namespace DeckOne
open Real
noncomputable section

def target (n d : ℕ) := ideal (n/2) (rank n d)

variable {n d : ℕ} {a : Bool}

private theorem rank_range (hn : 6 ≤ n) (hd : 3 ≤ d) :
    1 ≤ rank n d ∧ 2*rank n d ≤ n/2 ∧ rank n d ≤ d-2 := by
  unfold rank
  omega

theorem target_estimate (hn : 6 ≤ n) (hd : 3 ≤ d) :
    log (reference n d) ≤ target n d ∧
    target n d ≤ log (reference n d) + (n : ℝ)*log ((d:ℝ)+1) := by
  obtain ⟨p,q,r⟩ := rank_range hn hd
  obtain ⟨l,u⟩ := ideal_bracket p q
  refine ⟨l,u.trans (add_le_add le_rfl ?_)⟩
  have c : 4*rank n d+2 ≤ (d+1)^2 := by
    have : rank n d ≤ d-1 := by omega
    have x : rank n d + 2 ≤ d := by omega
    nlinarith
  have a := log_le_log (Nat.cast_pos.mpr (by omega)) (Nat.cast_le.mpr c)
  rw [Nat.cast_pow,log_pow,Nat.cast_ofNat,Nat.cast_add d 1,Nat.cast_one] at a
  apply (mul_le_mul_of_nonneg_left a (Nat.cast_nonneg (n/2))).trans
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (log_nonneg (by simp))
  exact_mod_cast (show n/2*2 ≤ n by omega)

private theorem log_middle (hn : 6 ≤ n) (hd : 3 ≤ d) (le : d ≤ n) (a : Bool) :
    log (reference n d) ≤ log (maximum n d a) + 6*n*log ((d:ℝ)+1) ∧
    log (maximum n d a) ≤ log (reference n d) + log (loss n d) := by
  have pos : 0 < reference n d := base_positive (min_le_right _ _)
  have lim : BddAbove (sizes n d a) :=
    ⟨reference n d * loss n d,fun _ h => family_upper hn hd h⟩
  obtain ⟨K,hK,b⟩ := witness hn hd a
  have low : reference n d ≤ maximum n d a * (d+1)^(6*n) :=
    b.trans (Nat.mul_le_mul_right _ (le_csSup lim hK))
  have mp : 0 < maximum n d a := Nat.pos_of_mul_pos_right (pos.trans_le low)
  have lp : 0 < loss n d := by
    have : 0 < n := by omega
    exact lt_min (by positivity) (by positivity)
  have l := log_le_log (Nat.cast_pos.mpr pos) (Nat.cast_le.mpr low)
  have r := log_le_log (Nat.cast_pos.mpr mp)
    (Nat.cast_le.mpr (extremal hn hd le a).2.2)
  rw [Nat.cast_mul,log_mul (by positivity) (by positivity),Nat.cast_pow,log_pow,
    Nat.cast_mul,Nat.cast_ofNat,Nat.cast_add d 1,Nat.cast_one] at l
  rw [Nat.cast_mul,log_mul (by positivity) (by positivity)] at r
  exact ⟨l,r⟩

/-- A one-sided lower error O(n log(d+1)) and upper error
O(min(nd, n^(3/2) log n)), uniform in d. -/
theorem finite_entropy (hn : 6 ≤ n) (hd : 3 ≤ d) (le : d ≤ n) (a : Bool) :
    target n d - 7*n*log ((d:ℝ)+1) ≤ log (maximum n d a) ∧
    log (maximum n d a) ≤ target n d +
      min (300*n*d*log 2) (300*n*((n.sqrt:ℝ)+1)*log n) := by
  obtain ⟨l,u⟩ := target_estimate hn hd
  obtain ⟨x,y⟩ := log_middle hn hd le a
  refine ⟨by linarith only [u,x],y.trans (add_le_add l ?_)⟩
  have np : 0 < n := by omega
  have lp : 0 < loss n d := lt_min (by positivity) (by positivity)
  apply le_min
  · have h := log_le_log (Nat.cast_pos.mpr lp) (Nat.cast_le.mpr
      (show loss n d ≤ 2^(300*n*d) from min_le_left _ _))
    rw [Nat.cast_pow,log_pow] at h
    push_cast at h
    exact h
  · have h := log_le_log (Nat.cast_pos.mpr lp) (Nat.cast_le.mpr
      (show loss n d ≤ n^(300*n*(n.sqrt+1)) from min_le_right _ _))
    rw [Nat.cast_pow,log_pow] at h
    push_cast at h
    exact h

theorem relative_error (hn : 6 ≤ n) (hd : 3 ≤ d) (le : d ≤ n) (a : Bool) :
    |log (maximum n d a) - target n d| ≤ 2*log (loss n d) := by
  obtain ⟨l,u⟩ := target_estimate hn hd
  obtain ⟨x,y⟩ := log_middle hn hd le a
  have h := log_le_log (Nat.cast_pos.mpr (Nat.pow_pos (Nat.succ_pos _)))
    (Nat.cast_le.mpr (overhead_le_loss (by omega : 2 ≤ n) hd le))
  rw [Nat.cast_pow,log_pow] at h
  push_cast at h
  have p := log_natCast_nonneg (loss n d)
  have g := mul_nonneg (Nat.cast_nonneg n) (log_nonneg (by simp : 1 ≤ (d:ℝ)+1))
  exact abs_le.mpr ⟨by linarith only [h,u,x,g],by linarith only [p,l,y]⟩

/-- Uniform asymptotic formula, for both inputs simultaneously. The degree
bound can vary arbitrarily between 3 and n. -/
theorem uniform_entropy (ε : ℝ) (he : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ d, 3 ≤ d → d ≤ n → ∀ a : Bool,
      |log (maximum n d a) - target n d| ≤ ε * target n d := by
  obtain ⟨j,hj⟩ := exists_nat_gt (2/ε)
  have two := (div_lt_iff₀ he).mp hj
  have jp : (0:ℝ) < j := lt_trans (by positivity) hj
  refine ⟨cutoff j,?_⟩
  intro n hn d hd le a
  have big : 6 ≤ n := by
    have := (max_le_iff.mp hn).1
    omega
  have np : 0 < n := by omega
  have lp : 0 < loss n d := lt_min (by positivity) (by positivity)
  have q : loss n d ^ j ≤ reference n d :=
    loss_power hn rfl hd le (show rank n d = _ by rfl)
  have h := log_le_log (Nat.cast_pos.mpr (Nat.pow_pos lp)) (Nat.cast_le.mpr q)
  rw [Nat.cast_pow,log_pow] at h
  have u := (target_estimate big hd).1
  have p := (log_natCast_nonneg _).trans u
  apply le_of_mul_le_mul_left _ jp
  calc
    _ ≤ (j:ℝ) * (2*log (loss n d)) :=
      mul_le_mul_of_nonneg_left (relative_error big hd le a) jp.le
    _ ≤ 2*target n d := by linarith only [h,u]
    _ ≤ (j:ℝ)*ε*target n d := mul_le_mul_of_nonneg_right two.le p
    _ = _ := mul_assoc _ _ _

end
end DeckOne
