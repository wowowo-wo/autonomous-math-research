import Mathlib.Data.Nat.Log

namespace Rips.Lower

theorem scale_log (d q N : ℕ) (hq : 1 ≤ q)
    (large : ((4*(d+1)+1)^(6*q))^2 ≤ N) :
    let s := Nat.log ((4*(d+1)+1)^(6*q)) N - 1
    1 ≤ s ∧ ∃ n : ℕ, 2*(4*(d+1)+1)^(6*s) < n ∧ n^q ≤ N ∧ N < (2*n)^q := by
  let A := 4*(d+1)+1
  let B := A^(6*q)
  have ha : 4 ≤ A := by unfold A; omega
  have hb : 1 < B := Nat.one_lt_pow (by omega) (by omega)
  have hl : 2 ≤ Nat.log B N := Nat.le_log_of_pow_le hb large
  have hn : N ≠ 0 := Nat.ne_of_gt ((Nat.pow_pos (by omega : 0 < B)).trans_le large)
  let s := Nat.log B N - 1
  let k := Nat.log (2^q) N
  let n := 2^k
  have low : n^q ≤ N := by
    unfold n
    rw [← Nat.pow_mul, Nat.mul_comm k q, Nat.pow_mul]
    exact Nat.pow_log_le_self _ hn
  have high : N < (2*n)^q := by
    unfold n
    rw [Nat.mul_comm 2, ← Nat.pow_succ, ← Nat.pow_mul, Nat.mul_comm k.succ q, Nat.pow_mul]
    exact Nat.lt_pow_succ_log_self (Nat.one_lt_pow (by omega) (by decide)) N
  change 1 ≤ s ∧ ∃ n : ℕ, 2*A^(6*s) < n ∧ n^q ≤ N ∧ N < (2*n)^q
  have eq : s+1 = Nat.log B N := by unfold s; omega
  refine ⟨by omega,n,?_,low,high⟩
  apply Nat.lt_of_not_ge
  intro h
  have aux : 2*n ≤ A^(6*(s+1)) := by
    rw [Nat.mul_add, Nat.mul_one, Nat.pow_add]
    apply (Nat.mul_le_mul_left 2 h).trans
    rw [← Nat.mul_assoc, Nat.mul_comm (2*2)]
    exact Nat.mul_le_mul_left _ (ha.trans (Nat.le_self_pow (by decide : 6 ≠ 0) _))
  have bad := high.trans_le (Nat.pow_le_pow_left aux q)
  rw [eq, ← Nat.pow_mul, Nat.mul_assoc, Nat.mul_comm (Nat.log B N) q,
    ← Nat.mul_assoc, Nat.pow_mul] at bad
  exact (Nat.pow_log_le_self B hn).not_gt bad

theorem scale_budget (C q N n : ℕ) (hq : 1 ≤ q) (high : N < (2*n)^q) :
    C*N < (2*(C+1)*n)^q := by
  rw [Nat.mul_comm 2 (C+1), Nat.mul_assoc, Nat.mul_pow]
  exact (Nat.mul_le_mul_right N (Nat.le_succ C)).trans_lt
    ((Nat.mul_lt_mul_of_pos_left high (Nat.succ_pos C)).trans_le
      (Nat.mul_le_mul_right _ (Nat.le_self_pow (by omega : q ≠ 0) (C+1))))

end Rips.Lower
