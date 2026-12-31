import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Nat.Log

/-! Quantitative estimates for the number of uncolored covers. -/

namespace RootedBallCounts.Estimate

variable {u m d B K : ℕ}

private theorem many_factorials (hu : 1 ≤ u) (hm : 2^(64*u) ≤ m) :
    2^((56*u)*m) ≤ m.factorial^2 := by
  have h : 2^(56*u)*2 ≤ m := by
    rw [← Nat.pow_succ]
    exact (Nat.pow_le_pow_right (by decide) (by omega : 56*u+1 ≤ 64*u)).trans hm
  have hh : (m/2 + 1)^(m-m/2) ≤ m.factorial := by
    calc
      _ ≤ (m/2).factorial * (m/2 + 1)^(m-m/2) :=
        Nat.le_mul_of_pos_left _ (Nat.factorial_pos _)
      _ ≤ (m/2 + (m-m/2)).factorial := Nat.factorial_mul_pow_le_factorial
      _ = m.factorial := by rw [show m/2 + (m-m/2) = m by omega]
  rw [Nat.pow_mul]
  calc
    _ ≤ (m/2 + 1)^m := Nat.pow_le_pow_left (by omega) _
    _ ≤ (m/2 + 1)^((m-m/2)*2) := Nat.pow_le_pow_right (by omega) (by omega)
    _ ≤ _ := by rw [Nat.pow_mul]; exact Nat.pow_le_pow_left hh 2

private theorem cover_count (hu : 1 ≤ u) (hm : 2^(64*u) ≤ m) (hd : B ≤ 4*d) :
    2^((7*u)*(B*m)) ≤ m.factorial^d := by
  apply (Nat.pow_le_pow_iff_left (by decide : (2:ℕ) ≠ 0)).mp
  have he : (7*u)*(B*m)*2 ≤ 56*u*m*d := by
    calc
      _ ≤ (7*u)*((4*d)*m)*2 := Nat.mul_le_mul_right 2
        (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right m hd))
      _ = (7*4*2)*u*m*d := by ac_rfl
      _ = _ := rfl
  rw [← Nat.pow_mul]
  calc
    _ ≤ 2 ^ (56*u*m*d) := Nat.pow_le_pow_right (by decide) he
    _ ≤ _ := by
      rw [Nat.pow_mul _ (56*u*m) d,← Nat.pow_mul m.factorial d 2,
        Nat.mul_comm d 2,Nat.pow_mul m.factorial 2 d]
      exact Nat.pow_le_pow_left (many_factorials hu hm) d

private theorem record_cost (M : ℕ) : M*27^M ≤ 2^(6*M) := by
  have h : 27^M ≤ 2^(5*M) := by
    rw [Nat.pow_mul]
    exact Nat.pow_le_pow_left (by decide) M
  calc
    _ ≤ 2^M * 2^(5*M) := Nat.mul_le_mul Nat.lt_two_pow_self.le h
    _ = _ := by rw [← Nat.pow_add,show M+5*M = 6*M by omega]

theorem count_log (hu : 1 ≤ u) (hm : 2^(64*u) ≤ m) (hd : B ≤ 4*d)
    (hk : m.factorial^d ≤ K*((B*m)*27^(B*m))) :
    u*(B*m) ≤ Nat.log 2 K := by
  apply Nat.le_log_of_pow_le (by decide)
  apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos (by decide : 0 < 2) (n := 6*(B*m)))
  rw [← Nat.pow_add,← Nat.add_mul]
  calc
    _ ≤ 2^(7*u*(B*m)) := Nat.pow_le_pow_right (by decide)
      (Nat.mul_le_mul_right _ (by omega))
    _ ≤ _ := ((cover_count hu hm hd).trans hk).trans
      (Nat.mul_le_mul_left _ (record_cost _))

theorem base_cost (hu : 2 ≤ u) : (4^(u+1)+1)^9 ≤ 2^(32*u) := by
  have h : 4^(u+1)+1 ≤ 2^(2*(u+1)+1) := by
    rw [Nat.pow_succ 2,Nat.pow_mul]
    have : 1 ≤ 4^(u+1) := Nat.pow_pos (by decide)
    change _ ≤ 4^(u+1)*2
    omega
  calc
    _ ≤ (2^(2*(u+1)+1))^9 := Nat.pow_le_pow_left h _
    _ ≤ _ := by rw [← Nat.pow_mul]; exact Nat.pow_le_pow_right (by decide) (by omega)

end RootedBallCounts.Estimate
