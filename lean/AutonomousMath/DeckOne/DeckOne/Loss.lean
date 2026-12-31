import DeckOne.Upper
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Log

/-! Exact integer comparisons for the costs of labels, collisions and padding. -/
namespace DeckOne

/-- Common scale for the list and deck counts. -/
def base (m k : ℕ) := (m.choose k)^m

/-- A uniform multiplicative error, small on a logarithmic scale. -/
def loss (n d : ℕ) := min (2^(300*n*d)) (n^(300*n*(n.sqrt+1)))

theorem choose_blocks (m s : ℕ) : (m*s).choose m ≤ (4*s)^m := by
  have h : m^m ≤ m.factorial * 4^m := by
    calc
      m^m ≤ (2*m+1-m)^m := Nat.pow_le_pow_left (by omega) _
      _ ≤ (2*m).descFactorial m := Nat.pow_sub_le_descFactorial _ _
      _ ≤ _ := by
        rw [Nat.descFactorial_eq_factorial_mul_choose]
        apply Nat.mul_le_mul_left
        have t := Nat.choose_le_two_pow (2*m) m
        rw [pow_mul] at t
        exact t
  apply Nat.le_of_mul_le_mul_left _ (Nat.factorial_pos m)
  rw [← Nat.descFactorial_eq_factorial_mul_choose,mul_pow,← Nat.mul_assoc]
  apply (Nat.descFactorial_le_pow _ _).trans
  rw [mul_pow]
  exact Nat.mul_le_mul_right _ h

variable {n m k d : ℕ}

theorem lower_overhead (hd : 3 ≤ d)
    (hm : 2*m ≤ n) (hk : k ≤ d-2) :
    2^(2*m) * (k+3)^n * n * (k+2)^n * (m*(k+1)).choose m ≤ (d+1)^(6*n) := by
  have p : 2 ≤ d+1 := by omega
  have g := (Nat.lt_two_pow_self (n := n)).le.trans (Nat.pow_le_pow_left p n)
  have h : (m*(k+1)).choose m ≤ (d+1)^(2*n) := by
    apply (choose_blocks _ _).trans
    have b : 4*(k+1) ≤ (d+1)^2 := by
      rw [pow_two]
      exact Nat.mul_le_mul (by omega) (by omega)
    rw [pow_mul]
    exact (Nat.pow_le_pow_left b _).trans
      (Nat.pow_le_pow_right (by positivity) (by omega))
  have small : 2^(2*m) ≤ (d+1)^n :=
    (Nat.pow_le_pow_left p _).trans (Nat.pow_le_pow_right (Nat.succ_pos _) hm)
  apply le_trans (Nat.mul_le_mul (Nat.mul_le_mul
    (Nat.mul_le_mul (Nat.mul_le_mul small (Nat.pow_le_pow_left
      (by omega : k+3 ≤ d+1) n)) g) (Nat.pow_le_pow_left (by omega : k+2 ≤ d+1) n)) h)
  simp only [← pow_add]
  exact Nat.pow_le_pow_right (by omega) (by omega)

theorem overhead_le_loss (hn : 2 ≤ n) (hd : 3 ≤ d) (le : d ≤ n) :
    (d+1)^(6*n) ≤ loss n d := by
  apply le_min
  · have u : d+1 ≤ 2^d := Nat.lt_two_pow_self
    apply (Nat.pow_le_pow_left u _).trans
    rw [← pow_mul]
    apply Nat.pow_le_pow_right (by decide)
    nlinarith
  · have u : d+1 ≤ n^2 := by nlinarith
    apply (Nat.pow_le_pow_left u _).trans
    rw [← pow_mul]
    apply Nat.pow_le_pow_right (by omega)
    nlinarith

theorem dense_loss (hn : 2 ≤ n) :
    overhead n * n^(20*n) ≤ n^(300*n*(n.sqrt+1)) := by
  have p : n^6+1 ≤ n^7 := by
    rw [show (7:ℕ) = 6+1 from rfl, pow_succ n 6]
    have : 1 ≤ n^6 := Nat.pow_pos (by omega)
    nlinarith
  unfold overhead
  apply (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left p _)).trans
  rw [← pow_mul,← pow_add]
  apply Nat.pow_le_pow_right (by omega)
  nlinarith

theorem sparse_loss (hd : 3 ≤ d) :
    2^(20*n*d) * (n*(d+1)^n) ≤ 2^(300*n*d) := by
  have x : d+1 ≤ 2^d := Nat.lt_two_pow_self
  have y : n ≤ 2^n := Nat.lt_two_pow_self.le
  apply (Nat.mul_le_mul_left _ (Nat.mul_le_mul y (Nat.pow_le_pow_left x n))).trans
  rw [← pow_mul,← pow_add,← pow_add]
  apply Nat.pow_le_pow_right (by decide)
  nlinarith

theorem choose_floor {a : ℕ} (ha : 1 ≤ a) (h : a*k ≤ m) : a^k ≤ m.choose k := by
  induction k generalizing m with
  | zero => simp
  | succ k ih =>
    cases m with
    | zero => rw [mul_add,mul_one] at h; omega
    | succ m =>
      apply Nat.le_of_mul_le_mul_right _ (Nat.succ_pos k)
      rw [← Nat.add_one_mul_choose_eq,pow_succ,mul_assoc]
      have b : a*k ≤ m := by rw [mul_add,mul_one] at h; omega
      rw [Nat.mul_comm (m+1)]
      exact Nat.mul_le_mul (ih b) h

end DeckOne
