import DeckOne.Count
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Ring

/-! Integer-weighted binomial sums and their largest summand. -/
namespace DeckOne.Box
open Finset

variable {q J x y m k i : ℕ}

def wt (m x y i : ℕ) := x^i * y^(m-i) * m.choose i

lemma sum_wt (m x y : ℕ) : ∑ i ∈ range (m+1), wt m x y i = (x+y)^m := by
  simp [wt, add_pow]

lemma wt_step (hi : i < m) :
    wt m x y (i+1) * ((i+1)*y) = wt m x y i * ((m-i)*x) := by
  have he : y^(m-i) = y^(m-(i+1))*y := by
    rw [← pow_succ]
    congr 1
    omega
  unfold wt
  rw [he, pow_succ]
  calc
    _ = x^i * x * y^(m-(i+1)) * y * (m.choose (i+1) * (i+1)) := by ring
    _ = _ := by rw [Nat.choose_succ_right_eq]; ring

lemma wt_left (hk : k < m) (hi : i < k) :
    wt m k (m-k) i ≤ wt m k (m-k) (i+1) := by
  apply Nat.le_of_mul_le_mul_right _ (Nat.mul_pos (by omega : 0 < i+1) (by omega : 0 < m-k))
  rw [wt_step (by omega : i < m)]
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul (by omega : i+1 ≤ k) (by omega : m-k ≤ m-i)
    |>.trans_eq (mul_comm _ _))

lemma wt_right (hk : k < m) (hi : k ≤ i) (him : i < m) :
    wt m k (m-k) (i+1) ≤ wt m k (m-k) i := by
  apply Nat.le_of_mul_le_mul_right _ (Nat.mul_pos (by omega : 0 < i+1) (by omega : 0 < m-k))
  rw [wt_step him, mul_comm (m-i)]
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul (by omega) (by omega))

lemma wt_max (hk : k < m) (hi : i ≤ m) :
    wt m k (m-k) i ≤ wt m k (m-k) k := by
  rcases le_total i k with h|h
  · exact Nat.decreasingInduction (motive := fun t _ => wt m k (m-k) t ≤ wt m k (m-k) k)
      (fun t ht ih => (wt_left hk ht).trans ih) le_rfl h
  induction i, h using Nat.le_induction with
  | base => exact le_rfl
  | succ i h ih => exact (wt_right hk h hi).trans (ih (by omega))

lemma mode (hk : k < m) :
    m^m ≤ (m+1) * (k^k * (m-k)^(m-k) * m.choose k) := by
  calc
    _ = ∑ i ∈ range (m+1), wt m k (m-k) i := by
      rw [sum_wt, Nat.add_sub_of_le hk.le]
    _ ≤ ∑ _i ∈ range (m+1), wt m k (m-k) k :=
      sum_le_sum fun i hi => wt_max hk (Nat.le_of_lt_succ (mem_range.mp hi))
    _ = _ := by simp [wt]

lemma middle (m : ℕ) : 2^m ≤ (m+1) * m.choose (m/2) := by
  rw [← Nat.sum_range_choose]
  exact (sum_le_sum (s := range (m+1)) (fun i _ => Nat.choose_le_middle i m)).trans_eq
    (by simp)

lemma weighted (h : x ≤ y) :
    choices q J * (x^J * y^q) ≤ (x+y)^q * y^J := by
  rw [choices, sum_mul, ← sum_wt, sum_mul]
  calc
    _ = ∑ i ∈ range (min J q + 1), q.choose i * (x^J * y^q) := by
      symm
      apply sum_subset (range_mono (by omega))
      intro i hi hn
      rw [mem_range] at hi hn
      rw [Nat.choose_eq_zero_of_lt (by omega : q < i), zero_mul]
    _ ≤ ∑ i ∈ range (min J q + 1), wt q x y i * y^J := by
      apply sum_le_sum
      intro i hi
      rw [mem_range] at hi
      have he : x^J = x^i * x^(J-i) := by rw [← pow_add, Nat.add_sub_of_le (by omega)]
      have hy : y^q * y^(J-i) = y^(q-i) * y^J := by
        rw [← pow_add, ← pow_add]
        congr 1
        omega
      rw [he]
      calc
        _ ≤ q.choose i * (x^i * y^(J-i) * y^q) := Nat.mul_le_mul_left _
          (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h _)))
        _ = q.choose i * x^i * (y^q * y^(J-i)) := by ring
        _ = _ := by rw [hy, wt]; ring
    _ ≤ _ := sum_le_sum_of_subset (range_mono (by omega))

lemma choices_mono {q' J' : ℕ} (hq : q ≤ q') (hJ : J ≤ J') :
    choices q J ≤ choices q' J' :=
  (sum_le_sum (s := range (J+1)) fun i _ => Nat.choose_le_choose i hq).trans
    (sum_le_sum_of_subset (range_mono (by omega)))

end DeckOne.Box
