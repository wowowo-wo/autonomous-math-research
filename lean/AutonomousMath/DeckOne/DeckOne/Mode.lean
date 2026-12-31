import DeckOne.BoxWeight

/-! The binomial mode has mass at least 1/(4k+2). The first moment controls
the total mass above 2k, so the loss depends only on k. -/
namespace DeckOne
open Finset
namespace Box

lemma first_moment {m k : ℕ} (hk : k ≤ m) :
    ∑ i ∈ range (m+1), i * wt m k (m-k) i = k * m^m := by
  cases m with
  | zero => simp [show k = 0 by omega]
  | succ n =>
    have step (i : ℕ) :
        (i+1) * wt (n+1) k (n+1-k) (i+1) =
          (k * (n+1)) * wt n k (n+1-k) i := by
      unfold wt
      rw [Nat.succ_sub_succ_eq_sub, pow_succ]
      calc
        _ = k^i * k * (n+1-k)^(n-i) * ((n+1).choose (i+1) * (i+1)) := by ring
        _ = _ := by rw [← Nat.add_one_mul_choose_eq]; ring
    rw [sum_range_succ']
    simp only [step, zero_mul, add_zero, ← mul_sum, sum_wt, Nat.add_sub_of_le hk]
    rw [pow_succ]
    ring

lemma markov {m k : ℕ} (hp : 1 ≤ k) (hs : 2*k ≤ m) :
    m^m ≤ (4*k+2) * wt m k (m-k) k := by
  let M := wt m k (m-k) k
  have h : 2*k * m^m ≤ k * m^m + (2*k+1) * (2*k * M) := by
    have hc : ((range (m+1)).filter fun i => i ≤ 2*k) = range (2*k+1) := by
      ext i
      simp only [mem_filter, mem_range]
      omega
    have he : m^m = ∑ i ∈ range (m+1), wt m k (m-k) i := by
      rw [sum_wt, Nat.add_sub_of_le (by omega)]
    have hb : (2*k+1) * (2*k * M) =
        ∑ i ∈ range (m+1), if i ≤ 2*k then 2*k*M else 0 := by
      rw [← sum_filter, hc]
      simp
    rw [← first_moment (by omega : k ≤ m), he, hb, mul_sum, ← sum_add_distrib]
    apply sum_le_sum
    intro i hi
    by_cases hle : i ≤ 2*k
    · rw [ite_eq_left hle]
      exact (Nat.mul_le_mul_left _ (wt_max (by omega : k < m)
        (by omega : i ≤ m))).trans (Nat.le_add_left _ _)
    rw [ite_eq_right hle, add_zero]
    exact Nat.mul_le_mul_right _ (by omega)
  apply Nat.le_of_mul_le_mul_left _ hp
  change k * m^m ≤ k * ((4*k+2)*M)
  rw [show k * ((4*k+2)*M) = (2*k+1) * (2*k * M) by ring]
  rw [mul_assoc 2 k] at h
  omega

end Box

open Box in
theorem mode_entropy {m k : ℕ} (hp : 1 ≤ k) (hs : 2*k ≤ m) :
    m.choose k * k^k * (m-k)^(m-k) ≤ m^m ∧
    m^m ≤ (4*k+2) * (m.choose k * k^k * (m-k)^(m-k)) := by
  rw [show m.choose k * k^k * (m-k)^(m-k) = wt m k (m-k) k by unfold wt; ring]
  refine ⟨?_, markov hp hs⟩
  calc
    _ ≤ ∑ i ∈ range (m+1), wt m k (m-k) i :=
      single_le_sum (fun i _ => Nat.zero_le _) (mem_range.mpr (by omega))
    _ = _ := by rw [sum_wt, Nat.add_sub_of_le (by omega)]

end DeckOne
