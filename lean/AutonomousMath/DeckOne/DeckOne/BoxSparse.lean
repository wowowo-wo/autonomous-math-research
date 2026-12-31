import DeckOne.BoxWeight
import Mathlib.Data.Nat.Choose.Bounds

/-! A bound for sparse choices that keeps the factorial contribution explicit. -/
namespace DeckOne
namespace Box

variable {m k n q J D : ℕ}

lemma padded (q J : ℕ) : choices q J ≤ (q+J).choose J := by
  induction J with
  | zero => simp [choices]
  | succ J ih =>
    unfold choices at *
    rw [Finset.sum_range_succ, ← Nat.add_assoc, Nat.choose_succ_succ]
    exact Nat.add_le_add ih (Nat.choose_le_choose _ (by omega))

lemma factorial_cost (n : ℕ) : n^n ≤ n.factorial * 2^(2*n) := by
  calc
    _ ≤ (2*n+1-n)^n := Nat.pow_le_pow_left (by omega) _
    _ ≤ (2*n).descFactorial n := Nat.pow_sub_le_descFactorial _ _
    _ ≤ _ := by
      rw [Nat.descFactorial_eq_factorial_mul_choose]
      exact Nat.mul_le_mul_left _ (Nat.choose_le_two_pow _ _)

lemma padded_pow (q J : ℕ) : choices q J * J^J ≤ (4*(q+J))^J := by
  calc
    _ ≤ (q+J).choose J * (J.factorial * 2^(2*J)) := Nat.mul_le_mul (padded q J) (factorial_cost J)
    _ = 2^(2*J) * (q+J).descFactorial J := by
      rw [Nat.descFactorial_eq_factorial_mul_choose]
      ring
    _ ≤ 2^(2*J) * (q+J)^J := Nat.mul_le_mul_left _ (Nat.descFactorial_le_pow _ _)
    _ = _ := by rw [mul_pow, pow_mul]; rfl

lemma row_pow (hkm : 2*k ≤ m) : m^k ≤ 2^k * m.choose k * k^k := by
  calc
    _ ≤ (2*(m+1-k))^k := Nat.pow_le_pow_left (by omega) _
    _ ≤ 2^k * m.descFactorial k := by
      rw [mul_pow]
      exact Nat.mul_le_mul_left _ (Nat.pow_sub_le_descFactorial _ _)
    _ ≤ _ := by
      rw [Nat.descFactorial_eq_factorial_mul_choose, mul_comm (Nat.factorial k), ← mul_assoc]
      exact Nat.mul_le_mul_left _ (Nat.factorial_le_pow k)

lemma padded_scale (hm : 0 < m) (hq : q+J ≤ 32*(m*m)) (hj : m*k ≤ J) :
    choices q J * k^J ≤ (2^7*m)^J := by
  apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos (n := J) hm)
  calc
    _ = choices q J * (k*m)^J := by rw [mul_pow, mul_assoc]
    _ ≤ choices q J * J^J := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by rwa [mul_comm]) _)
    _ ≤ (4*(q+J))^J := padded_pow _ _
    _ ≤ _ := by
      rw [← mul_pow]
      apply Nat.pow_le_pow_left
      rw [mul_assoc]
      omega

lemma excess_cost (hm : m ≤ n) (D : ℕ) : m^(n+D) ≤ n.factorial * 2^(2*n+n*D) := by
  rw [pow_add, pow_add, pow_mul 2 n D]
  have hle : m ≤ 2^n := hm.trans Nat.lt_two_pow_self.le
  rw [← mul_assoc]
  exact Nat.mul_le_mul ((Nat.pow_le_pow_left hm _).trans (factorial_cost n))
    (Nat.pow_le_pow_left hle D)

lemma sparse_cost (hm : m ≤ n) (hkm : 2*k ≤ m) (hJ : J = m*k+(n+D)) :
    (2^7*m)^J ≤ m.choose k ^ m * n.factorial * 2^(7*J+k*m+(2*n+n*D)) * k^(m*k) := by
  calc
    _ = 2^(7*J) * ((m^k)^m * m^(n+D)) := by
      rw [mul_pow, pow_mul, show m^J = (m^k)^m * m^(n+D) by
        rw [hJ, pow_add, ← pow_mul, mul_comm k m]]
    _ ≤ 2^(7*J) * ((2^k * m.choose k * k^k)^m * (n.factorial * 2^(2*n+n*D))) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.pow_le_pow_left (row_pow hkm) _) (excess_cost hm _))
    _ = _ := by
      rw [pow_add 2 (7*J+k*m), pow_add 2 (7*J), mul_pow, mul_pow, ← pow_mul 2 k m,
        ← pow_mul k k m, mul_comm k m]
      ring

lemma sparse_small (hm : 0 < m) (hk : 0 < k) (hkm : 2*k ≤ m) (hn : m ≤ n)
    (hd : 3 ≤ D) (hJ : J = m*k+(n+D)) (hsize : J ≤ n*D) (hq : q+J ≤ 32*(m*m)) :
    choices q J ≤ m.choose k ^ m * n.factorial * 2^(20*n*D) := by
  apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos (n := m*k) hk)
  calc
    _ ≤ choices q J * k^J := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hk (by omega))
    _ ≤ (2^7*m)^J := padded_scale hm hq (by omega)
    _ ≤ _ := by
      apply (sparse_cost hn hkm hJ).trans
      apply Nat.mul_le_mul_right
      apply Nat.mul_le_mul_left
      apply Nat.pow_le_pow_right (by decide)
      have hnd := Nat.mul_le_mul_left n hd
      rw [mul_comm k m, mul_assoc 20]
      omega

end Box

open Box in
theorem choices_sparse {m r D k : ℕ} (hm : 0 < m) (hr : r ≤ 1) (hd : 3 ≤ D)
    (hk : k = min (D-2) (m/2)) :
    choices ((2*m+r).choose 2) ((2*m+r)*D/2) ≤
      (m.choose k)^m * (2*m+r).factorial * 2^(20*(2*m+r)*D) := by
  let n := 2*m+r
  have hn : 2*m ≤ n ∧ n ≤ 3*m := by unfold n; omega
  have hq : n.choose 2 ≤ n*n := by simpa [sq] using Nat.choose_le_pow n 2
  change choices (n.choose 2) (n*D/2) ≤ (m.choose k)^m * n.factorial * 2^(20*n*D)
  by_cases hc : k = m/2
  · have hl : n ≤ 20*D := by omega
    apply (choices_le _ _).trans
    apply le_trans _ (Nat.le_mul_of_pos_left _ (Nat.mul_pos (Nat.pow_pos
      (Nat.choose_pos (by omega : k ≤ m))) (Nat.factorial_pos n)))
    apply Nat.pow_le_pow_right (by decide)
    rw [mul_comm 20 n, mul_assoc]
    exact hq.trans (Nat.mul_le_mul_left _ hl)
  have hd' : D = k+2 := by omega
  have he : n*D = 2*(m*k) + 4*m + r*D := by
    unfold n
    rw [hd']
    ring
  have hrd := Nat.mul_le_mul_right D hr
  rw [one_mul] at hrd
  let J := m*k+(n+D)
  have hj : n*D/2 ≤ J := by unfold J; omega
  have hsize : J ≤ n*D := by unfold J; omega
  apply (choices_mono le_rfl hj).trans
  apply sparse_small hm (by omega) (by omega) (by omega) hd rfl hsize
  have hnd : n*D ≤ n*n := Nat.mul_le_mul_left _ (by omega)
  have hsq := Nat.mul_le_mul hn.2 hn.2
  rw [show 3*m*(3*m) = 9*(m*m) by ring] at hsq
  omega

end DeckOne
