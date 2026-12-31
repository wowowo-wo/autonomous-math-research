import DeckOne.BoxWeight

/-! The weighted estimate for a universe of at most m²+m positions. -/
namespace DeckOne
namespace Box

variable {m b k q J n : ℕ}

lemma square_cancel (hb : k+b = m) :
    ((m+1) * (k^k * b^b * m.choose k))^m * m^m * b^(m*k+3*m) =
      (m.choose k)^m * ((m+1)^m * m^m * b^(2*m)) *
      (k^(m*k) * b^(m*m+m)) := by
  have he : (b^b)^m * b^(m*k+3*m) = b^(2*m) * b^(m*m+m) := by
    rw [← pow_mul, ← pow_add, ← pow_add]
    congr 1
    rw [← hb]
    ring
  simp only [mul_pow]
  calc
    _ = (m+1)^m * (k^k)^m * (m.choose k)^m * m^m * ((b^b)^m * b^(m*k+3*m)) := by ring
    _ = _ := by rw [he, ← pow_mul k k m, mul_comm k m]; ring

lemma square (hk : 0 < k) (hkm : 2*k ≤ m) :
    choices (m*m+m) (m*k+3*m) ≤
      (m.choose k)^m * ((m+1)^m * m^m * (m-k)^(2*m)) := by
  have hb : k + (m-k) = m := by omega
  have hy : 0 < m-k := by omega
  apply Nat.le_of_mul_le_mul_right _
    (Nat.mul_pos (Nat.pow_pos (n := m*k) hk) (Nat.pow_pos (n := m*m+m) hy))
  calc
    _ ≤ choices (m*m+m) (m*k+3*m) * (k^(m*k+3*m) * (m-k)^(m*m+m)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hk (by omega)))
    _ ≤ (k+(m-k))^(m*m+m) * (m-k)^(m*k+3*m) := weighted (by omega)
    _ = (m^m)^m * m^m * (m-k)^(m*k+3*m) := by rw [hb, pow_add, pow_mul]
    _ ≤ _ := by
      rw [← square_cancel hb]
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
        (Nat.pow_le_pow_left (mode (by omega : k < m)) _))

lemma dense_middle (hm : 0 < m) (hn : 2*m ≤ n) (hq : q ≤ m*m+m) :
    choices q J ≤ (m.choose (m/2))^m * n^(20*n) := by
  have hl : m+1 ≤ n := by omega
  calc
    _ ≤ 2^(m*m+m) := (choices_le q J).trans (Nat.pow_le_pow_right (by decide) hq)
    _ = (2^m)^m * 2^m := by rw [pow_add, pow_mul]
    _ ≤ ((m+1) * m.choose (m/2))^m * 2^m :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (middle m) _)
    _ = (m.choose (m/2))^m * ((m+1)^m * 2^m) := by rw [mul_pow]; ring
    _ ≤ _ := by
      apply Nat.mul_le_mul_left
      exact (Nat.mul_le_mul (Nat.pow_le_pow_left hl m)
        (Nat.pow_le_pow_left (by omega : 2 ≤ n) m)).trans
        (by rw [← pow_add]; exact Nat.pow_le_pow_right (by omega) (by omega))

lemma dense_small (hk : 0 < k) (hkm : 2*k ≤ m) (hn : 2*m ≤ n) (hq : q ≤ m*m+m)
    (hJ : J ≤ m*k+3*m) : choices q J ≤ (m.choose k)^m * n^(20*n) := by
  apply (choices_mono hq hJ).trans
  apply (square hk hkm).trans
  apply Nat.mul_le_mul_left
  exact (Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_left (by omega : m+1 ≤ n) m)
    (Nat.pow_le_pow_left (by omega : m ≤ n) m))
    (Nat.pow_le_pow_left (by omega : m-k ≤ n) (2*m))).trans
    (by rw [← pow_add, ← pow_add]; exact Nat.pow_le_pow_right (by omega) (by omega))

end Box

open Box in
theorem choices_dense {m r D k : ℕ} (hm : 0 < m) (hr : r ≤ 1) (hd : 3 ≤ D)
    (hk : k = min (D-2) (m/2)) :
    choices ((2*m+r)^2/4) ((2*m+r)*D/2) ≤ (m.choose k)^m * (2*m+r)^(20*(2*m+r)) := by
  have hq : (2*m+r)^2/4 ≤ m*m+m := by
    have h := Nat.pow_le_pow_left (by omega : 2*m+r ≤ 2*m+1) 2
    have he : (2*m+1)^2 = 4*(m*m+m)+1 := by ring
    omega
  by_cases hc : k = m/2
  · rw [hc]
    exact dense_middle hm (by omega) hq
  apply dense_small (by omega) (by omega) (by omega) hq
  have he : (2*m+r)*D = 2*(m*k) + 4*m + r*D := by
    rw [show D = k+2 by omega]
    ring
  have h := Nat.mul_le_mul_right D hr
  rw [one_mul] at h
  omega

end DeckOne
