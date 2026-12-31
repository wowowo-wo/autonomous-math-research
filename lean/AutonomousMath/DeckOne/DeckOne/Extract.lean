import DeckOne.Extremum

/-! Extract the reference count from integer-weighted bounds. -/
namespace DeckOne
namespace Box

lemma raise_weight {K L x y J q A B : ℕ} (hy : x ≤ y) (ha : J ≤ A) (hb : q ≤ B)
    (h : K*(x^J*y^q) ≤ L*((x+y)^q*y^J)) :
    K*(x^A*y^B) ≤ L*((x+y)^B*y^A) := by
  have H (z : ℕ) : z^A = z^J*z^(A-J) := by rw [← pow_add, Nat.add_sub_of_le ha]
  have R (z : ℕ) : z^B = z^q*z^(B-q) := by rw [← pow_add, Nat.add_sub_of_le hb]
  rw [H x,R y,R (x+y),H y]
  calc
    _ = K*(x^J*y^q)*(x^(A-J)*y^(B-q)) := by ac_rfl
    _ ≤ L*((x+y)^q*y^J)*(y^(A-J)*(x+y)^(B-q)) :=
      Nat.mul_le_mul h (Nat.mul_le_mul (Nat.pow_le_pow_left hy _)
        (Nat.pow_le_pow_left (Nat.le_add_left _ _) _))
    _ = _ := by ac_rfl

lemma extract_small {K L k m n : ℕ} (hk : 0 < k) (hkm : 2*k ≤ m) (hn : 2*m ≤ n)
    (h : K*(k^(m*k+3*m)*(m-k)^(m*m+m)) ≤ L*((k+(m-k))^(m*m+m)*(m-k)^(m*k+3*m))) :
    K ≤ L * ((m.choose k)^m * n^(20*n)) := by
  have hb : k + (m-k) = m := by omega
  have hy : 0 < m-k := by omega
  have hbase : K ≤ L*((m.choose k)^m * ((m+1)^m * m^m * (m-k)^(2*m))) := by
    apply Nat.le_of_mul_le_mul_right _
      (Nat.mul_pos (Nat.pow_pos (n := m*k) hk) (Nat.pow_pos (n := m*m+m) hy))
    calc
      _ ≤ K * (k^(m*k+3*m) * (m-k)^(m*m+m)) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hk (by omega)))
      _ ≤ _ := h
      _ = L*((m^m)^m * m^m * (m-k)^(m*k+3*m)) := by rw [hb, pow_add, pow_mul]
      _ ≤ _ := by
        rw [mul_assoc L, ← square_cancel hb]
        exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
          (Nat.pow_le_pow_left (mode (by omega : k < m)) _)))
  apply hbase.trans
  apply Nat.mul_le_mul_left
  apply Nat.mul_le_mul_left
  exact (Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_left (by omega : m+1 ≤ n) m)
    (Nat.pow_le_pow_left (by omega : m ≤ n) m))
    (Nat.pow_le_pow_left (by omega : m-k ≤ n) (2*m))).trans
    (by rw [← pow_add, ← pow_add]; exact Nat.pow_le_pow_right (by omega) (by omega))

end Box
open Box

theorem extract {n d K L : ℕ} (hn : 12 ≤ n) (hd : 3 ≤ d)
    (plain : K ≤ L * 2^(n^2/4))
    (weight : ∀ x y : ℕ, 0 < x → x ≤ y →
      K*(x^(n*d/2)*y^(n^2/4)) ≤ L*((x+y)^(n^2/4)*y^(n*d/2))) :
    K ≤ L * (reference n d * n^(20*n)) := by
  let m := n/2
  let k := rank n d
  have hm : 2*m ≤ n := by unfold m; omega
  have hr : n ≤ 2*m+1 := by unfold m; omega
  have hk : k = min (d-2) (m/2) := rfl
  have hq : n^2/4 ≤ m*m+m := by
    have h := Nat.pow_le_pow_left hr 2
    have he : (2*m+1)^2 = 4*(m*m+m)+1 := by ring
    omega
  change K ≤ L * ((m.choose k)^m * n^(20*n))
  by_cases hc : k = m/2
  · rw [hc]
    apply plain.trans
    apply Nat.mul_le_mul_left
    rw [← Nat.sum_range_choose]
    exact dense_middle (J := n^2/4) (by omega) hm hq
  have hJ : n*d/2 ≤ m*k+3*m := by
    have h := Nat.mul_le_mul_right d hr
    have he : (2*m+1)*d = 2*(m*k) + 4*m + d := by
      rw [show d = k+2 by omega]
      ring
    omega
  exact extract_small (by omega) (by omega) hm
    (raise_weight (by omega) hJ hq (weight k (m-k) (by omega) (by omega)))

end DeckOne
