import IntervalLink.Shifts
import Mathlib.Tactic.Ring

/-!
# Size of the alphabet and the metric space

At the chosen parameters the L coordinates together require at most d
bits. Adding the final binary word gives an upper bound of 3d bits.
-/

namespace IntervalLink

private theorem exponent_budget {L d R : ℕ} (hd : d = 16^(L+3)) (hr : R = 4^(L+2)) :
    (4*(L+3)+3) * ((R+1)*L) ≤ d := by
  have hL : L < 2^L := Nat.lt_two_pow_self
  have hR : 0 < R := hr ▸ Nat.pow_pos (by decide)
  calc
    _ ≤ (16 * 2^L) * (2*R * 2^L) :=
      Nat.mul_le_mul (by omega) (Nat.mul_le_mul (by omega) hL.le)
    _ = 32 * (2 * 2)^L * R := by rw [Nat.mul_pow]; ring
    _ = 32 * 4^L * (4^L * 16) := by rw [hr, Nat.pow_add]
    _ = 512 * 16^L := by
      rw [show 16^L = 4^L * 4^L from Nat.mul_pow 4 4 L]
      ring
    _ ≤ d := by rw [hd, Nat.pow_add]; omega

/-- With this choice of dimension and relation length, the shift range
permits all L letters to be encoded in d bits. -/
theorem shifts_size {L d R M : ℕ} (hd : d = 16^(L+3)) (hr : R = 4^(L+2))
    (hm : M ≤ 2*(4*d+1)^R) : (4*d*M)^L * 2^(2*d) ≤ 2^(3*d) := by
  have hd' : 0 < d := hd ▸ Nat.pow_pos (by decide)
  have alphabet : 4*d*M ≤ (8*d)^(R+1) := by
    calc
      _ ≤ 4*d*(2*(4*d+1)^R) := Nat.mul_le_mul_left _ hm
      _ = (4*d+1)^R * (8*d) := by ring
      _ ≤ (8*d)^R * (8*d) :=
        Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega) R)
      _ = _ := (Nat.pow_succ _ _).symm
  have base : 8*d = 2^(4*(L+3)+3) := by
    rw [hd, Nat.pow_add 2, Nat.pow_mul, Nat.mul_comm]
  have cost : (4*d*M)^L ≤ 2^d := by
    apply (Nat.pow_le_pow_left alphabet L).trans
    rw [← Nat.pow_mul, base, ← Nat.pow_mul]
    exact Nat.pow_le_pow_right (by decide) (exponent_budget hd hr)
  calc
    _ ≤ 2^d * 2^(2*d) := Nat.mul_le_mul_right _ cost
    _ = _ := by rw [← Nat.pow_add, show d + 2*d = 3*d by omega]

end IntervalLink
