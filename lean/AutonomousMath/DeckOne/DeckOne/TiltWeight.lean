import DeckOne.BoxWeight

/-! Natural-number weights for a biased family of free positions. -/
namespace DeckOne.Tilt
open Finset

variable {t x y a b r s M q e : ℕ}

lemma gain (h : 4*t ≤ a) : 2^t * 4^a ≤ 5^a := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [pow_add, pow_add, pow_mul 4, pow_mul 5, ← mul_assoc, ← mul_pow]
  exact Nat.mul_le_mul (Nat.pow_le_pow_left (by decide) _) (Nat.pow_le_pow_left (by decide) _)

lemma paid (h : 4*t ≤ a+b) (low : 5*x ≤ 4*y) :
    2^t * 4^a * x^b ≤ 5^a * y^b := by
  apply Nat.le_of_mul_le_mul_right _ (by positivity : 0 < 4^b)
  calc
    _ = (2^t * 4^(a+b)) * x^b := by rw [pow_add]; ring
    _ ≤ 5^(a+b) * x^b := Nat.mul_le_mul_right _ (gain h)
    _ = 5^a * (5*x)^b := by rw [pow_add, mul_pow]; ring
    _ ≤ 5^a * (4*y)^b := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left low _)
    _ = _ := by rw [mul_pow]; ring

def weight (r s x y a b : ℕ) :=
  ((5*x)^a * (4*y)^(r-a)) * (x^b * y^(s-b))

lemma lower (low : 5*x ≤ 4*y) (ha : a ≤ r) (hb : b ≤ s) (hm : a+b ≤ M)
    (hf : 4*t+b ≤ M) (hq : q = r+s+e) :
    2^t * (x^M * y^q) * 4^r ≤ weight r s x y a b * (y^e * y^M) := by
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le ha
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hb
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hm
  subst q
  calc
    _ = (2^t * 4^a * x^j) * (x^a * x^b * y^a * y^c * y^b * y^d * y^e * 4^c) := by
      simp only [pow_add]
      ring
    _ ≤ (5^a * y^j) * (x^a * x^b * y^a * y^c * y^b * y^d * y^e * 4^c) :=
      Nat.mul_le_mul_right _ (paid (by omega : 4*t ≤ a+j) low)
    _ = _ := by
      simp only [weight, Nat.add_sub_cancel_left, mul_pow, pow_add]
      ring

lemma ratio {A B C : ℕ} (hp : 0 < B) (hab : B ≤ A) (hac : A^2 ≤ 4*B^2)
    (habc : A^2*y ≤ B^2*C) (hr : r ≤ 2*e+2) :
    A^r * y^e ≤ 4 * B^r * C^e := by
  obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le hr
  apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos (n := j) hp)
  calc
    _ ≤ A^r * y^e * A^j := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hab _)
    _ = A^(2*e+2) * y^e := by rw [hj, pow_add]; ring
    _ = A^2 * (A^2*y)^e := by rw [pow_add, pow_mul, mul_pow]; ring
    _ ≤ (4*B^2) * (B^2*C)^e := Nat.mul_le_mul hac (Nat.pow_le_pow_left habc _)
    _ = 4 * B^(2*e+2) * C^e := by rw [pow_add, pow_mul, mul_pow]; ring
    _ = _ := by rw [hj, pow_add]; ring

lemma upper (hp : 0 < x) (hr : r ≤ 2*e+2) (hq : q = r+s+e) :
    ((5*x+4*y)^r * (x+y)^s) * y^e ≤ 4 * (x+y)^q * 4^r := by
  have h : (5*x+4*y)^2*y ≤ (4*(x+y))^2*(x+y) := by
    nlinarith only [Nat.zero_le (16*x^3 + 23*x^2*y + 8*x*y^2)]
  have h2 : (5*x+4*y)^2 ≤ 4 * (4*(x+y))^2 := by
    have h3 := Nat.pow_le_pow_left (by omega : 5*x+4*y ≤ 2*(4*(x+y))) 2
    rwa [mul_pow 2, show (2:ℕ)^2 = 4 by decide] at h3
  have h4 := ratio (by omega) (by omega) h2 h hr
  calc
    _ = ((5*x+4*y)^r * y^e) * (x+y)^s := by ring
    _ ≤ (4 * (4*(x+y))^r * (x+y)^e) * (x+y)^s := Nat.mul_le_mul_right _ h4
    _ = _ := by rw [hq, pow_add, pow_add, mul_pow]; ring

variable {X : Type}

lemma mass (R : Finset X) (x y : ℕ) :
    (∑ A ∈ R.powerset, x^A.card * y^(R.card-A.card)) = (x+y)^R.card := by
  rw [sum_powerset_apply_card (fun a => x^a * y^(R.card-a)), ← Box.sum_wt]
  apply sum_congr rfl
  intro i _
  rw [smul_eq_mul, mul_comm, Box.wt]

lemma total (R S : Finset X) (x y : ℕ) :
    (∑ p ∈ R.powerset ×ˢ S.powerset, weight R.card S.card x y p.1.card p.2.card) =
      (5*x+4*y)^R.card * (x+y)^S.card := by
  rw [sum_product]
  simp only [weight, ← mul_sum, mass, ← sum_mul]

end DeckOne.Tilt
