import Mathlib.Data.Nat.Choose.Lucas
import Mathlib.NumberTheory.FrobeniusNumber

/-! Odd exterior powers remove all odd prime factors from the common
divisor of the dimensions. Direct sums then give every large multiple. -/

namespace RankFour.Signed

/-- Every common power of two survives the binomial operations. -/
theorem two_pow_dvd_choose {a d k : ℕ} (hd : 2 ^ a ∣ d) (hk : Odd k) :
    2 ^ a ∣ d.choose k := by
  apply ((Nat.coprime_two_left.mpr hk).pow_left a).dvd_of_dvd_mul_right
  cases k with
  | zero => simp at hk
  | succ k =>
    cases d with
    | zero => simp
    | succ d =>
      rw [← Nat.add_one_mul_choose_eq]
      exact dvd_mul_of_dvd_left hd _

/-- One binomial coefficient suffices to exclude any specified odd prime.
Take the degree equal to the entire power of that prime in the dimension. -/
theorem exists_odd_choose_not_dvd {d p : ℕ} (hd : d ≠ 0)
    (hp : p.Prime) (hodd : Odd p) :
    ∃ k, Odd k ∧ k ≤ d ∧ ¬p ∣ d.choose k := by
  obtain ⟨e, m, hm, eq⟩ := Nat.exists_eq_pow_mul_and_not_dvd hd p hp.ne_one
  refine ⟨p ^ e, hodd.pow, Nat.le_of_dvd (Nat.pos_of_ne_zero hd) ⟨m, eq⟩, ?_⟩
  let : Fact p.Prime := ⟨hp⟩
  have h := Choose.choose_pow_mul_pow_mul_modEq_choose_nat
    (p := p) (k := e) (a := m) (b := 1)
  rw [mul_one, Nat.choose_one_right, ← eq] at h
  exact mt ((h.dvd_iff (dvd_refl _)).mp) hm

private theorem gcd_of_odd_choose_subset {S : Set ℕ} {d : ℕ} (hd0 : d ≠ 0)
    (hc : ∀ k, Odd k → k ≤ d → d.choose k ∈ S) : ∃ a : ℕ, Nat.setGcd S = 2 ^ a := by
  have hd : d ∈ S := by simpa using hc 1 odd_one (Nat.pos_of_ne_zero hd0)
  have h0 : Nat.setGcd S ≠ 0 := by
    intro h
    exact hd0 (zero_dvd_iff.mp (h ▸ Nat.setGcd_dvd_of_mem hd))
  obtain ⟨a, m, hm, he⟩ := Nat.exists_eq_two_pow_mul_odd h0
  have hm1 : m = 1 := by
    by_contra h
    obtain ⟨p, hp, hpm⟩ := Nat.exists_prime_and_dvd h
    have hp2 : p ≠ 2 := by
      rintro rfl
      rw [Nat.odd_iff] at hm
      omega
    obtain ⟨k, hk, hkd, hpk⟩ := exists_odd_choose_not_dvd hd0 hp (hp.odd_of_ne_two hp2)
    apply hpk
    apply dvd_trans _ (Nat.setGcd_dvd_of_mem (hc k hk hkd))
    rw [he]
    exact dvd_mul_of_dvd_right hpm _
  rw [hm1, mul_one] at he
  exact ⟨a, he⟩

/-- With just one starting dimension, one round of odd binomial coefficients
followed by sums gives all large dimensions allowed by the powers of two
dividing the starting dimension. The threshold depends on that dimension alone. -/
theorem odd_choose_tail {d : ℕ} (hd : d ≠ 0) :
    ∃ N : ℕ, ∀ n ≥ N,
      n ∈ AddSubmonoid.closure {x | ∃ k, Odd k ∧ k ≤ d ∧ x = d.choose k} ↔
        ∀ a : ℕ, 2 ^ a ∣ d → 2 ^ a ∣ n := by
  let S := {x | ∃ k, Odd k ∧ k ≤ d ∧ x = d.choose k}
  obtain ⟨a, he⟩ := gcd_of_odd_choose_subset (S := S) hd
    (fun k hk hkd => ⟨k, hk, hkd, rfl⟩)
  obtain ⟨N, hN⟩ := Nat.exists_mem_closure_of_ge S
  refine ⟨N, fun n hn => ⟨fun h b hb => ?_, fun h => hN n hn ?_⟩⟩
  · apply dvd_trans _ (Nat.setGcd_dvd_of_mem_closure h)
    apply Nat.dvd_setGcd_iff.mpr
    rintro _ ⟨_, hk, _, rfl⟩
    exact two_pow_dvd_choose hb hk
  · have hmem : d ∈ S := ⟨1, odd_one, Nat.pos_of_ne_zero hd, (Nat.choose_one_right d).symm⟩
    rw [he]
    exact h a (he ▸ Nat.setGcd_dvd_of_mem hmem)

/-- Even without direct sums, closure under odd exterior powers makes the gcd
a power of two. The exponent is the least 2-adic order of a nonzero member. -/
theorem dyadic_gcd {S : Set ℕ} (hne : ∃ d ∈ S, d ≠ 0)
    (hc : ∀ d ∈ S, ∀ k, Odd k → d.choose k ∈ S) :
    ∃ a : ℕ, Nat.setGcd S = 2 ^ a ∧ ∃ m, Odd m ∧ 2 ^ a * m ∈ S := by
  obtain ⟨d, hd, hd0⟩ := hne
  obtain ⟨a, he⟩ := gcd_of_odd_choose_subset (S := S) hd0 (fun k hk _ => hc d hd k hk)
  refine ⟨a, he, ?_⟩
  by_contra! h
  have hdiv : 2 ^ a * 2 ∣ Nat.setGcd S := by
    apply Nat.dvd_setGcd_iff.mpr
    intro n hn
    obtain ⟨r, rfl⟩ : 2 ^ a ∣ n := he ▸ Nat.setGcd_dvd_of_mem hn
    apply Nat.mul_dvd_mul_left
    by_contra h2
    exact h r (Nat.odd_iff.mpr (by omega)) hn
  rw [he] at hdiv
  have := Nat.le_of_dvd (by positivity) hdiv
  have : 0 < 2 ^ a := by positivity
  omega

/-- A nontrivial additive submonoid closed under odd binomial coefficients
has exactly the multiples of a power of two from some point on. -/
theorem dyadic_tail (S : AddSubmonoid ℕ) (hne : ∃ d ∈ S, d ≠ 0)
    (hc : ∀ d ∈ S, ∀ k, Odd k → d.choose k ∈ S) :
    ∃ a : ℕ, (∀ d ∈ S, 2 ^ a ∣ d) ∧ (∃ m, Odd m ∧ 2 ^ a * m ∈ S) ∧
      ∃ N : ℕ, ∀ d ≥ N, d ∈ S ↔ 2 ^ a ∣ d := by
  obtain ⟨a, he, hm⟩ := dyadic_gcd (S := S) hne hc
  have hd : ∀ d ∈ S, 2 ^ a ∣ d := Nat.dvd_setGcd_iff.mp (dvd_of_eq he.symm)
  obtain ⟨N, hN⟩ := Nat.exists_mem_closure_of_ge S
  refine ⟨a, hd, hm, N, fun d h => ⟨hd d, fun hdvd => ?_⟩⟩
  exact (AddSubmonoid.closure_le.mpr (Set.Subset.rfl : (S : Set ℕ) ⊆ S))
    (hN d h (he.symm ▸ hdvd))

end RankFour.Signed
