import HellyGap.ExceptionalMajority

/-! # The number of balls

The bound is stated using integer powers. For a family of `m ≥ 3`
balls, take `n = ⌈log_{3/2}(m-1)⌉` or any smaller exponent satisfying
`(m-3)*2^n < 3^n`.
-/

namespace HellyGap

variable {V I : Type} {G : SimpleGraph V} {T J n : ℕ}

/-- Each application of majority reduces the excess over two additional
constraints by at least a factor of three halves, rounding down. -/
theorem Majority.small_count (hg : G.Connected) (tr : ThreeBalls G T) (eq : EqualRadius G J)
    (x : I → V) (r : I → ℕ) (z : V) (b : ℕ) (lo : ∀ i, b ≤ r i)
    (hz : ∀ i, G.dist z (x i) ≤ b+r i)
    (comp : ∀ i j, G.dist (x i) (x j) ≤ r i+r j) (n m : ℕ)
    (count : m*2^n < 3^n) :
    Small G x r z b (T+n*(2*T+J)) (m+2) := by
  induction n generalizing m with
  | zero =>
    simp only [Nat.pow_zero, Nat.mul_one] at count
    rw [show m = 0 by omega]
    simpa using small_two tr x r z b hz comp
  | succ n ih =>
    have size : (2*m/3)*2^n < 3^n := by
      rw [Nat.pow_succ, Nat.pow_succ, ← Nat.mul_assoc] at count
      have h := Nat.mul_le_mul_right (2^n) (by omega : 3*(2*m/3) ≤ 2*m)
      rw [Nat.mul_assoc, Nat.mul_assoc] at h
      omega
    rw [Nat.succ_mul, ← Nat.add_assoc]
    exact (ih _ size).grow hg tr eq lo (by omega)

/-- A compatible family needs at most `n` majority steps when the
number of constraints beyond the first three is less than `(3/2)^n`. -/
theorem count_bound [Fintype I] (hg : G.Connected) (tr : ThreeBalls G T)
    (eq : EqualRadius G J) (x : I → V) (r : I → ℕ)
    (comp : ∀ i j, G.dist (x i) (x j) ≤ r i+r j)
    (count : (Fintype.card I - 3)*2^n < 3^n) :
    ∃ p, ∀ i, G.dist (x i) p ≤ r i + (T + n*(2*T+J)) := by
  classical
  by_cases hi : Nonempty I
  · obtain ⟨i, _, min⟩ := Finset.univ.exists_min_image r Finset.univ_nonempty
    have lo (j : I) : r i ≤ r j := min j (Finset.mem_univ _)
    have A := Majority.small_count hg tr eq x r (x i) (r i) lo (comp i) comp _ _ count
    have size : (Finset.univ.erase i).card ≤ Fintype.card I - 3 + 2 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
      omega
    obtain ⟨p, hp, good⟩ := A _ size
    refine ⟨p, fun j => ?_⟩
    by_cases same : j = i
    · exact same.symm ▸ hp
    exact good j (Finset.mem_erase.mpr ⟨same, Finset.mem_univ _⟩)
  obtain ⟨p⟩ := hg.nonempty
  exact ⟨p, fun i => (hi ⟨i⟩).elim⟩

end HellyGap
