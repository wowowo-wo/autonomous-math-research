import RankFour.Dyadic
import RankFour.SignedExterior
import RankFour.SignedSum

/-! Eventual divisibility for dimensions of solutions of signed word systems. -/

namespace RankFour.Signed

variable {α β : Type} {W : β → FreeGroup α} {neg : β → Bool} {d : ℕ}

section Field
variable {K : Type} [Field K]

/-- When a nonzero solution exists, the least 2-adic order among its
possible dimensions determines the entire tail of the dimension set. -/
theorem Solvable.dyadic_tail (h : Solvable W neg K d) (hd : d ≠ 0) :
    ∃ a : ℕ, (∀ n, Solvable W neg K n → 2 ^ a ∣ n) ∧
      (∃ m, Odd m ∧ Solvable W neg K (2 ^ a * m)) ∧
      ∃ N : ℕ, ∀ n ≥ N, Solvable W neg K n ↔ 2 ^ a ∣ n := by
  let S : AddSubmonoid ℕ :=
    { carrier := {n | Solvable W neg K n}
      zero_mem' := Solvable.zero
      add_mem' := Solvable.add }
  exact Signed.dyadic_tail S ⟨d, h, hd⟩ (fun _ g _ hk => Solvable.choose g hk)

/-- An odd-dimensional solution already implies solvability at every size. -/
theorem Solvable.all_of_odd (h : Solvable W neg K d) (hd : Odd d) (n : ℕ) :
    Solvable W neg K n := by
  have one := h.choose hd
  rw [Nat.choose_self] at one
  induction n with
  | zero => exact Solvable.zero
  | succ n ih => exact ih.add one

end Field

variable {K : Type} [RCLike K]

/-- The same conclusion holds when every generator is required to be unitary. -/
theorem UnitarySolvable.dyadic_tail (h : UnitarySolvable W neg K d) (hd : d ≠ 0) :
    ∃ a : ℕ, (∀ n, UnitarySolvable W neg K n → 2 ^ a ∣ n) ∧
      (∃ m, Odd m ∧ UnitarySolvable W neg K (2 ^ a * m)) ∧
      ∃ N : ℕ, ∀ n ≥ N, UnitarySolvable W neg K n ↔ 2 ^ a ∣ n := by
  let S : AddSubmonoid ℕ :=
    { carrier := {n | UnitarySolvable W neg K n}
      zero_mem' := UnitarySolvable.zero
      add_mem' := UnitarySolvable.add }
  exact Signed.dyadic_tail S ⟨d, h, hd⟩ (fun _ g _ hk => UnitarySolvable.choose g hk)

theorem UnitarySolvable.all_of_odd (h : UnitarySolvable W neg K d) (hd : Odd d) (n : ℕ) :
    UnitarySolvable W neg K n := by
  have one := h.choose hd
  rw [Nat.choose_self] at one
  induction n with
  | zero => exact UnitarySolvable.zero
  | succ n ih => exact ih.add one

/-- Every sum of odd exterior dimensions preserves solvability. -/
theorem solvable_of_odd_choose_sum {n : ℕ}
    (h : n ∈ AddSubmonoid.closure {x | ∃ k, Odd k ∧ k ≤ d ∧ x = d.choose k})
    (W : β → FreeGroup α) (neg : β → Bool) :
    (∀ (F : Type) [Field F], Solvable W neg F d → Solvable W neg F n) ∧
    (∀ (F : Type) [RCLike F], UnitarySolvable W neg F d → UnitarySolvable W neg F n) := by
  constructor
  · intro F _ sol
    exact AddSubmonoid.closure_induction (motive := fun x _ => Solvable W neg F x)
      (by rintro _ ⟨k, hk, _, rfl⟩; exact sol.choose hk)
      Solvable.zero (fun _ _ _ _ => Solvable.add) h
  · intro F _ sol
    exact AddSubmonoid.closure_induction (motive := fun x _ => UnitarySolvable W neg F x)
      (by rintro _ ⟨k, hk, _, rfl⟩; exact sol.choose hk)
      UnitarySolvable.zero (fun _ _ _ _ => UnitarySolvable.add) h

/-- Starting with any solution in dimension d, the same threshold works
simultaneously for all fields, both unitary models and all presentations. -/
theorem uniform_dyadic_tail (hd : d ≠ 0) :
    ∃ N : ℕ, ∀ n ≥ N, (∀ a : ℕ, 2 ^ a ∣ d → 2 ^ a ∣ n) →
      ∀ {α β : Type} (W : β → FreeGroup α) (neg : β → Bool),
        (∀ (F : Type) [Field F], Solvable W neg F d → Solvable W neg F n) ∧
        (∀ (F : Type) [RCLike F], UnitarySolvable W neg F d → UnitarySolvable W neg F n) := by
  obtain ⟨N, hN⟩ := odd_choose_tail hd
  exact ⟨N, fun n hn hv _ _ => solvable_of_odd_choose_sum ((hN n hn).mpr hv)⟩

end RankFour.Signed
