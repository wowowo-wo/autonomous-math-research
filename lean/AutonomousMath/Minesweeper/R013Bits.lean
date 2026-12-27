import R013P14
namespace P14
def pack (f : Nat → Bool) : Nat → Nat
  | 0 => 0
  | n+1 => 2 * pack (fun i => f (i+1)) n + (f 0).toNat
theorem pack_lt (f : Nat → Bool) (n : Nat) : pack f n < 2^n := by
  induction n generalizing f with
  | zero => simp [pack]
  | succ n ih =>
    have := ih (fun i => f (i+1))
    rw [pack,pow_succ]
    cases f 0 <;> simp <;> omega
theorem pack_bit (f : Nat → Bool) (n i : Nat) :
    (pack f n).testBit i = (decide (i < n) && f i) := by
  induction n generalizing f i with
  | zero => simp [pack]
  | succ n ih =>
    rw [pack]
    cases i with
    | zero =>
      rw [Nat.testBit_zero]
      cases f 0 <;> simp <;> omega
    | succ i =>
      rw [Nat.testBit_succ]
      have h : ∀ a : Nat, (2*a+(f 0).toNat)/2 = a := by
        intro a
        cases f 0 <;> simp <;> omega
      rw [h,ih]
      simp
def board (M : Finset Pt) (p : Pt) :=
  pack (fun i => decide ((p.1 + (↑(i%5) : ℤ) - 2, p.2 + (↑(i/5) : ℤ) - 2) ∈ M)) 25
end P14
