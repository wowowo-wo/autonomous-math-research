import Std

namespace Strand
def total (a : Nat → Int) (t : Nat) : Nat → Int
  | 0 => 0
  | n+1 => total a t n + a (t+n)

theorem upper (a : Nat → Int) (h : ∀ t, a t ≤ 1) (t n : Nat) :
    total a t n ≤ (n : Int) := by
  induction n with
  | zero => simp [total]
  | succ n ih => rw [total]; have := h (t+n); omega

theorem nonpos (a : Nat → Int) (h : ∀ t, a t ≤ 0) (t n : Nat) :
    total a t n ≤ 0 := by
  induction n with
  | zero => simp [total]
  | succ n ih => rw [total]; have := h (t+n); omega

theorem shift (a : Nat → Int) (t n : Nat) :
    total a t (n+1) = a t + total a (t+1) n := by
  induction n with
  | zero => simp [total]
  | succ n ih =>
    rw [total, ih, show total a (t+1) (n+1) = total a (t+1) n + a (t+1+n) from rfl]
    rw [show t + (n+1) = t+1+n by omega]; omega

def pending (a : Nat → Int) (t : Nat) : Int :=
  (if a t = 1 then 1 else 0) + (if a (t+1) = 1 then 1 else 0)

theorem cancel (a : Nat → Int) (h : ∀ t, a t ≤ 1)
    (pair : ∀ t, a t = 1 → a (t+2) = -1) (n : Nat) :
    total a 2 n ≤ pending a n - pending a 0 := by
  induction n with
  | zero => simp [total]
  | succ n ih =>
    rw [total, show 2+n = n+2 by omega]
    have hn := h (n+2)
    have hp := pair n
    unfold pending at *
    rw [show n+1+1 = n+2 by omega]
    by_cases he : a n = 1
    · have := hp he
      rw [ite_eq_left he] at ih
      rw [ite_eq_right (show a (n+2) ≠ 1 by omega)]
      omega
    · rw [ite_eq_right he] at ih
      by_cases he2 : a (n+2) = 1
      · rw [ite_eq_left he2]; omega
      · rw [ite_eq_right he2]; omega

-- Direction is chosen so the reported drift d is positive.
-- f and b are front and back. w is a strand straight just before
-- a use of the forced outward turn on a single straight input.
theorem obstruction (p : Nat) (d : Int) (f b w : Nat → Int)
    (pos : 0 < d) (hf : ∀ t, f t ≤ 1) (hb : ∀ t, b t ≤ 1) (hw : ∀ t, w t ≤ 1)
    (df : ∀ t, total f t p = d) (db : total b 2 p = d)
    (dw : ∀ t, total w t p = d)
    (period : ∀ t, b (t+p) = b t)
    (forced : ∃ t, w t = 0)
    (dichotomy : (∀ t, f t = 1 → f (t+1) = 1) ∨
       (∀ t, b t = 1 → b (t+1) = 0))
    (outward : ∀ t, b t = 1 → b (t+1) = 0 → b (t+2) = -1) : False := by
  rcases dichotomy with lock | rest
  · have ex : ∃ t, f t = 1 := by
      apply Classical.byContradiction
      intro hn
      have h0 : ∀ t, f t ≤ 0 := by
        intro t
        have ht : f t ≠ 1 := fun h => hn ⟨t,h⟩
        have := hf t
        omega
      have := nonpos f h0 0 p
      rw [df] at this
      omega
    obtain ⟨s,hs⟩ := ex
    have all : ∀ n, f (s+n) = 1 := by
      intro n
      induction n with
      | zero => exact hs
      | succ n ih => exact lock (s+n) ih
    have full : ∀ n, total f s n = (n : Int) := by
      intro n
      induction n with
      | zero => simp [total]
      | succ n ih => rw [total,ih,all]; omega
    obtain ⟨t,ht⟩ := forced
    have hp := full p
    rw [df] at hp
    cases p with
    | zero => omega
    | succ n =>
      have hu := upper w hw (t+1) n
      have hw' := dw t
      rw [shift,ht] at hw'
      omega
  · have paired : ∀ t, b t = 1 → b (t+2) = -1 :=
      fun t h => outward t h (rest t h)
    have hh := cancel b hb paired p
    have h0 : b p = b 0 := by simpa using period 0
    have h1 : b (p+1) = b 1 := by simpa [Nat.add_comm] using period 1
    have eq : pending b p = pending b 0 := by simp [pending,h0,h1]
    rw [eq, db] at hh
    omega
#print axioms obstruction
end Strand
