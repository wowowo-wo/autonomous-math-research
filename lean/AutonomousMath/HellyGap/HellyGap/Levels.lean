import Std

/-! # The levels where one direction of the square grid is deleted

In coordinates `x = u - v` and `y = u + v`, the marked levels are 6, 14,
30, … . We encode the number of marked levels below or at a height
recursively. The third coordinate is `x + rise y`, where `rise` increases
by two at each marked level.
-/

namespace HellyGap

/-- The first `k` marks occur through level `edgeLevel k`. For `k = 0`
this is the auxiliary level 2 below the first mark. -/
def edgeLevel (k : Nat) : Nat := 4 * 2^k - 2

/-- Top row of the finite triangle. -/
def top (k : Nat) : Nat := edgeLevel k + 1

/-- Count the marked levels, undoing the map `n ↦ 2n+2`. -/
def marks (n : Nat) : Nat :=
  if n < 6 then 0 else marks ((n - 2) / 2) + 1
termination_by n
decreasing_by omega

theorem edgeLevel_succ (k : Nat) : edgeLevel (k+1) = 2 * edgeLevel k + 2 := by
  have h : 0 < (2:Nat)^k := Nat.pow_pos (by decide)
  unfold edgeLevel
  rw [Nat.pow_succ]
  omega

theorem edgeLevel_lower (k : Nat) : 2 * k + 2 ≤ edgeLevel k := by
  induction k with
  | zero => decide
  | succ k ih => rw [edgeLevel_succ]; omega

theorem top_lower (k : Nat) : 2 * k + 3 ≤ top k := by
  have := edgeLevel_lower k
  unfold top
  omega

theorem top_odd (k : Nat) : top k % 2 = 1 := by
  unfold top edgeLevel
  have h : 0 < (2:Nat)^k := Nat.pow_pos (by decide)
  omega

theorem marks_mono {a b : Nat} (h : a ≤ b) : marks a ≤ marks b := by
  rw [marks.eq_1 a, marks.eq_1 b]
  split
  · omega
  split
  · omega
  exact Nat.succ_le_succ (marks_mono (a := (a-2)/2) (b := (b-2)/2) (by omega))
termination_by a
decreasing_by omega

theorem marks_doubled (y : Nat) (h : 2 ≤ y) :
    marks (2*y+2) = marks y + 1 := by
  rw [marks.eq_1 (2*y+2), ite_eq_right (by omega), show (2*y+2-2)/2 = y by omega]

theorem marks_double_bound (y : Nat) : marks (2*y+1) ≤ marks y + 1 := by
  by_cases h : 2 ≤ y
  · have hm := marks_mono (show 2*y+1 ≤ 2*y+2 by omega)
    rw [marks_doubled y h] at hm
    exact hm
  rw [marks.eq_1 (2*y+1), ite_eq_left (by omega)]
  omega

theorem marks_even (y : Nat) (hy : y % 2 = 0) : marks (y+1) = marks y := by
  rw [marks.eq_1 (y+1), marks.eq_1 y]
  split
  · rw [ite_eq_left (by omega)]
  rw [ite_eq_right (by omega), show (y+1-2)/2 = (y-2)/2 by omega]

theorem marks_top (k : Nat) : marks (top k) = k := by
  have hv : edgeLevel k % 2 = 0 := by
    have := top_odd k
    unfold top at this
    omega
  rw [top, marks_even _ hv]
  clear hv
  induction k with
  | zero => rw [edgeLevel, marks, ite_eq_left (by decide)]
  | succ k ih =>
    have := edgeLevel_lower k
    rw [edgeLevel_succ, marks_doubled _ (by omega), ih]

theorem marks_lipschitz {a b : Nat} (h : a ≤ b) : marks b + a ≤ marks a + b := by
  induction b with
  | zero => have := Nat.eq_zero_of_le_zero h; subst a; omega
  | succ b ih =>
    by_cases he : a = b+1
    · subst a; omega
    have hm := marks_mono (show b+1 ≤ 2*b+1 by omega)
    have hd := marks_double_bound b
    have := ih (by omega)
    omega

/-- Twice the number of marks through height `y`. -/
def rise (y : Int) : Int := 2 * (marks y.toNat : Int)

theorem rise_mono {a b : Int} (h : a ≤ b) : rise a ≤ rise b := by
  have := marks_mono (show a.toNat ≤ b.toNat by omega)
  unfold rise
  omega

theorem rise_lipschitz {a b : Int} (h : a ≤ b) : rise b ≤ rise a + 2 * (b-a) := by
  have := marks_lipschitz (show a.toNat ≤ b.toNat by omega)
  unfold rise
  omega

theorem rise_step (y : Int) : rise (y+1) = rise y ∨ rise (y+1) = rise y + 2 := by
  have := rise_mono (show y ≤ y+1 by omega)
  have h := rise_lipschitz (show y ≤ y+1 by omega)
  unfold rise at *
  omega

theorem rise_even {y : Int} (h : 0 ≤ y) (he : y % 2 = 0) : rise (y+1) = rise y := by
  have := marks_even y.toNat (by omega)
  unfold rise
  rw [show (y+1).toNat = y.toNat+1 by omega, this]

theorem rise_double_bound {y : Int} (h : 0 ≤ y) : rise (2*y+1) ≤ rise y + 2 := by
  have := marks_double_bound y.toNat
  unfold rise
  rw [show (2*y+1).toNat = 2*y.toNat+1 by omega]
  omega

theorem rise_top (k : Nat) : rise (top k) = 2 * k := by
  simp only [rise, Int.toNat_natCast, marks_top]

theorem rise_zero : rise 0 = 0 := by
  have h0 : marks 0 = 0 := by rw [marks, ite_eq_left (by decide)]
  rw [rise, show (0:Int).toNat = 0 by rfl, h0]
  rfl

/-- At heights available to a candidate center, at most `h` levels
are marked. This avoids logarithms in the lower bound. -/
theorem rise_low (h : Nat) : rise (3 * (h : Int) + 2) ≤ 2 * h := by
  induction h with
  | zero =>
    have h2 : marks 2 = 0 := by rw [marks, ite_eq_left (by decide)]
    change 2 * (marks 2 : Int) ≤ 0
    rw [h2]
    decide
  | succ h ih =>
    have ha := rise_double_bound (y := 3 * (h : Int) + 2) (by omega)
    have hb := rise_mono (a := 3 * ((h+1 : Nat) : Int) + 2)
      (b := 2 * (3 * (h : Int) + 2) + 1) (by omega)
    omega

end HellyGap
