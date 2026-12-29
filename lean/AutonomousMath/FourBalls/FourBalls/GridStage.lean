import FourBalls.Basic
import Mathlib.Tactic.Ring

/-! # The three incoming constraints at a grid vertex -/

namespace FourBalls.Grid
noncomputable section
variable {X : Type*} [PseudoMetricSpace X]

abbrev Map (X : Type*) := ℕ → ℕ → ℕ → X

/-- At a new vertex we keep upper bounds to the four terminals and
to each immediate predecessor that is present. -/
structure Fit (a b c d : X) (s l E F : ℝ) (f : Map X) (i j k : ℕ) (v : X) : Prop where
  label : Meets a b c d
    (i*l+j*l+k*l) (2*s+i*l-j*l-k*l) (2*s+j*l-i*l-k*l) (2*s+k*l-i*l-j*l) v F
  px : 0 < i → dist v (f (i-1) j k) ≤ l + E
  py : 0 < j → dist v (f i (j-1) k) ≤ l + E
  pz : 0 < k → dist v (f i j (k-1)) ≤ l + E

def Layer (a b c d : X) (s l E F : ℝ) (q n : ℕ) (f : Map X) : Prop :=
  ∀ i j k, i ≤ q → j ≤ q → k ≤ q → i+j+k ≤ n → Fit a b c d s l E F f i j k (f i j k)

/-- Use the even corner with zero in a given coordinate when the
corresponding predecessor does not exist. -/
def source (i : ℕ) (b p : X) := if i = 0 then b else p
def radius (i : ℕ) (R D : ℝ) := if i = 0 then R else D

theorem radius_nn (i : ℕ) {R D : ℝ} (hr : 0 ≤ R) (hd : 0 ≤ D) : 0 ≤ radius i R D := by
  unfold radius
  split <;> assumption

variable {i j : ℕ} {b c p r v : X} {B C D : ℝ}

/-- Two predecessors reach a common predecessor, while a corner and
a predecessor use the label estimate from the previous layer. -/
theorem pair (w : X) (bc : dist b c ≤ B + C)
    (pc : 0 < i → dist p c ≤ D + C) (rb : 0 < j → dist r b ≤ D + B)
    (pw : 0 < i → 0 < j → dist p w ≤ D)
    (rw' : 0 < i → 0 < j → dist r w ≤ D) :
    dist (source i b p) (source j c r) ≤ radius i B D + radius j C D := by
  by_cases hi : i = 0
  · by_cases hj : j = 0
    · simpa [source, radius, hi, hj] using bc
    simp only [source, radius, hi, hj, ite_true, ite_false]
    rw [dist_comm, add_comm]
    exact rb (Nat.pos_of_ne_zero hj)
  by_cases hj : j = 0
  · simpa [source, radius, hi, hj] using pc (Nat.pos_of_ne_zero hi)
  simp only [source, radius, hi, hj, ite_false]
  have ip := Nat.pos_of_ne_zero hi
  have jp := Nat.pos_of_ne_zero hj
  apply (dist_triangle _ w _).trans
  rw [dist_comm w]
  exact add_le_add (pw ip jp) (rw' ip jp)

theorem edge {h : ℝ} (hit : dist v (source i b p) ≤ radius i B D + h) (hi : 0 < i) :
    dist v p ≤ D + h := by
  simpa [source, radius, hi.ne'] using hit

theorem label {h l E F R : ℝ} (he : 0 ≤ E)
    (hit : dist v (source i b p) ≤ radius i (R + F) (l + E) + h)
    (pred : 0 < i → dist p b ≤ R - l + F) :
    dist v b ≤ R + (F + (E + h)) := by
  by_cases hi : i = 0
  · simp only [source, radius, hi, ite_true] at hit
    linarith
  have ip := Nat.pos_of_ne_zero hi
  linarith only [edge hit ip, dist_triangle v p b, pred ip]

theorem first {h l E F R : ℝ} (hit : dist v (source i b p) ≤ radius i B (l + E) + h)
    {a : X} (hi : 0 < i) (pred : dist p a ≤ R - l + F) :
    dist v a ≤ R + (F + (E + h)) := by
  linarith only [edge hit hi, dist_triangle v p a, pred]

theorem back {i : ℕ} (hi : 0 < i) (l : ℝ) : ((i-1 : ℕ) : ℝ)*l = i*l-l := by
  rw [Nat.cast_sub hi, Nat.cast_one, sub_mul, one_mul]

end
end FourBalls.Grid
