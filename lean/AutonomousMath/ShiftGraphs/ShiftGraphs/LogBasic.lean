import ShiftGraphs.Basic
import Mathlib.Logic.Function.Iterate

/-! # The iterated logarithm on natural palette sizes -/

namespace ShiftGraphs

theorem tower_strictMono : StrictMono tower := by
  apply strictMono_nat_of_lt_succ
  intro n
  rw [tower]
  exact Nat.lt_two_pow_self

theorem tower_mono : Monotone tower := tower_strictMono.monotone

theorem tower_ge (n : ℕ) : n + 1 ≤ tower n := by
  induction n with
  | zero => exact Nat.le_refl 1
  | succ n ih => exact Nat.succ_le_of_lt (ih.trans_lt (tower_strictMono (Nat.lt_succ_self n)))

private theorem tower_exists (x : ℕ) : ∃ t, x ≤ tower t :=
  ⟨x, (Nat.le_succ x).trans (tower_ge x)⟩

/-- Least height of a binary tower that covers the palette.
Both zero and one have height zero. -/
noncomputable def logstar (x : ℕ) : ℕ := Nat.find (tower_exists x)

variable {x y k t : ℕ}

theorem le_tower_iff : x ≤ tower t ↔ logstar x ≤ t :=
  ⟨Nat.find_min' (tower_exists x),
    fun h => (Nat.find_spec (tower_exists x)).trans (tower_mono h)⟩

theorem le_tower_logstar (x : ℕ) : x ≤ tower (logstar x) :=
  le_tower_iff.mpr le_rfl

theorem logstar_mono : Monotone logstar :=
  fun _ y h => le_tower_iff.mp (h.trans (le_tower_logstar y))

theorem logstar_tower (t : ℕ) : logstar (tower t) = t :=
  le_antisymm (le_tower_iff.mp le_rfl)
    (tower_strictMono.le_iff_le.mp (le_tower_logstar _))

theorem logstar_le (x : ℕ) : logstar x ≤ x :=
  le_tower_iff.mp ((Nat.le_succ x).trans (tower_ge x))

private theorem sq_le_two_pow {m : ℕ} (hm : 4 ≤ m) : m * m ≤ 2 ^ m := by
  induction m, hm using Nat.le_induction with
  | base => decide
  | succ m hm ih =>
    rw [Nat.pow_succ, Nat.succ_mul, Nat.mul_succ]
    have := Nat.mul_le_mul_right m hm
    omega

private theorem mul_tower (ht : 2 ≤ t) (hx : x ≤ tower t) (hy : y ≤ tower t) :
    x * y ≤ tower (t + 1) := by
  have h4 : 4 ≤ tower t := (show 4 ≤ tower 2 by decide).trans (tower_mono ht)
  rw [tower]
  exact (Nat.mul_le_mul hx hy).trans (sq_le_two_pow h4)

theorem lsmul {x y : ℕ} : logstar (x * y) ≤ max (logstar x) (logstar y) + 3 := by
  apply le_tower_iff.mp
  exact mul_tower (by omega) (le_tower_iff.mpr (by omega)) (le_tower_iff.mpr (by omega))

theorem lspow {x k : ℕ} : logstar (x ^ k) ≤ logstar x + k + 2 := by
  induction k with
  | zero =>
    rw [Nat.pow_zero]
    exact (logstar_le 1).trans (by omega)
  | succ k ih =>
    rw [Nat.pow_succ, show logstar x + k.succ + 2 = logstar x + k + 2 + 1 by omega]
    exact le_tower_iff.mp (mul_tower (by omega) (le_tower_iff.mpr ih)
      (le_tower_iff.mpr (by omega)))

theorem lsiterate {x k : ℕ} :
    logstar (Nat.iterate (fun u : ℕ => 2 ^ u) k x) ≤ logstar x + k := by
  induction k with
  | zero => exact le_rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    apply le_tower_iff.mp
    rw [Nat.add_succ, tower]
    exact Nat.pow_le_pow_right (by decide) (le_tower_iff.mpr ih)

end ShiftGraphs
