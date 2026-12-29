import SumRank.TournamentCorner
import Mathlib.Analysis.Real.Sqrt

/-! # Rounding the corner bound to the nearest integer -/

namespace SumRank
open Finset
open scoped Classical
noncomputable section

theorem corner_round (m : ℕ) :
    let s := ⌊Real.sqrt 2*m + 1/2⌋₊
    2*m*m ≤ s*(s+1) := by
  let s := ⌊Real.sqrt 2*m + 1/2⌋₊
  have next : Real.sqrt 2*m + 1/2 < (s:ℝ) + 1 := Nat.lt_floor_add_one _
  have rounded : Real.sqrt 2*m < (s:ℝ) + 1/2 := by linarith only [next]
  have sq : (Real.sqrt 2*m)^2 < ((s:ℝ) + 1/2)^2 := sq_lt_sq' (by
    have lo : 0 ≤ Real.sqrt 2*m := by positivity
    linarith only [lo,Nat.cast_nonneg (α := ℝ) s]) rounded
  rw [mul_pow,Real.sq_sqrt (by norm_num)] at sq
  have tight : (2:ℝ)*m*m < (s:ℝ)*(s+1)+1 := by linarith only [sq]
  exact Nat.le_of_lt_succ (show 2*m*m < s*(s+1)+1 by exact_mod_cast tight)

theorem corner_floor (m : ℕ) :
    2*m + ⌊Real.sqrt 2*m + 1/2⌋₊ = ⌊(2+Real.sqrt 2)*m + 1/2⌋₊ := by
  have h : 0 ≤ Real.sqrt 2*m + 1/2 := by positivity
  rw [Nat.add_comm,← Nat.floor_add_natCast h]
  push_cast
  congr 1
  ring

theorem tournament_sharp (m : ℕ) (hm : 1 ≤ m) :
    ∃ A : Fin (2^m) → Fin (2^m) → ℝ,
      (∀ i j, A i j = 0 ∨ A i j = -1) ∧
      (∀ i, A i i = 0) ∧
      (∀ i j, i ≠ j → A i j + A j i = -1) ∧
      (∀ r, 2*m + ⌊Real.sqrt 2*m + 1/2⌋₊ < r → ¬ Minor A r 0) ∧
      Gap (fun i j => A i j + A j i) 0 :=
  tournament_corner m _ hm (corner_round m)

end
end SumRank
