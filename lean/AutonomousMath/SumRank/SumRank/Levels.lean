import SumRank.LevelsSquare
import SumRank.TournamentSharp

/-! # Exponential lower bound for the sum product of a space with itself -/

namespace SumRank
noncomputable section
open Levels

/-- A uniform bound on the test order for a square must allow
exponential growth in the test order for the product with a line.
The constructed metric is unbounded and has finite balls. -/
theorem exponential_square (m : ℕ) (hm : 1 ≤ m) :
    let r := ⌊(2+Real.sqrt 2)*m + 1/2⌋₊
    ∃ d : Point (2^m) → Point (2^m) → ℝ,
      Metric d ∧ Unbounded d ∧ (∀ x R, Set.Finite {y | d x y ≤ R}) ∧
      Lists d (2*r+5) 0 ∧ JL (sumDist d lineDist) (2*r+5) 0 ∧
      ∀ n ≤ 2^m, ∀ B, ¬ JL (sumDist d d) n B := by
  obtain ⟨A,vals,diag,pair,bound,_⟩ := tournament_sharp m hm
  rw [corner_floor] at bound
  have o : Orientation A := ⟨diag,vals,pair⟩
  have size : 0 < 2^m := Nat.pow_pos (by decide)
  exact ⟨dist A,example_of_orientation o size (bound _ (Nat.lt_succ_self _))⟩

end
end SumRank
