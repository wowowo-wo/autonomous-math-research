import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic.Linarith

/-! # Single linkage via cuts -/

namespace RobustWeights
noncomputable section
open scoped Classical
variable {X : Type*}

structure Metric (d : X → X → ℝ) : Prop where
  nn : ∀ x y, 0 ≤ d x y
  diag : ∀ x, d x x = 0
  symm : ∀ x y, d x y = d y x
  tri : ∀ x y z, d x z ≤ d x y + d y z

def Link (d : X → X → ℝ) (t : ℝ) (x y : X) : Prop :=
  ∀ S : Set X, x ∈ S → y ∉ S → ∃ a ∈ S, ∃ b ∉ S, d a b ≤ t

variable [Fintype X]

def block (d : X → X → ℝ) (t : ℝ) (x : X) :=
  Finset.univ.filter (Link d t x)

def part (d : X → X → ℝ) (x : X) (t : ℝ) : ℝ :=
  ((block d t x).card : ℝ)⁻¹

def mass (d : X → X → ℝ) (t : ℝ) : ℝ := ∑ x, part d x t

def Stop (d : X → X → ℝ) (a T : ℝ) : Prop :=
  (∃ x y, Link d T x y ∧ a ≤ T + d x y) ∧
  (∀ t < T, ∀ x y, Link d t x y → t + d x y < a)

end
end RobustWeights
