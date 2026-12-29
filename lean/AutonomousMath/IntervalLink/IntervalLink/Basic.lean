import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith

/-! # Single linkage on every interval of an ordered metric space -/
namespace IntervalLink
variable {V : Type*}

structure Metric (d : V → V → ℝ) : Prop where
  nonneg : ∀ x y, 0 ≤ d x y
  refl : ∀ x, d x x = 0
  pos : ∀ x y, x ≠ y → 0 < d x y
  symm : ∀ x y, d x y = d y x
  tri : ∀ x y z, d x z ≤ d x y + d y z

variable [LinearOrder V]

/-- The endpoints of every edge of length at most the threshold have the
same color. Quantifying over all binary colorings tests connectivity. -/
def ConstantOn (d : V → V → ℝ) (E : Finset (V × V)) (x y : V) (t : ℝ) (c : V → Prop) : Prop :=
  ∀ a b, (a,b) ∈ E → a ∈ Set.Icc x y → b ∈ Set.Icc x y → d a b ≤ t → (c a ↔ c b)

/-- An edge can be stored in either orientation. -/
def Serves (d : V → V → ℝ) (E : Finset (V × V)) (q : ℝ) : Prop :=
  ∀ x y, x < y → ∀ c : V → Prop, ConstantOn d E x y (q * d x y) c → (c x ↔ c y)

def Forced (d : V → V → ℝ) (q : ℝ) (x y : V) : Prop :=
  x < y ∧ ∀ E : Finset (V × V), Serves d E q → (x,y) ∈ E ∨ (y,x) ∈ E

end IntervalLink
