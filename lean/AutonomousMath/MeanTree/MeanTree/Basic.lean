import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Weighted finite similarities -/

namespace MeanTree
open scoped Classical
noncomputable section

abbrev Kernel (X : Type) := X → X → ℝ

variable {X : Type}

structure Similar (s : Kernel X) (b : ℝ) : Prop where
  symm : ∀ x y, s x y = s y x
  nn : ∀ x y, 0 ≤ s x y
  le : ∀ x y, s x y ≤ b

def Ultra (s : Kernel X) : Prop :=
  ∀ x y z, min (s x z) (s y z) ≤ s x y

def defect (s : Kernel X) (x y z : X) : ℝ :=
  max (min (s x z) (s y z) - s x y) 0

theorem defect_nn (s : Kernel X) (x y z : X) : 0 ≤ defect s x y z :=
  le_max_right _ _

variable [Fintype X]

structure Prob (w : X → ℝ) : Prop where
  nn : ∀ x, 0 ≤ w x
  total : ∑ x, w x = 1

def Hyp (w : X → ℝ) (s : Kernel X) : ℝ :=
  ∑ x, w x * ∑ y, w y * ∑ z, w z * defect s x y z

def Q (w : X → ℝ) (s : Kernel X) (x y : X) : ℝ :=
  ∑ z, w z * |s x z - s y z|

def loss (w : X → ℝ) (s t : Kernel X) : ℝ :=
  ∑ x, w x * ∑ y, w y * |s x y - t x y|

def mass {I : Type} (w : X → ℝ) (f : X → I) (i : I) : ℝ :=
  ∑ x, if f x = i then w x else 0

end
end MeanTree
