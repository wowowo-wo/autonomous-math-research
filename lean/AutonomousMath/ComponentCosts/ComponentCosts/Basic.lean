import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions

/-! Subspace representations of linear index codes. The set T consists
of the other messages unknown to a receiver asking for i. -/

namespace ComponentCosts

open Module

def Fits {ι K W : Type} [Field K] [AddCommGroup W] [Module K W]
    (R : ι → Set ι → Prop) (d : ℕ) (V : ι → Submodule K W) : Prop :=
  (∀ i, finrank K (V i) = d) ∧
  ∀ i T, R i T → Disjoint (V i) (⨆ j ∈ T, V j)

def Single {ι : Type} (U : ι → Set ι) (i : ι) (T : Set ι) : Prop := T = U i

end ComponentCosts
