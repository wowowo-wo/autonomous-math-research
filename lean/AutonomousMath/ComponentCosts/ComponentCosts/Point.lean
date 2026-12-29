import ComponentCosts.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

namespace ComponentCosts
open Module

/-- The column space of a block column with three rows. -/
def pt {K E : Type} [Field K] [AddCommGroup E] [Module K E]
    (A B C : Module.End K E) : Submodule K (E × E × E) :=
  LinearMap.range (A.prod (B.prod C))

theorem mem_pt {K E : Type} [Field K] [AddCommGroup E] [Module K E]
    {A B C : Module.End K E} {x : E × E × E} :
    x ∈ pt A B C ↔ ∃ v, (A v, B v, C v) = x := Iff.rfl

end ComponentCosts
