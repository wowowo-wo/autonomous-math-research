import CompletionSets.Basic

/-! # Properties of the endpoint arrays -/

namespace CompletionSets
noncomputable section
open scoped Classical
variable {X : Type*}

variable {L U : Table X}

theorem Sharp.symm (B : Sharp L U) (x y : X) : L x y = L y x := by
  have one (a b : X) : L a b ≤ L b a :=
    B.low b a _ fun d h => (h.2 a b).1.trans_eq (h.1.symm a b)
  exact le_antisymm (one _ _) (one _ _)

theorem Sharp.diag (B : Sharp L U) (x : X) : L x x = 0 :=
  le_antisymm ((B.top.2 x x).1.trans_eq (B.top.1.diag x)) (B.nonneg x x)

theorem Sharp.mixed (B : Sharp L U) (x y z : X) : L x z ≤ L x y + U y z := by
  apply sub_le_iff_le_add.mp
  refine B.low x y _ fun d h => ?_
  linarith only [(h.2 x z).1,h.1.tri x y z,(h.2 y z).2]

theorem Sharp.mixed_left (B : Sharp L U) (x y z : X) : L x z ≤ U x y + L y z := by
  rw [B.symm x z,B.symm y z,B.top.1.symm x y,add_comm]
  exact B.mixed z y x

theorem Sharp.outer (B : Sharp L U) (x a b y : X) :
    L x y ≤ U x a + L a b + U b y :=
  (B.mixed x b y).trans (add_le_add_left (B.mixed_left x a b) _)

end
end CompletionSets
