import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

/-! # Intervals of distances and their sharp endpoints -/

namespace CompletionSets
noncomputable section
open scoped Classical
variable {X : Type*}

abbrev Table (X : Type*) := X → X → ℝ

structure Pseudo (d : Table X) : Prop where
  nn : ∀ x y, 0 ≤ d x y
  diag : ∀ x, d x x = 0
  symm : ∀ x y, d x y = d y x
  tri : ∀ x y z, d x z ≤ d x y + d y z

structure Strict (d : Table X) : Prop extends Pseudo d where
  pos : ∀ {x y}, x ≠ y → 0 < d x y

def Between (L d U : Table X) : Prop := ∀ x y, L x y ≤ d x y ∧ d x y ≤ U x y

def Fits (L U d : Table X) : Prop := Strict d ∧ Between L d U

structure Sharp (L U : Table X) : Prop where
  top : Fits L U U
  low : ∀ x y b, (∀ d, Fits L U d → b ≤ d x y) → b ≤ L x y

def Within (w d p : Table X) : Prop := ∀ x y, d x y ≤ p x y + w x y ∧ p x y ≤ d x y + w x y

def Transfer (w L U L' U' : Table X) : Prop :=
  ∀ d, Fits L U d → ∃ p, Fits L' U' p ∧ Within w d p

def EndpointTest (w : Table X) : Prop :=
  ∀ L U L' U', Sharp L U → Sharp L' U' → Within w L L' → Within w U U' →
    Transfer w L U L' U'

def Star (w : Table X) : Prop := ∃ c : X → ℝ, (∀ x, 0 ≤ c x) ∧ ∀ x y, x ≠ y → w x y = c x + c y

theorem Within.rev {w d p : Table X} (h : Within w d p) : Within w p d :=
  fun x y => (h x y).symm

theorem Sharp.nonneg {L U : Table X} (B : Sharp L U) (x y : X) : 0 ≤ L x y :=
  B.low x y _ fun _ h => h.1.nn x y

end
end CompletionSets
