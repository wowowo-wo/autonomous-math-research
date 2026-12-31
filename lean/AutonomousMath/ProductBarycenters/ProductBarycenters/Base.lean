import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

namespace Split
structure Space {X : Type} (d : X → X → ℝ) : Prop where
  self : ∀ x, d x x = 0
  symm : ∀ x y, d x y = d y x
  tri : ∀ x y z, d x z ≤ d x y + d y z

variable {X Y : Type} {d : X → X → ℝ} {e : Y → Y → ℝ}

theorem Space.nn (h : Space d) (x y : X) : 0 ≤ d x y := by
  linarith [h.self x,h.symm x y,h.tri x y x]

def Separated (d : X → X → ℝ) := ∀ x y, d x y = 0 → x = y

def Short (d : X → X → ℝ) (e : Y → Y → ℝ) (f : X → Y) :=
  ∀ x y, e (f x) (f y) ≤ d x y

def Injective (d : X → X → ℝ) := ∀ {I : Type} (q : I → I → ℝ), Space q →
  ∀ R : I → X → Prop, (∀ i x j y, R i x → R j y → d x y ≤ q i j) →
  ∃ f : I → X, Short q d f ∧ ∀ i x, R i x → f i = x

def addDist (d : X → X → ℝ) (e : Y → Y → ℝ) (u v : X × Y) :=
  d u.1 v.1 + e u.2 v.2

theorem Space.add (h : Space d) (k : Space e) : Space (addDist d e) := by
  refine ⟨fun x => by simp [addDist,h.self,k.self],
    fun x y => by rw [addDist,addDist,h.symm x.1,k.symm x.2],?_⟩
  intro x y z
  unfold addDist
  linarith [h.tri x.1 y.1 z.1,k.tri x.2 y.2 z.2]
end Split
