import CompletionSets.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! # Budgets for moving between two sets of observations -/

namespace CompletionSets
noncomputable section
open scoped Classical
variable {X : Type*}

namespace Pattern
open Finset

structure Spec (X : Type*) where
  E : X → X → Prop
  H : X → X → Prop
  δ : Table X
  b : Table X
  es : ∀ x y, E x y → E y x
  hs : ∀ x y, H x y → H y x
  sub : ∀ x y, H x y → E x y
  ds : ∀ x y, δ x y = δ y x
  bs : ∀ x y, b x y = b y x
  dn : ∀ x y, 0 ≤ δ x y
  bn : ∀ x y, 0 ≤ b x y

variable (P : Spec X)

/-- The two input boxes have feasible strict metrics d and d'.
Only their endpoints on observed pairs matter. -/
structure Data (P : Spec X) where
  L : Table X
  U : Table X
  ls : ∀ x y, L x y = L y x
  us : ∀ x y, U x y = U y x
  exact_on : ∀ x y, x ≠ y → P.H x y → L x y = U x y

def Satisfies (A : Data P) (d : Table X) : Prop :=
  Strict d ∧ ∀ x y, x ≠ y → P.E x y → A.L x y ≤ d x y ∧ d x y ≤ A.U x y

def Changed (A B : Data P) : Prop :=
  ∀ x y, x ≠ y → P.E x y →
    A.L x y ≤ B.L x y + P.δ x y ∧ B.L x y ≤ A.L x y + P.δ x y ∧
    A.U x y ≤ B.U x y + P.δ x y ∧ B.U x y ≤ A.U x y + P.δ x y

def Works : Prop :=
  ∀ (A B : Data P) (d e : Table X), Changed P A B → Satisfies P A d → Satisfies P B e →
    ∃ q, Satisfies P B q ∧ Within P.b d q

def chordless (n : ℕ) (v : ℕ → X) : Prop :=
  (∀ i j, i < j → j ≤ n → v i ≠ v j) ∧
  (∀ i j, i+1 < j → j ≤ n → ¬P.H (v i) (v j))

def legal (x y : X) (t : Bool) : Prop := if t then ¬P.H x y else P.E x y
def gain (x y : X) (t : Bool) : ℝ := if t then -P.b x y else P.δ x y

structure Criterion : Prop where
  edge : ∀ x y, x ≠ y → P.E x y → P.δ x y ≤ P.b x y
  path : ∀ (n : ℕ) (v : ℕ → X) (t : ℕ → Bool), 2 ≤ n → chordless P n v →
    (∀ i, i < n → legal P (v i) (v (i+1)) (t i)) →
      (∑ i ∈ range n, gain P (v i) (v (i+1)) (t i)) ≤ P.b (v 0) (v n)

end Pattern

end
end CompletionSets
