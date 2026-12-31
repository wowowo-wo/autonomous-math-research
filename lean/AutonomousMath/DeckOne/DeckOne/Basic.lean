import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Sym.Sym2
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-! Local information associated with the two true sides of a triangle. -/

namespace DeckOne
open Finset
open scoped Classical
noncomputable section

variable {X I Y V : Type}

/-- The first two sides determine the third, including after permutation. -/
structure Triple (X : Type) where
  Rel : X → X → X → Prop
  flip : ∀ {a b c}, Rel a b c → Rel b a c
  swap : ∀ {a b c}, Rel a b c → Rel a c b
  apart : ∀ {a b c}, Rel a b c → a ≠ b
  unique : ∀ {a b c d}, Rel a b c → Rel a b d → c = d

def triangle (e f g : Sym2 V) : Prop :=
  ∃ x y z : V, x ≠ y ∧ x ≠ z ∧ y ≠ z ∧ e = s(x,y) ∧ f = s(x,z) ∧ g = s(y,z)

/-- A pair of positive answers, together with their labels, predicts
the answer on the third element. -/
structure Data (T : Triple X) (I Y : Type) where
  yes : I → X → Prop
  label : I → X → Y
  predict : ∀ {i j a b c}, T.Rel a b c →
    yes i a → yes j a → label i a = label j a →
    yes i b → yes j b → label i b = label j b → (yes i c ↔ yes j c)

/-- A deterministic lower bound for the number of link vertices at a pivot. -/
def Rich (R : X → X → X → Prop) (E : Finset X) (q b : ℕ) : Prop :=
  ∀ U ⊆ E, q < U.card → ∃ a ∈ U, b ≤ (U.filter fun f => ∃ g ∈ U, R a f g).card

end
end DeckOne
