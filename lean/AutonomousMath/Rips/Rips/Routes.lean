import Mathlib.Algebra.Group.Basic
import Mathlib.Tactic.Abel
import Mathlib.Data.Finset.Card

namespace Rips
namespace Lower
variable {X A : Type} [AddCommGroup A]

abbrev Graph (X A : Type) := X → X → A → Prop

inductive Route (G : Graph X A) : ℕ → X → X → A → Prop
  | nil (x : X) : Route G 0 x x 0
  | cons {x y z : X} {a b : A} {n : ℕ} :
      G x y a → Route G n y z b → Route G (n+1) x z (a+b)

def Sym (G : Graph X A) := ∀ ⦃x y a⦄, G x y a → G y x (-a)
def Safe (G : Graph X A) (g : ℕ) := ∀ ⦃n x a⦄, Route G n x x a → n ≤ g → a = 0
def Far (G : Graph X A) (g : ℕ) (x y : X) := ∀ ⦃n a⦄, Route G n x y a → g < n
def insertPair (G : Graph X A) (u v : X) (c : A) : Graph X A :=
  fun x y a => G x y a ∨ (x = u ∧ y = v ∧ a = c) ∨ (x = v ∧ y = u ∧ a = -c)

variable {G : Graph X A} {x y z : X} {a b : A} {n m : ℕ}

theorem Route.single (h : G x y a) : Route G 1 x y a := by
  simpa using Route.cons h (Route.nil (G := G) y)

theorem Route.append (h : Route G n x y a) (k : Route G m y z b) :
    Route G (n+m) x z (a+b) := by
  induction h with
  | nil => simpa
  | cons e _ ih =>
    rw [Nat.succ_add,add_assoc]
    exact .cons e (ih k)

theorem Route.reverse (s : Sym G) (h : Route G n x y a) : Route G n y x (-a) := by
  induction h with
  | nil => simpa using Route.nil (G := G) _
  | cons e _ ih =>
    rw [neg_add_rev]
    exact ih.append (.single (s e))

theorem Route.mono {H : Graph X A} (sub : ∀ ⦃x y a⦄, G x y a → H x y a)
    (h : Route G n x y a) : Route H n x y a := by
  induction h with
  | nil => exact .nil _
  | cons e _ ih => exact .cons (sub e) ih

end Lower
end Rips
