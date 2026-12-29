import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Component tests on fixed samples

A coloring constant on the edges of an induced subgraph can use at
most one color on each component. Coloring by components attains
this maximum. Loops do not affect the tests.
-/
namespace MergeRanks

variable {V : Type*} [DecidableEq V]

def Stable (G : V → V → Prop) (S : Finset V) (f : V → V) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, G x y → f x = f y

def Few (G : V → V → Prop) (S : Finset V) (u : ℕ) : Prop :=
  ∀ f : V → V, Stable G S f → (S.image f).card ≤ u

def Same (G H : V → V → Prop) (k : ℕ) (U : Finset ℕ) : Prop :=
  ∀ S : Finset V, S.card = k → ∀ u ∈ U, (Few G S u ↔ Few H S u)

def Consecutive (U : Finset ℕ) (u v : ℕ) : Prop :=
  u ∈ U ∧ v ∈ U ∧ u < v ∧ ∀ w ∈ U, w ≤ u ∨ v ≤ w

def Enough (n k : ℕ) (U : Finset ℕ) : Prop :=
  1 ∈ U ∧ 2 ∈ U ∧ k - 1 ∈ U ∧ 2*k ≤ n+1 ∧
    ∀ u v, Consecutive U u v → 2 ≤ u → 2*k + (v-2*u)*((k-3)/(u-1)) ≤ n+1

def Separates (V : Type*) [DecidableEq V] (k : ℕ) (U : Finset ℕ) : Prop :=
  ∀ f g : V → V, (∀ S : Finset V, S.card = k → ∀ u ∈ U,
    ((S.image f).card ≤ u ↔ (S.image g).card ≤ u)) →
    ∀ x y, (f x = f y ↔ g x = g y)

def Symmetric (G : V → V → Prop) : Prop := ∀ ⦃x y⦄, G x y → G y x

def Square (V : Type*) [DecidableEq V] (k : ℕ) (U : Finset ℕ) : Prop :=
  ∀ G H : V → V → Prop, Symmetric G → Symmetric H → Same G H k U →
    ∀ x y, x ≠ y → G x y → H x y ∨ ∃ z, H x z ∧ H z y

end MergeRanks
