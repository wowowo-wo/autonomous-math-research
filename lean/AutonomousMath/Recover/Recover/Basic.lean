import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Powerset
import Mathlib.Algebra.BigOperators.Field

/-! # Metric tables and transcripts -/
namespace Recover

abbrev Table (X : Type) := X → X → ℝ
variable {X : Type}

structure Metric (d : Table X) : Prop where
  diag : ∀ x, d x x = 0
  symm : ∀ x y, d x y = d y x
  pos : ∀ {x y}, x ≠ y → 0 < d x y
  tri : ∀ x z y, d x y ≤ d x z + d z y

def Known (S : Set (Table X)) (x y : X) : Prop :=
  ∀ d ∈ S, ∀ e ∈ S, d x y = e x y

def Full (S : Set (Table X)) (x : X) : Prop := ∀ y, Known S x y

def Agree (S : Set (Table X)) (B : Table X) : Prop :=
  ∀ d ∈ S, ∀ x y, Known S x y → B x y = d x y

def AllMetric (S : Set (Table X)) : Prop := ∀ d ∈ S, Metric d

def Cert (d : Table X) (F : Finset (X × X)) : Prop :=
  ∀ e : Table X, Metric e → (∀ p ∈ F, e p.1 p.2 = d p.1 p.2) → e = d

def Symmetric (F : Finset (X × X)) : Prop := ∀ x y, (x,y) ∈ F → (y,x) ∈ F

def Hit (N : X → Finset X) (A d : Table X) (x y : X) : Prop :=
  (∃ w ∈ N y, A x w ≠ d x w) ∨ (∃ w ∈ N x, A y w ≠ d y w)

def Charge (N : X → Finset X) (A : Table X) (S : Set (Table X)) (x y : X) : Prop :=
  ∀ d ∈ S, ∀ F : Finset (X × X), Symmetric F → Cert d F →
    Hit N A d x y ∨ A x y ≠ d x y ∨ (x,y) ∈ F ∨
    ∃ z, (x,z) ∈ F ∧ A y z ≠ d y z ∧ ¬ Known S x z

structure Ready (S : Set (Table X)) (A : Table X) : Prop where
  fixed : Agree S A
  symm : ∀ x y, A x y = A y x
  pos : ∀ {x y}, x ≠ y → 0 < A x y

def Sweep (S : Set (Table X)) (A : Table X) (D : ℕ) : Prop :=
  S.Subsingleton ∨ ∃ N : X → Finset X, (∀ x, (N x).card ≤ D) ∧
  ((∃ x y, ¬ Known S x y ∧ Charge N A S x y) ∨
   (∃ y, ¬ Full S y ∧ (N y).card = D ∧
    ∀ x ∈ N y, Known S x y ∧ ¬ Full S x ∧ Charge N A S x y))

end Recover
