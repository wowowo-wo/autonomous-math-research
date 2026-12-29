import Quasiflats.Size
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Abel

/-! # Barycenters for an isometric lattice action -/


namespace Quasiflats
noncomputable section
open Finset Equiv

structure Action (n : ℕ) (X : Type*) where
  d : X → X → ℝ
  nn : ∀ x y, 0 ≤ d x y
  diag : ∀ x, d x x = 0
  sep : ∀ x y, d x y = 0 → x = y
  symm : ∀ x y, d x y = d y x
  tri : ∀ x y z, d x z ≤ d x y + d y z
  act : L n → X → X
  add : ∀ u v x, act (u+v) x = act u (act v x)
  zero : ∀ x, act 0 x = x
  iso : ∀ v x y, d (act v x) (act v y) = d x y
  bar : ∀ m : ℕ, 0 < m → (Fin m → X) → X
  const : ∀ m h x, bar m h (fun _ => x) = x
  perm : ∀ m h (p : Equiv.Perm (Fin m)) f, bar m h (f ∘ p) = bar m h f
  equiv : ∀ m h v f, bar m h (fun i => act v (f i)) = act v (bar m h f)
  lip : ∀ (m : ℕ) h f g, (m:ℝ) * d (bar m h f) (bar m h g) ≤ ∑ i, d (f i) (g i)

namespace Action
variable {n : ℕ} {X : Type*} (A : Action n X)

def tau (v : L n) := sInf (Set.range fun x => A.d x (A.act v x))

def Proper : Prop :=
  ∀ R : ℝ, 0 < R → ∃ K : ℕ, ∀ x : X, ∀ S : Finset (L n),
    (∀ v ∈ S, A.d x (A.act v x) ≤ R) → S.card ≤ K

def Period (q : ℕ) (F : L n → X) := ∀ u v, F (u + q • v) = A.act v (F u)

def Cost (F : L n → X) (v : L n) (R : ℝ) := ∀ u, A.d (F u) (F (u+v)) ≤ R

end Action

end
end Quasiflats
