import LevelTrees.Net

/-! # Edge replacement data -/
namespace LevelTrees
open scoped Classical
noncomputable section
variable {V E : Type}

def Paid (N : Net V E) (p : V × V × ℝ) : Prop :=
  N.extra p.1 p.2.1 p.2.2 ∨
  ∃ e, p = (N.l e, N.r e, N.w e)

def bill (s : List (V × V × ℝ)) := (s.map fun p => p.2.2).sum

def Flat (N : Net V E) (a : Finset E) (s : List (V × V × ℝ)) (g : V → Bool) : Prop :=
  (∀ e ∈ a, g (N.l e) = g (N.r e)) ∧ ∀ p ∈ s, g p.1 = g p.2.1

abbrev L (V : Type) : V ⊕ Bool := .inr false
abbrev R (V : Type) : V ⊕ Bool := .inr true

structure Device (V E : Type) [Fintype E] (H D : ℝ) (B h : ℕ) where
  N : Net (V ⊕ Bool) E
  mate : V → V
  rev : ∀ x, mate (mate x) = x
  linked : ∀ x, ∃ e, N.w e = D ∧
    ((N.l e = .inl x ∧ N.r e = .inl (mate x)) ∨ (N.r e = .inl x ∧ N.l e = .inl (mate x)))
  act : Finset E
  many : act.card = B
  active : ∀ e ∈ act, N.w e = D ∧ ∃ x, N.l e = .inl x ∧ N.r e = .inl (mate x)
  side : ∀ e ∈ act, N.c e (L V) = N.c e (R V)
  small : ∀ e, N.w e ≤ H
  length : N.full (L V) (R V) = H
  height : ∃ f, N.Lip f ∧ f (L V) = 0 ∧ f (R V) = H
  rest : List ((V ⊕ Bool) × (V ⊕ Bool) × ℝ)
  valid : ∀ p ∈ rest, Paid N p
  bound : bill rest + (B : ℝ) * D ≤ H + (h : ℝ) * D
  cover : ∀ g, Flat N act rest g → g (L V) = g (R V) ∧
    ∀ x, g (.inl x) = g (.inl (mate x))

end
end LevelTrees
