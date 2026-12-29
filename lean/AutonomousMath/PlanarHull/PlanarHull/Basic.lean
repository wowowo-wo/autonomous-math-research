import Mathlib.Basic.Real.Basic
import Mathlib.Order.Lattice.Nat
import Mathlib.Tactic.Linarith

/-! # The square grid with vertical edge lengths one and two -/

namespace PlanarHull
noncomputable section

abbrev Pt := ℤ × ℤ

def man (p q : Pt) : ℕ := (p.1 - q.1).natAbs + (p.2 - q.2).natAbs

def toll (w : ℤ → ℕ) (x y : ℤ) : ℕ := if x.natAbs < w y then 2 else 1

/-- A finite walk with its length, measured on the original vertices. -/
inductive Walk (w : ℤ → ℕ) : Pt → Pt → ℕ → Prop where
  | nil (p : Pt) : Walk w p p 0
  | east (x y : ℤ) : Walk w (x,y) (x+1,y) 1
  | north (x y : ℤ) : Walk w (x,y) (x,y+1) (toll w x y)
  | rev {p q k} : Walk w p q k → Walk w q p k
  | join {p q r j k} : Walk w p q j → Walk w q r k → Walk w p r (j+k)

def steps (w : ℤ → ℕ) (p q : Pt) := sInf {k : ℕ | Walk w p q k}

def dist (w : ℤ → ℕ) (p q : Pt) : ℝ := steps w p q

structure Band (w : ℤ → ℕ) (D : ℕ) where
  m : ℕ
  pos : 0 < m
  x : ℕ → Pt
  eq : ∀ i j : ℕ, i ≤ j → j ≤ 3*D →
    dist w (x i) (x j) = ((j:ℝ)-i)*m + min ((j:ℝ)-i) (2*(D:ℝ))

end
end PlanarHull
