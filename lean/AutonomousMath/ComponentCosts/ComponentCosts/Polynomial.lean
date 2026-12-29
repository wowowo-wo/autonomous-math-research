import ComponentCosts.Circuit
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.Abel

/-! Signed noncommutative polynomials and their translation to circuit terms.
The translation preserves the whole residual, including its sign. -/

namespace ComponentCosts.Slots

open Module
open scoped Classical

inductive Expr (α : Type) where
  | var (x : α)
  | const (z : ℤ)
  | add (x y : Expr α)
  | mul (x y : Expr α)

def Expr.eval {α K E : Type} [Field K] [AddCommGroup E] [Module K E]
    (v : α → End K E) : Expr α → End K E
  | .var x => v x
  | .const z => (z : End K E)
  | .add x y => x.eval v + y.eval v
  | .mul x y => x.eval v * y.eval v

noncomputable def sumExpr {ι α : Type} (s : Finset ι) (f : ι → Expr α) : Expr α :=
  s.toList.foldr (fun i e => .add (f i) e) (.const 0)

theorem eval_sum {ι α K E : Type} [Field K] [AddCommGroup E] [Module K E]
    (v : α → End K E) (s : Finset ι) (f : ι → Expr α) :
    (sumExpr s f).eval v = ∑ i ∈ s, (f i).eval v := by
  have aux (l : List ι) :
      (l.foldr (fun i e => Expr.add (f i) e) (Expr.const 0)).eval v =
        (l.map (fun i => (f i).eval v)).sum := by
    induction l with
    | nil => simp [Expr.eval]
    | cons i l ih => simp [Expr.eval, ih]
  rw [sumExpr, aux, ← List.sum_toFinset _ (Finset.nodup_toList s), Finset.toList_toFinset]

variable {α K E : Type} [Field K] [AddCommGroup E] [Module K E]

private def bump : ℕ → Term α
  | 0 => .one
  | n+1 => .add (bump n) .one

private theorem eval_bump (v : α → End K E) (n : ℕ) :
    (bump n).eval v = (n : End K E) + 1 := by
  induction n with
  | zero => simp [bump, Term.eval]
  | succ n ih => simp only [bump, Term.eval, ih, Nat.cast_succ]

private def parts : Expr α → Term α × Term α
  | .var x => (.add (.var x) .one, .one)
  | .const (.ofNat n) => (bump n, .one)
  | .const (.negSucc n) => (.one, bump (n+1))
  | .add x y =>
    (.add (parts x).1 (parts y).1, .add (parts x).2 (parts y).2)
  | .mul x y =>
    (.add (.mul (parts x).1 (parts y).1) (.mul (parts x).2 (parts y).2),
     .add (.mul (parts x).1 (parts y).2) (.mul (parts x).2 (parts y).1))

private theorem eval_parts (v : α → End K E) (e : Expr α) :
    (parts e).1.eval v - (parts e).2.eval v = e.eval v := by
  induction e with
  | var x => simp [parts, Term.eval, Expr.eval]
  | const z =>
    cases z with
    | ofNat n =>
      change (bump n).eval v - 1 = ((n : ℤ) : End K E)
      rw [eval_bump, add_sub_cancel_right, Int.cast_natCast]
    | negSucc n =>
      change 1 - (bump (n+1)).eval v = ((-((n+1 : ℕ) : ℤ) : ℤ) : End K E)
      rw [eval_bump, Int.cast_neg, Int.cast_natCast]
      abel
  | add x y hx hy =>
    simp only [parts, Term.eval, Expr.eval]
    rw [← hx, ← hy]
    abel
  | mul x y hx hy =>
    simp only [parts, Term.eval, Expr.eval]
    rw [← hx, ← hy, sub_mul, mul_sub, mul_sub]
    abel

theorem unsigned {α β : Type} (L R : β → Expr α) :
    ∃ L' R' : β → Term α, ∀ (K E : Type) [Field K] [AddCommGroup E] [Module K E]
      [FiniteDimensional K E] (v : α → End K E),
      Realizes L' R' 0 v ↔ ∀ i, (L i).eval v = (R i).eval v := by
  let P : β → Term α := fun i => .add (parts (L i)).1 (parts (R i)).2
  let Q : β → Term α := fun i => .add (parts (L i)).2 (parts (R i)).1
  refine ⟨P, Q, ?_⟩
  intro K E _ _ _ _ v
  have residual (i : β) :
      (P i).eval v - (Q i).eval v = (L i).eval v - (R i).eval v := by
    simp only [P, Q, Term.eval]
    rw [← eval_parts v (L i), ← eval_parts v (R i)]
    abel
  simp only [Realizes, residual, Nat.le_zero, Submodule.finrank_eq_zero,
    LinearMap.range_eq_bot, sub_eq_zero]

end ComponentCosts.Slots
