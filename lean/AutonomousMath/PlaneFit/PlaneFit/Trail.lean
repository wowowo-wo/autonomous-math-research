import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Oriented edge lists, possibly with repeated vertices and loops. -/
namespace PlaneFit
open List
variable {V : Type*}
abbrev Edges (V : Type*) := List (V × V)

inductive Goes : V → V → Edges V → Prop where
  | stop (x : V) : Goes x x []
  | next {x y z : V} {l : Edges V} (tail : Goes y z l) : Goes x z ((x,y) :: l)

noncomputable def total (f : V → V → ℝ) (l : Edges V) : ℝ :=
  (l.map fun p => f p.1 p.2).sum

@[simp] theorem total_nil (f : V → V → ℝ) : total f [] = 0 := rfl

@[simp] theorem total_cons (f : V → V → ℝ) (x y : V) (l : Edges V) :
    total f ((x,y) :: l) = f x y + total f l := by simp [total]

@[simp] theorem total_append (f : V → V → ℝ) (l m : Edges V) :
    total f (l ++ m) = total f l + total f m := by simp [total]

variable {x y z : V} {l m : Edges V} {r : V → V → ℝ}

theorem Goes.append (h : Goes x y l) (g : Goes y z m) : Goes x z (l ++ m) := by
  induction h with
  | stop => exact g
  | next _ ih => exact .next (ih g)

theorem Goes.split (h : Goes x y (l ++ m)) : ∃ z, Goes x z l ∧ Goes z y m := by
  induction l generalizing x with
  | nil => exact ⟨x,.stop _,h⟩
  | cons e t ih =>
    cases h with
    | next a =>
      obtain ⟨z,u,v⟩ := ih a
      exact ⟨z,.next u,v⟩

theorem total_nn (hr : ∀ i j, 0 ≤ r i j) (l : Edges V) : 0 ≤ total r l := by
  induction l with
  | nil => exact le_rfl
  | cons e t ih =>
    cases e
    rw [total_cons]
    exact add_nonneg (hr _ _) ih

theorem total_pos (hr : ∀ i j, 0 < r i j) (hl : l ≠ []) : 0 < total r l := by
  obtain ⟨⟨x,y⟩,t,rfl⟩ := exists_cons_of_ne_nil hl
  rw [total_cons]
  exact add_pos_of_pos_of_nonneg (hr _ _) (total_nn (fun i j => (hr i j).le) _)

end PlaneFit
