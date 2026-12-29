import CompletionSets.PatternWalk

/-! # Price comparisons with the old and new realizations -/

namespace CompletionSets
noncomputable section
open scoped Classical
variable {X : Type*}

namespace Pattern
open Finset
variable {P : Spec X} {B : Data P} {d e : Table X} {x y z : X}
  {k l n m r s : ℕ} {a b u v : ℝ}


def signed (f : Table X) (x y : X) (n : ℕ) := if n = 0 then f x y else -f x y

theorem signed_triangle (h : Strict d) (hn : n+m ≤ 1) :
    signed d x z (n+m) ≤ signed d x y n + signed d y z m := by
  unfold signed
  split_ifs <;> first | omega | linarith only [h.tri x y z,h.tri x z y,h.tri y x z,h.symm y x,h.symm y z]

theorem signed_diag (h : Strict d) (x : X) (n : ℕ) : signed d x x n = 0 := by
  simp [signed,h.diag]

variable {A : Data P}

theorem Arc.old (w : Arc B d x y n a u r) (c : Changed P A B) (f : Satisfies P A d) :
    signed d x y n ≤ a + u := by
  cases w with
  | up ne obs => exact (f.2 x y ne obs).2.trans (c x y ne obs).2.2.1
  | lo ne obs =>
    change - d x y ≤ _
    linarith only [(f.2 x y ne obs).1,(c x y ne obs).2.1]
  | cap ne ok => simp [signed]
  | floor ne ok => simp [signed,sub_eq_add_neg,add_comm,add_assoc]

theorem Route.old (w : Route B d x y k n a u r) (c : Changed P A B) (f : Satisfies P A d)
    (hn : n ≤ 1) : signed d x y n ≤ a + u := by
  induction w with
  | nil => simp [signed_diag f.1]
  | @cons x y z n a u r k m b v s edge tail ih =>
    apply (signed_triangle (y := y) f.1 hn).trans
    linarith only [edge.old c f,ih (by omega)]

theorem Arc.fresh (w : Arc B d x y n a u r) (g : Satisfies P B e) (hr : r = 0) :
    signed e x y n ≤ a := by
  cases w with
  | up ne obs => exact (g.2 x y ne obs).2
  | lo ne obs => exact neg_le_neg (g.2 x y ne obs).1
  | _ => omega

theorem Route.fresh (w : Route B d x y k n a u r) (g : Satisfies P B e)
    (hn : n ≤ 1) (hr : r = 0) : signed e x y n ≤ a := by
  induction w with
  | nil => simp [signed_diag g.1]
  | cons edge tail ih =>
    exact (signed_triangle g.1 hn).trans
      (add_le_add (edge.fresh g (by omega)) (ih (by omega) (by omega)))

end Pattern

end
end CompletionSets
