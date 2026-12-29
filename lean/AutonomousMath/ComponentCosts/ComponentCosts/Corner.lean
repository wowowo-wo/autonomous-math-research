import ComponentCosts.Center

namespace ComponentCosts.Systems

open Module Slots
open scoped Classical

variable {α β K L : Type} [Field K] [Field L] {d : ℕ}

private abbrev Vars (α : Type) (d : ℕ) := α ⊕ (Fin d × Fin d)
private abbrev Rows (α β : Type) (d : ℕ) :=
  β ⊕ Unit ⊕ (Fin d × Fin d × Fin d × Fin d) ⊕ (α × Fin d × Fin d)

private def liftTerm (d : ℕ) : Expr α → Expr (Vars α d)
  | .var i => .var (.inl i)
  | .const z => .const z
  | .add a b => .add (liftTerm d a) (liftTerm d b)
  | .mul a b => .mul (liftTerm d a) (liftTerm d b)

private def mat (i j : Fin d) : Expr (Vars α d) := .var (.inr (i,j))

private noncomputable def lhs (d : ℕ) (p : β → Expr α) : Rows α β d → Expr (Vars α d)
  | .inl x => liftTerm d (p x)
  | .inr (.inl _) => sumExpr Finset.univ fun i => mat i i
  | .inr (.inr (.inl (i,j,k,l))) => .mul (mat i j) (mat k l)
  | .inr (.inr (.inr (x,i,j))) => .mul (.var (.inl x)) (mat i j)

private def rhs (d : ℕ) (q : β → Expr α) : Rows α β d → Expr (Vars α d)
  | .inl x => liftTerm d (q x)
  | .inr (.inl _) => .const 1
  | .inr (.inr (.inl (i,j,k,l))) => if j = k then mat i l else .const 0
  | .inr (.inr (.inr (x,i,j))) => .mul (mat i j) (.var (.inl x))

private theorem lift_eval (v : Vars α d → Rep K d) (a : Expr α) :
    (liftTerm d a).eval v = a.eval (fun x => v (.inl x)) := by
  induction a <;> simp_all [liftTerm,Expr.eval]

private theorem scalar_eval (v : α → K) (a : Expr α) :
    a.eval (fun x => algebraMap K (Rep K d) (v x)) =
      algebraMap K (Rep K d) (value v a) := by
  induction a <;> simp_all [value,Expr.eval]

/-- Adjoining d-by-d matrix units detects solutions over the center. -/
private theorem corner (hd : 0 < d) (p q : β → Expr α) :
    Solves K d (lhs d p) (rhs d q) ↔ HasSolution K p q := by
  let : NeZero d := ⟨hd.ne'⟩
  constructor
  · rintro ⟨v,h⟩
    let u (i j : Fin d) := v (.inr (i,j))
    have units : UnitsAt u := by
      constructor
      · simpa only [lhs,rhs,eval_sum,mat,Expr.eval,Int.cast_one] using h (.inr (.inl ()))
      intro i j k l
      have e := h (.inr (.inr (.inl (i,j,k,l))))
      by_cases eq : j = k <;> simpa [lhs,rhs,Expr.eval,mat,eq,u] using e
    have comm (x : α) (i j : Fin d) :
        v (.inl x) * u i j = u i j * v (.inl x) := h (.inr (.inr (.inr (x,i,j))))
    choose r hr using fun x => scalar_of_commuting hd units _ (comm x)
    have eq : (fun x => v (.inl x)) = fun x => algebraMap K (Rep K d) (r x) := funext hr
    refine ⟨r,fun i => (algebraMap K (Rep K d)).injective ?_⟩
    simpa only [lhs,rhs,lift_eval,eq,scalar_eval] using h (.inl i)
  · rintro ⟨v,h⟩
    let r : Vars α d → Rep K d := Sum.elim
      (fun x => algebraMap K (Rep K d) (v x)) (fun ij => standard K d ij.1 ij.2)
    refine ⟨r,?_⟩
    rintro (x|_|⟨i,j,k,l⟩|⟨x,i,j⟩)
    · simp only [lhs,rhs,lift_eval,r,Sum.elim_inl,scalar_eval,h]
    · simpa only [lhs,rhs,eval_sum,mat,Expr.eval,Int.cast_one,r,Sum.elim_inr] using
        (standard_units K d).1
    · have e := (standard_units K d).2 i j k l
      by_cases eq : j = k <;> simpa [lhs,rhs,Expr.eval,mat,eq,r] using e
    · exact Algebra.commutes (v x) (standard K d i j)

/-- Transfer at any one common positive matrix width is equivalent to
transfer of finite scalar polynomial systems. -/
theorem transfer_iff_scalar (hd : 0 < d) :
    Transfers L d K d ↔ ScalarTransfer L K := by
  refine ⟨?_,fun h => transfer_matrices h d⟩
  intro h α β _ _ p q sol
  exact (corner hd p q).mp (h _ _ _ _ ((corner hd p q).mpr sol))

end ComponentCosts.Systems
