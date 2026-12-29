import ComponentCosts.Polynomial
import Mathlib.LinearAlgebra.Matrix.ToLin

/-! Finite systems of integer polynomial equations on scalars and on matrices. -/
namespace ComponentCosts.Systems

open Module Slots
open scoped Classical

variable {α β K L : Type} [Field K] [Field L] {d e : ℕ}

abbrev Rep (K : Type) [Field K] (d : ℕ) := End K (Fin d → K)

def Solves (K : Type) [Field K] (d : ℕ) (p q : β → Expr α) : Prop :=
  ∃ v : α → Rep K d, ∀ i, (p i).eval v = (q i).eval v

def Transfers (L : Type) [Field L] (e : ℕ) (K : Type) [Field K] (d : ℕ) : Prop :=
  ∀ (α β : Type) [Finite α] [Finite β] (p q : β → Expr α),
    Solves L e p q → Solves K d p q

def value (v : α → K) : Expr α → K
  | .var i => v i
  | .const z => (z : K)
  | .add a b => value v a + value v b
  | .mul a b => value v a * value v b

def HasSolution (K : Type) [Field K] (p q : β → Expr α) : Prop :=
  ∃ v : α → K, ∀ i, value v (p i) = value v (q i)

def ScalarTransfer (L : Type) [Field L] (K : Type) [Field K] : Prop :=
  ∀ (α β : Type) [Finite α] [Finite β] (p q : β → Expr α),
    HasSolution L p q → HasSolution K p q

private theorem value_sum {ι : Type} (v : α → K) (s : Finset ι) (f : ι → Expr α) :
    value v (sumExpr s f) = ∑ i ∈ s, value v (f i) := by
  have aux (l : List ι) :
      value v (l.foldr (fun i e => Expr.add (f i) e) (.const 0)) =
        (l.map (fun i => value v (f i))).sum := by
    induction l with
    | nil => simp [value]
    | cons i l ih => simp [value,ih]
  rw [sumExpr, aux, ← List.sum_toFinset _ (Finset.nodup_toList s), Finset.toList_toFinset]

private abbrev Positions (α : Type) (d : ℕ) := α × Fin d × Fin d

private noncomputable def entry (d : ℕ) : Expr α → Fin d → Fin d → Expr (Positions α d)
  | .var x, i, j => .var (x,i,j)
  | .const z, i, j => .const (if i = j then z else 0)
  | .add a b, i, j => .add (entry d a i j) (entry d b i j)
  | .mul a b, i, j => sumExpr Finset.univ fun k => .mul (entry d a i k) (entry d b k j)

private noncomputable def entries (v : α → Rep K d) (x : Positions α d) : K :=
  LinearMap.toMatrixAlgEquiv' (v x.1) x.2.1 x.2.2

private theorem entry_eval (v : α → Rep K d) (a : Expr α) (i j : Fin d) :
    value (entries v) (entry d a i j) = LinearMap.toMatrixAlgEquiv' (a.eval v) i j := by
  induction a generalizing i j with
  | var x => rfl
  | const z => simp only [entry,value,Expr.eval,map_intCast,Matrix.intCast_apply]
  | add a b ha hb => simp only [entry,value,Expr.eval,ha,hb,map_add,Matrix.add_apply]
  | mul a b ha hb =>
    simp only [entry,value_sum,value,Expr.eval,ha,hb,map_mul,Matrix.mul_apply]

private noncomputable def expand (d : ℕ) (p : β → Expr α) (x : Positions β d) :=
  entry d (p x.1) x.2.1 x.2.2

private theorem entry_test (p q : β → Expr α) :
    Solves K d p q ↔ HasSolution K (expand d p) (expand d q) := by
  constructor
  · rintro ⟨v,h⟩
    exact ⟨entries v,fun ⟨x,i,j⟩ => by simp only [expand,entry_eval,h]⟩
  · rintro ⟨u,h⟩
    let v : α → Rep K d := fun a => LinearMap.toMatrixAlgEquiv'.symm
      (Matrix.of fun i j => u (a,i,j))
    have eq : entries v = u := by
      funext x
      simp [entries,v]
    refine ⟨v,fun x => LinearMap.toMatrixAlgEquiv'.injective ?_⟩
    ext i j
    rw [← entry_eval, ← entry_eval, eq]
    exact h (x,i,j)

theorem transfer_matrices (h : ScalarTransfer L K) (d : ℕ) : Transfers L d K d := by
  intro α β _ _ p q sol
  exact (entry_test p q).mpr (h _ _ _ _ ((entry_test p q).mp sol))

end ComponentCosts.Systems
