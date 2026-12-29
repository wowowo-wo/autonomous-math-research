import ComponentCosts.Rectangles
import ComponentCosts.Polynomial

namespace ComponentCosts.Slots

open Module Budget
open scoped Classical

variable {α K E I : Type} [Field K] [AddCommGroup E] [Module K E] {m n p : ℕ}

/-- An integer matrix acting on vectors of blocks. -/
def repeated (K E : Type) [Field K] [AddCommGroup E] [Module K E]
    (M : Fin m → Fin n → ℤ) : (Fin n → E) →ₗ[K] (Fin m → E) :=
  assemble (fun s t => (M s t : End K E))

abbrev Table (α : Type) (m n : ℕ) := Fin m → Fin n → Expr α

def read (v : α → End K E) (X : Table α m n) :
    (Fin n → E) →ₗ[K] (Fin m → E) :=
  assemble (fun s t => (X s t).eval v)

def constants (M : Fin m → Fin n → ℤ) : Table α m n := fun s t => .const (M s t)

def zeroTable : Table α m n := fun _ _ => .const 0

noncomputable def mult (X : Table α m n) (Y : Table α n p) : Table α m p :=
  fun s t => sumExpr Finset.univ (fun l => .mul (X s l) (Y l t))

noncomputable def totalTable (s : Finset I) (X : I → Table α m n) : Table α m n :=
  fun i j => sumExpr s (fun k => X k i j)

theorem read_const (v : α → End K E) (M : Fin m → Fin n → ℤ) :
    read v (constants M) = repeated K E M := rfl

theorem read_zero (v : α → End K E) :
    read v (zeroTable : Table α m n) = 0 := by
  apply entries_injective
  funext s t
  simp only [read,entries_assemble,zeroTable,Expr.eval,Int.cast_zero,entries_zero]

theorem read_mul (v : α → End K E) (X : Table α m n) (Y : Table α n p) :
    read v (mult X Y) = (read v X).comp (read v Y) := by
  apply entries_injective
  funext i j
  simp only [read,entries_comp,entries_assemble,mult,eval_sum,Expr.eval]

theorem read_total (v : α → End K E) (s : Finset I) (X : I → Table α m n) :
    read v (totalTable s X) = ∑ k ∈ s, read v (X k) := by
  apply entries_injective
  funext i j
  apply LinearMap.ext
  intro x
  rw [read,entries_assemble]
  change (sumExpr s (fun k => X k i j)).eval v x =
    ((∑ k ∈ s, read v (X k)) (Pi.single j x)) i
  rw [eval_sum,LinearMap.sum_apply,LinearMap.sum_apply,Finset.sum_apply]
  apply Finset.sum_congr rfl
  intro k _
  change _ = entries (read v (X k)) i j x
  rw [read,entries_assemble]

theorem read_iff (v : α → End K E) (X Y : Table α m n) :
    (∀ s t, (X s t).eval v = (Y s t).eval v) ↔ read v X = read v Y := by
  rw [← (entries_injective (K := K) (E := E) (m := m) (n := n)).eq_iff]
  simp only [read,entries_assemble,funext_iff]

end ComponentCosts.Slots
