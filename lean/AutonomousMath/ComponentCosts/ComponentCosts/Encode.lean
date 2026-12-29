import ComponentCosts.Tables
import ComponentCosts.Spaces
import Mathlib.Tactic.DeriveFintype

/-! Translation of the dimension budget into simultaneous matrix equations.
The shapes of all tests are independent of the field and block size. -/
namespace ComponentCosts.Slots

open Module Budget
open scoped Classical

inductive Entry (I J : Type) (m p q a : ℕ)
  | z (i : I) (s : Fin m) (t : Fin a)
  | sel (i : I) (s t : Fin a)
  | x (i : I) (s : Fin p) (t : Fin a)
  | y (j : J) (i : I) (s : Fin a) (t : Fin q)
  deriving Fintype

inductive Test (I J : Type) (m q a : ℕ)
  | allowed (i : I) (s : Fin m) (t : Fin a)
  | select (i l : I) (s : Fin m) (t : Fin a)
  | demand (j : J) (s : Fin m) (t : Fin q)
  deriving Fintype

variable {K E I J : Type} [Field K] [AddCommGroup E] [Module K E] {m p q a : ℕ}

private def z (i : I) : Table (Entry I J m p q a) m a := fun s t => .var (.z i s t)
private def sel (i : I) : Table (Entry I J m p q a) a a := fun s t => .var (.sel i s t)
private def x (i : I) : Table (Entry I J m p q a) p a := fun s t => .var (.x i s t)
private def y (j : J) (i : I) : Table (Entry I J m p q a) a q := fun s t => .var (.y j i s t)

variable (H : I → Fin m → Fin p → ℤ) (T : J → Fin m → Fin q → ℤ)
  (uses : J → Finset I)

noncomputable def lhs (H : I → Fin m → Fin p → ℤ) (uses : J → Finset I) (a q : ℕ) : Test I J m q a → Expr (Entry I J m p q a)
  | .allowed i s t => mult (constants (H i)) (x i) s t
  | .select i l s t => mult (z i) (sel l) s t
  | .demand j s t => totalTable (uses j) (fun i => mult (z i) (y j i)) s t

noncomputable def rhs (T : J → Fin m → Fin q → ℤ) (I : Type) (p a : ℕ) : Test I J m q a → Expr (Entry I J m p q a)
  | .allowed i s t => z i s t
  | .select i l s t => (if i = l then z i else zeroTable) s t
  | .demand j s t => constants (T j) s t

private theorem split_tests (v : Entry I J m p q a → End K E) :
    (∀ t, (lhs H uses a q t).eval v = (rhs T I p a t).eval v) ↔
    (∀ i, (repeated K E (H i)).comp (read v (x i)) = read v (z i)) ∧
    (∀ i l, (read v (z i)).comp (read v (sel l)) =
      if i = l then read v (z i) else 0) ∧
    ∀ j, (∑ i ∈ uses j, (read v (z i)).comp (read v (y j i))) = repeated K E (T j) := by
  have h (i l : I) :
      read v (if i = l then z i else zeroTable) = if i = l then read v (z i) else 0 := by
    split <;> simp [read_zero]
  constructor
  · intro ht
    refine ⟨?_,?_,?_⟩
    · intro i
      rw [← read_const v, ← read_mul]
      exact (read_iff v _ _).mp (fun s t => ht (.allowed i s t))
    · intro i l
      rw [← h, ← read_mul]
      exact (read_iff v _ _).mp (fun s t => ht (.select i l s t))
    · intro j
      have he := (read_iff v (totalTable (uses j) (fun i => mult (z i) (y j i)))
        (constants (T j))).mp (fun s t => ht (.demand j s t))
      simpa only [read_total,read_mul,read_const] using he
  · rintro ⟨allowed,select,demand⟩ t
    cases t with
    | allowed i s t =>
      have he := allowed i
      rw [← read_const v,← read_mul] at he
      exact (read_iff v _ _).mpr he s t
    | select i l s t =>
      have he := select i l
      rw [← h,← read_mul] at he
      exact (read_iff v _ _).mpr he s t
    | demand j s t =>
      apply (read_iff v (totalTable (uses j) (fun i => mult (z i) (y j i)))
        (constants (T j))).mpr _ s t
      simp only [read_total,read_mul,read_const,demand j]

private theorem assemble_entries {r s : ℕ} (F : (Fin s → E) →ₗ[K] (Fin r → E)) :
    assemble (entries F) = F := entries_injective (entries_assemble _)

theorem encode_iff [Fintype I] (a : ℕ) (K E : Type)
    [Field K] [AddCommGroup E] [Module K E] [FiniteDimensional K E] :
    (∃ v : Entry I J m p q a → End K E, ∀ t,
      (lhs H uses a q t).eval v = (rhs T I p a t).eval v) ↔
    Affordable (fun i => repeated K E (H i)) (fun j => repeated K E (T j))
      uses (finrank K (Fin a → E)) := by
  rw [← certificate_iff (V := Fin a → E)]
  constructor
  · rintro ⟨v,hv⟩
    exact ⟨fun i => read v (z i),fun i => read v (sel i),fun i => read v (x i),
      fun j i => read v (y j i),(split_tests H T uses v).mp hv⟩
  · rintro ⟨Z,P,X,Y,hx,hp,hy⟩
    let v : Entry I J m p q a → End K E
      | .z i s t => entries (Z i) s t
      | .sel i s t => entries (P i) s t
      | .x i s t => entries (X i) s t
      | .y j i s t => entries (Y j i) s t
    refine ⟨v,(split_tests H T uses v).mpr ?_⟩
    have hz (i : I) : read v (z i) = Z i := assemble_entries (Z i)
    have hs (i : I) : read v (sel i) = P i := assemble_entries (P i)
    have hu (i : I) : read v (x i) = X i := assemble_entries (X i)
    have hw (j : J) (i : I) : read v (y j i) = Y j i := assemble_entries (Y j i)
    simp only [hz,hs,hu,hw]
    exact ⟨hx,hp,hy⟩

end ComponentCosts.Slots
