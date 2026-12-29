import ComponentCosts.Universal
import ComponentCosts.Generators
import ComponentCosts.Columns
import Mathlib.Data.Fintype.EquivFin

/-! A budget for edge relations. Birth i permits the differences on edges
in B i. Demand j needs the difference along edge T j and may use all vectors
born at indices in uses j. -/
namespace ComponentCosts.Slots

open scoped Classical

variable {I J : Type} [Fintype I] [Fintype J] {m : ℕ}

def edgeSpan (K E : Type) [Field K] [AddCommGroup E] [Module K E]
    (S : Set (Fin m × Fin m)) : Submodule K (Fin m → E) :=
  ⨆ e ∈ S, LinearMap.range (difference K E e.1 e.2)

def RelationBudget (K : Type) [Field K] (d : ℕ)
    (B : I → Set (Fin m × Fin m)) (T : J → Fin m × Fin m)
    (uses : J → Finset I) (r : ℕ) : Prop :=
  ∃ R : I → Finset (Fin m → Fin d → K), (∑ i, (R i).card) ≤ r ∧
    (∀ i, ∀ x ∈ R i, x ∈ edgeSpan K (Fin d → K) (B i)) ∧
    ∀ j, LinearMap.range (difference K (Fin d → K) (T j).1 (T j).2) ≤
      ⨆ i ∈ uses j, Submodule.span K (R i : Set (Fin m → Fin d → K))

private noncomputable def column (S : Set (Fin m × Fin m)) (t : Fin (Fintype.card (Fin m × Fin m))) : Fin m × Fin m :=
  let e := (Fintype.equivFin (Fin m × Fin m)).symm t
  if e ∈ S then e else (e.1,e.1)

private noncomputable def basisMatrix (S : Set (Fin m × Fin m)) (s : Fin m) (t : Fin (Fintype.card (Fin m × Fin m))) : ℤ :=
  incidence (column S t).1 (column S t).2 s

theorem span_columns (K E : Type) [Field K] [AddCommGroup E] [Module K E]
    (S : Set (Fin m × Fin m)) :
    LinearMap.range (repeated K E (basisMatrix S)) = edgeSpan K E S := by
  unfold basisMatrix edgeSpan
  rw [columns K E (column S)]
  apply le_antisymm
  · apply iSup_le
    intro t
    let e : Fin m × Fin m := (Fintype.equivFin (Fin m × Fin m)).symm t
    by_cases h : e ∈ S
    · have eq : column S t = e := ite_eq_left h
      rw [eq]
      exact le_iSup₂_of_le e h le_rfl
    · have eq : column S t = (e.1,e.1) := ite_eq_right h
      rw [eq]
      simp [difference]
  · refine iSup_le fun e => iSup_le fun he => ?_
    have eq : column S ((Fintype.equivFin (Fin m × Fin m)) e) = e := by
      simp [column,he]
    apply le_iSup_of_le ((Fintype.equivFin (Fin m × Fin m)) e)
    rw [eq]

private def targetMatrix (e : Fin m × Fin m) (s : Fin m) (_ : Fin 1) : ℤ :=
  incidence e.1 e.2 s

theorem target_columns (K E : Type) [Field K] [AddCommGroup E] [Module K E]
    (e : Fin m × Fin m) :
    LinearMap.range (repeated K E (targetMatrix e)) =
      LinearMap.range (difference K E e.1 e.2) := by
  simpa only [iSup_const] using! (columns K E (fun _ : Fin 1 => e))

/-- The same instance works over every field at every positive block size. -/
theorem edge_normal_form (B : I → Set (Fin m × Fin m)) (T : J → Fin m × Fin m)
    (uses : J → Finset I) (a : ℕ) :
    ∃ (G : Type) (_ : Finite G) (U : G → Set G), (∀ i, i ∉ U i) ∧
    ∀ (K : Type) [Field K], fractional K U = 3 ∧
      ∀ (d r : ℕ), 0 < d →
        (LinearBroadcast K U d r ↔
          3*d < r ∨ (3*d = r ∧ RelationBudget K d B T uses (a*d))) := by
  obtain ⟨G,hG,U,hu,h⟩ :=
    subspace_normal_form (fun i => basisMatrix (B i)) (fun j => targetMatrix (T j)) uses a
  refine ⟨G,hG,U,hu,?_⟩
  intro K _
  refine ⟨(h K).1,?_⟩
  intro d r hd
  rw [(h K).2 d r hd,affordable_iff_generators]
  simp only [span_columns,target_columns,RelationBudget]

end ComponentCosts.Slots
