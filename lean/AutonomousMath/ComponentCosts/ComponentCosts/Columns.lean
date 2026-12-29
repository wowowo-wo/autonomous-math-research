import ComponentCosts.Tables

/-! An oriented edge column acts on a whole block at once.
A loop contributes the zero subspace. -/

namespace ComponentCosts.Slots

open Module
open scoped Classical

variable {m p : ℕ}

def difference (K E : Type) [Field K] [AddCommGroup E] [Module K E]
    (i j : Fin m) : E →ₗ[K] (Fin m → E) :=
  LinearMap.single K (fun _ : Fin m => E) i -
    LinearMap.single K (fun _ : Fin m => E) j

def incidence (i j : Fin m) (s : Fin m) : ℤ :=
  (if s = i then 1 else 0) - (if s = j then 1 else 0)

theorem columns (K E : Type) [Field K] [AddCommGroup E] [Module K E]
    (e : Fin p → Fin m × Fin m) :
    LinearMap.range (repeated K E (fun s t => incidence (e t).1 (e t).2 s)) =
      ⨆ t, LinearMap.range (difference K E (e t).1 (e t).2) := by
  let H := repeated K E (fun s t => incidence (e t).1 (e t).2 s)
  have unit (s i : Fin m) (x : E) :
      (((if s = i then 1 else 0 : ℤ) : End K E) x) =
        (Pi.single i x : Fin m → E) s := by
    by_cases h : s = i
    · subst s
      rw [ite_eq_left rfl, Int.cast_one, Pi.single_eq_same]
      rfl
    · rw [ite_eq_right h, Int.cast_zero, Pi.single_eq_of_ne h]
      rfl
  have col (t : Fin p) (x : E) :
      H (Pi.single t x) = difference K E (e t).1 (e t).2 x := by
    funext s
    change Budget.entries H s t x =
      (Pi.single (e t).1 x : Fin m → E) s - (Pi.single (e t).2 x : Fin m → E) s
    unfold H repeated
    rw [Budget.entries_assemble]
    dsimp only [incidence]
    rw [Int.cast_sub,
      LinearMap.sub_apply, unit, unit]
  apply le_antisymm
  · rintro _ ⟨v, rfl⟩
    change H v ∈ _
    rw [← Finset.univ_sum_single v, map_sum]
    refine Submodule.sum_mem _ fun t _ => ?_
    rw [col]
    exact (le_iSup (fun j => LinearMap.range (difference K E (e j).1 (e j).2)) t)
      (LinearMap.mem_range_self _ (v t))
  · refine iSup_le fun t => ?_
    rintro _ ⟨x, rfl⟩
    exact ⟨Pi.single t x, col t x⟩

end ComponentCosts.Slots
