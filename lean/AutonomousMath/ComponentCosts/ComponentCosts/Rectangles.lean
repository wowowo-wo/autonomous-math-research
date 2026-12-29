import ComponentCosts.Basic

/-! A rectangular linear map as a matrix of endomorphisms of one block. -/

namespace ComponentCosts.Budget

open Module
open scoped Classical

variable {K E : Type} [Field K] [AddCommGroup E] [Module K E] {m n p : ℕ}

/-- Embed the input block and read off the output block. -/
def entries (F : (Fin n → E) →ₗ[K] (Fin m → E)) (i : Fin m) (j : Fin n) :
    Module.End K E :=
  (LinearMap.proj i).comp (F.comp (LinearMap.single K (fun _ : Fin n => E) j))

/-- Sum each row against the input vector. -/
def assemble (M : Fin m → Fin n → Module.End K E) :
    (Fin n → E) →ₗ[K] (Fin m → E) :=
  LinearMap.pi fun i => LinearMap.lsum K (fun _ : Fin n => E) K (M i)

theorem entries_assemble (M : Fin m → Fin n → Module.End K E) :
    entries (assemble M) = M := by
  funext i j
  apply LinearMap.ext
  intro x
  exact LinearMap.lsum_piSingle K (fun _ : Fin n => E) K (M i) j x

theorem entries_comp (D : (Fin n → E) →ₗ[K] (Fin m → E))
    (C : (Fin p → E) →ₗ[K] (Fin n → E)) (s : Fin m) (t : Fin p) :
    entries (D.comp C) s t = ∑ i, entries D s i * entries C i t := by
  apply LinearMap.ext
  intro x
  rw [LinearMap.sum_apply]
  let v := C (Pi.single t x)
  let row : (Fin n → E) →ₗ[K] E := (LinearMap.proj s).comp D
  change row v = ∑ i, row (Pi.single i (v i))
  exact (congrArg row (Finset.univ_sum_single v).symm).trans
    (map_sum row (fun i => Pi.single i (v i)) Finset.univ)

theorem entries_injective :
    Function.Injective (entries (K := K) (E := E) (m := m) (n := n)) := by
  intro F G h
  apply LinearMap.pi_ext
  intro j x
  funext i
  exact LinearMap.congr_fun (congrFun (congrFun h i) j) x

theorem entries_id (i j : Fin n) :
    entries (LinearMap.id : Module.End K (Fin n → E)) i j =
      if i = j then 1 else 0 := by
  by_cases h : i = j
  · subst j
    rw [ite_eq_left rfl]
    apply LinearMap.ext
    intro x
    change (Pi.single i x : Fin n → E) i = x
    rw [Pi.single_eq_same]
  · rw [ite_eq_right h]
    apply LinearMap.ext
    intro x
    change (Pi.single j x : Fin n → E) i = 0
    rw [Pi.single_eq_of_ne h]

theorem entries_zero (i : Fin m) (j : Fin n) :
    entries (0 : (Fin n → E) →ₗ[K] (Fin m → E)) i j = 0 := by
  apply LinearMap.ext
  intro x
  rfl

end ComponentCosts.Budget
