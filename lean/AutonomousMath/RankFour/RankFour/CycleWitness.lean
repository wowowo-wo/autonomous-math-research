import RankFour.FourCycle
import RankFour.CycleData
import Mathlib.Tactic.FinCases

/-! Simultaneous test witnesses with a shared spare space. -/

namespace RankFour.CycleGraph.Data

open Module

variable {I T K E F : Type} [Field K] [AddCommGroup E] [Module K E] [AddCommGroup F] [Module K F]

abbrev Ambient (F E : Type) := (Slot → E) × F

def Xaxis (i : Slot) : E →ₗ[K] Ambient F E :=
  (LinearMap.single K (fun _ : Slot => E) i).prod 0

def Yaxis (i : Slot) : Ambient F E →ₗ[K] E :=
  (LinearMap.proj i).comp (LinearMap.fst K (Slot → E) F)

theorem axes (i j : Slot) : (Yaxis (K := K) (F := F) (E := E) i).comp (Xaxis j) =
    if i = j then LinearMap.id else 0 := by
  ext x
  change (Xaxis (K := K) (F := F) j x).1 i = _
  split
  · next h => subst i; simp [Xaxis]
  · next h => simp [Xaxis, Pi.single_eq_of_ne h]

private def put (R : Slot → End K E) (Q : E →ₗ[K] F) : E →ₗ[K] Ambient F E :=
  (LinearMap.pi R).prod Q

private def read (L : Slot → End K E) (J : F →ₗ[K] E) : Ambient F E →ₗ[K] E :=
  ((LinearMap.lsum K (fun _ : Slot => E) K L).comp (LinearMap.fst K _ _)) +
    J.comp (LinearMap.snd K _ _)

private theorem read_axis (L : Slot → End K E) (J : F →ₗ[K] E) (i : Slot) (x : E) :
    read L J (Xaxis (K := K) i x) = L i x := by
  change (∑ j, L j ((Xaxis (K := K) (F := F) i x).1 j)) + J 0 = _
  rw [map_zero, add_zero, Finset.sum_eq_single i]
  · simp [Xaxis]
  · intro j _ n
    simp [Xaxis, Pi.single_eq_of_ne n]
  · simp [Xaxis]

private theorem axis_put (R : Slot → End K E) (Q : E →ₗ[K] F) (i : Slot) (x : E) :
    Yaxis (K := K) i (put R Q x) = R i x := rfl

theorem witness (g : Data I T) (F : Type) [AddCommGroup F] [Module K F]
    (v : I → (End K E)ˣ) (t : T)
    (fit : FourCycle.Fits (g.factor v t 0) (g.factor v t 1) (g.factor v t 2) (g.factor v t 3) F) :
    ∃ (X : E →ₗ[K] Ambient F E) (Y : Ambient F E →ₗ[K] E),
      Y.comp X = LinearMap.id ∧
      (∀ i x, Y (Xaxis (K := K) i x - Xaxis (K := K) (i+1) ((g.factor v t i).val x)) = 0) ∧
      (∀ i x, Yaxis (K := K) i (X x) - ((g.factor v t i)⁻¹).val (Yaxis (K := K) (i+1) (X x)) = 0) := by
  obtain ⟨L₀,L₁,L₂,L₃,R₀,R₁,R₂,R₃,J,Q,h₀,h₁,h₂,h₃,g₁,g₂,g₃,g₀,diag⟩ := fit
  let R := ![R₀,R₁,R₂,R₃]
  let L := ![L₀,L₁,L₂,L₃]
  have l : ∀ i : Slot, L i = L (i+1) * (g.factor v t i).val := by
    intro i
    fin_cases i
    · exact h₀
    · exact h₁
    · exact h₂
    · exact h₃
  have r : ∀ i : Slot, R (i+1) = (g.factor v t i).val * R i := by
    intro i
    fin_cases i
    · exact g₁
    · exact g₂
    · exact g₃
    · exact g₀
  refine ⟨put R Q,read L J,?_,?_,?_⟩
  · ext x
    change (∑ i, L i (R i x)) + J (Q x) = x
    rw [Fin.sum_univ_four]
    exact LinearMap.congr_fun diag x
  · intro i x
    rw [map_sub, read_axis, read_axis, l i, mul_apply_eq_comp, sub_self]
  · intro i x
    rw [axis_put, axis_put, r i, ← mul_apply_eq_comp, ← mul_assoc, Units.inv_mul, one_mul,
      sub_self]

end RankFour.CycleGraph.Data
