import SumRank.Homogeneous
import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-! # The extraction bound is uniform in the assignment threshold -/


namespace SumRank
noncomputable section
open Finset Equiv

theorem extraction (r : ℕ) {η : ℝ} (pos : 0 < η) (lt : η < 1) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ (A : Fin n → Fin n → ℝ) (B : ℝ), 0 ≤ B →
      (∀ i j, i ≠ j → B < loss A i j) → Minor A r ((1-η)*B) := by
  have h : 0 < 2 + 2*(r : ℝ) := by have := Nat.cast_nonneg (α := ℝ) r; linarith
  obtain ⟨k,kbig⟩ := exists_nat_gt ((2+2*(r:ℝ))/η)
  have kp : 0 < k := by exact Nat.cast_pos (α := ℝ) |>.mp ((div_pos h pos).trans kbig)
  let m := 2*r+4+r*k+r
  obtain ⟨u,quads⟩ := quadruples m
  obtain ⟨N,ts⟩ := triples u
  refine ⟨N,?_⟩
  intro n hn A B nn ls
  let e := η*B/(2+2*(r:ℝ))
  have en : 0 ≤ e := div_nonneg (mul_nonneg pos.le nn) h.le
  have near : (1-η)*B ≤ B-(2+2*r)*e := by
    have := mul_div_cancel₀ (η*B) h.ne'
    dsimp only [e]
    linarith
  have far : (1-η)*B ≤ (k:ℝ)*e := by
    apply le_trans (b := B)
    · linarith [mul_nonneg pos.le nn]
    dsimp only [e]
    rw [← mul_div_assoc,le_div_iff₀ h]
    have aux := mul_le_mul_of_nonneg_right ((div_lt_iff₀ pos).mp kbig).le nn
    linarith
  have nn' := mul_nonneg (sub_nonneg.mpr lt.le) nn
  obtain ⟨a,inj,z⟩ := ts (fun i j => A (Fin.castLE hn i) (Fin.castLE hn j))
  let b := Fin.castLE hn ∘ a
  let C (i j : Fin u) := A (b i) (b j)
  have bc : Function.Injective b := (Fin.castLE_injective _).comp inj
  obtain ⟨s,mono,choice⟩ := quads C e
  apply Minor.pull b
  apply Minor.pull s
  rcases choice with sm|bg
  · exact flat_case (by unfold m; omega) (fun _ _ hij => ls _ _ (bc.ne (mono.injective.ne hij)))
      sm (z.restrict mono) nn' en near
  exact separated _ (by unfold m; omega) kp nn' en far bg

end
end SumRank
