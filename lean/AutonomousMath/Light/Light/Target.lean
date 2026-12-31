import Light.LocalFailure
import Mathlib.Analysis.InnerProductSpace.PiL2

namespace Light

/-- The CN inequality, quantified over a single midpoint for each pair. -/
def CN (Y : Type*) [MetricSpace Y] : Prop :=
  ∀ a b : Y, ∃ m : Y, dist a m = dist a b / 2 ∧ dist b m = dist a b / 2 ∧
    ∀ z : Y, dist z m ^ 2 ≤ (dist a z ^ 2 + dist z b ^ 2) / 2 - dist a b ^ 2 / 4

theorem CN.midpoint {Y : Type*} [MetricSpace Y] (cn : CN Y) : MidpointPower Y 2 1 := by
  intro a b
  obtain ⟨m,_,_,hh⟩ := cn a b
  refine ⟨m, fun z => ?_⟩
  simp only [Real.rpow_two,one_mul]
  linarith [hh z]

variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]

theorem of_norm_power {p κ : ℝ}
    (h : ∀ u v : Y, ‖u‖ ^ p + κ * ‖v‖ ^ p ≤ (‖u+v‖ ^ p + ‖u-v‖ ^ p)/2) :
    MidpointPower Y p κ := by
  intro a b
  let m := (2:ℝ)⁻¹ • (a + b)
  let u := (2:ℝ)⁻¹ • (a - b)
  refine ⟨m,fun z => ?_⟩
  have plus : u + (m - z) = a - z := by dsimp [m,u]; module
  have minus : u - (m - z) = z - b := by dsimp [m,u]; module
  have ha := h u (m-z)
  rw [plus,minus,show ‖u‖ = ‖a-b‖ / 2 by
    dsimp [u]; rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num)];ring] at ha
  rw [dist_comm z m]
  simpa only [dist_eq_norm] using ha

end Light
