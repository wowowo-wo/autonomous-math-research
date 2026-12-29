import RobustWeights.Blocks
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # An interval of prescribed total mass -/

namespace RobustWeights
noncomputable section
open Finset intervalIntegral

variable {X : Type*} [Fintype X]

/-- A positive-width interval that supplies exactly the prescribed mass. -/
structure Window (d : X → X → ℝ) (a B T : ℝ) : Prop where
  bottom : 0 ≤ B
  width : B < T
  amount : (∫ t in B..T, mass d t) = a

/-- Normalize the integral of an individual component share. -/
def share (d : X → X → ℝ) (a B T : ℝ) (x : X) : ℝ :=
  (∫ t in B..T, part d x t) / a

variable {d : X → X → ℝ} {a B C T : ℝ}

theorem exists_window (m : Metric d) (nn : 0 ≤ T)
    (cap : a ≤ ∫ t in (0:ℝ)..T, mass d t) (ha : 0 < a) :
    ∃ B, Window d a B T := by
  let area (b : ℝ) := ∫ t in b..T, mass d t
  have cont : Continuous area := by
    have flip : area = fun b => -(∫ t in T..b, mass d t) :=
      funext fun b => integral_symm T b
    rw [flip]
    exact (continuous_primitive (mass_int m) T).neg
  have ha' : a ∈ Set.Icc (area T) (area 0) := ⟨by simpa [area] using ha.le, cap⟩
  obtain ⟨b, hb, e⟩ := intermediate_value_Icc' nn cont.continuousOn ha'
  refine ⟨b, hb.1, lt_of_le_of_ne hb.2 ?_, e⟩
  rintro rfl
  simp [area] at e
  exact ha.ne e

theorem mass_strict [Nonempty X] (m : Metric d) (T : ℝ) :
    StrictAnti fun b => ∫ t in b..T, mass d t := by
  intro b c h
  have lower : c - b ≤ ∫ t in b..c, mass d t := by
    calc
      _ = ∫ _ in b..c, (1:ℝ) := by simp
      _ ≤ _ := integral_mono_on h.le intervalIntegrable_const (mass_int m b c)
        (fun t _ => mass_one m t)
  have join := integral_add_adjacent_intervals (mass_int m b c) (mass_int m c T)
  linarith

theorem Window.unique [Nonempty X] (u : Window d a B T) (v : Window d a C T)
    (m : Metric d) : B = C :=
  (mass_strict m T).injective (u.amount.trans v.amount.symm)

theorem Window.positive [Nonempty X] (u : Window d a B T) (m : Metric d) : 0 < a := by
  have h := mass_strict m T u.width
  simpa only [integral_same, u.amount] using h

theorem Window.share_pos (u : Window d a B T) (m : Metric d) (x : X) :
    0 < share d a B T x := by
  let : Nonempty X := ⟨x⟩
  refine div_pos ?_ (u.positive m)
  calc
    _ < (T - B) * part d x T := mul_pos (sub_pos.mpr u.width) (part_pos _ _ _)
    _ = ∫ _ in B..T, part d x T := by simp
    _ ≤ _ := integral_mono_on u.width.le intervalIntegrable_const (part_int _ _ _ _)
      (fun _ h => decreasing d x h.2)

theorem Window.sum [Nonempty X] (u : Window d a B T) (m : Metric d) :
    ∑ x, share d a B T x = 1 := by
  have norm := u.amount
  unfold mass at norm
  rw [integral_finsetSum (s := univ) (f := part d) (fun x _ => part_int d x B T)] at norm
  unfold share
  rw [← sum_div, norm, div_self (u.positive m).ne']

end
end RobustWeights
