import FourBalls.Gap
import FourBalls.Diameter

/-! # Equal radii and the supremal excess over half the diameter -/


namespace FourBalls
noncomputable section


open scoped ENNReal
variable {X : Type*} [PseudoMetricSpace X]

def excess (X : Type*) [PseudoMetricSpace X] : ℝ≥0∞ :=
  ⨆ a : X, ⨆ b : X, ⨆ c : X, ⨆ d : X, ENNReal.ofReal (radius a b c d - diam a b c d/2)

theorem radius_bound {h : ℝ} (eq : Equal X h) (hh : 0 ≤ h) (a b c d : X) :
    radius a b c d ≤ diam a b c d/2 + h := by
  obtain ⟨x,m⟩ := eq a b c d _ (bounds a b c d)
  have nn := (bounds a b c d).p0
  exact defect_le (x := x) (by linarith) (by
    constructor <;> linarith only [m.xa,m.xb,m.xc,m.xd])

theorem excess_eq (X : Type*) [PseudoMetricSpace X] : E₄ X = excess X := by
  apply le_antisymm
  · by_cases top : excess X = ⊤
    · rw [top];exact le_top
    have lim : E₄ X ≤ ENNReal.ofReal (excess X).toReal := by
      apply threshold_limit ENNReal.toReal_nonneg
      intro h he a b c d r v
      have q : ENNReal.ofReal (radius a b c d - diam a b c d/2) ≤ excess X :=
        le_iSup_of_le a (le_iSup_of_le b (le_iSup_of_le c (le_iSup_of_le d le_rfl)))
      have g := ENNReal.toReal_mono top q
      rw [ENNReal.toReal_ofReal (sub_nonneg.mpr (radius_between a b c d).1)] at g
      have lt : radius a b c d < r+h := by linarith [v.diameter]
      obtain ⟨x,m⟩ := better lt
      exact ⟨x,by constructor <;> linarith only [m.xa,m.xb,m.xc,m.xd]⟩
    rwa [ENNReal.ofReal_toReal top] at lim
  refine le_iInf fun e => ?_
  refine iSup_le fun a => iSup_le fun b => iSup_le fun c => iSup_le fun d => ?_
  apply ENNReal.ofReal_le_ofReal
  linarith [radius_bound e.property.2 e.property.1 a b c d]

end
end FourBalls
