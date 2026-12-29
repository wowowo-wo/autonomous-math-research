import FourBalls.Median
import Mathlib.Basic.ENNReal.Real

/-! # Uniform errors as extended nonnegative reals -/


namespace FourBalls
noncomputable section


open scoped ENNReal
variable {X : Type*} [PseudoMetricSpace X] {a b c d x : X}
  {p q r s h e L D : ℝ}

def Four (X : Type*) [PseudoMetricSpace X] (h : ℝ) :=
  ∀ (a b c d : X) (p q r s : ℝ), Compatible a b c d p q r s → ∃ x, Meets a b c d p q r s x h

def Equal (X : Type*) [PseudoMetricSpace X] (h : ℝ) :=
  ∀ (a b c d : X) (p : ℝ), Compatible a b c d p p p p → ∃ x, Meets a b c d p p p p x h

def threshold (P : ℝ → Prop) : ℝ≥0∞ :=
  ⨅ r : {x : ℝ // 0 ≤ x ∧ P x}, ENNReal.ofReal r.val

def D₃ (X : Type*) [PseudoMetricSpace X] := threshold (Triple X)
def D₄ (X : Type*) [PseudoMetricSpace X] := threshold (Four X)
def E₄ (X : Type*) [PseudoMetricSpace X] := threshold (Equal X)

theorem threshold_le {P : ℝ → Prop} (h : 0 ≤ e) (t : P e) :
    threshold P ≤ ENNReal.ofReal e :=
  iInf_le (fun r : {x : ℝ // 0 ≤ x ∧ P x} => ENNReal.ofReal r.val) ⟨e,h,t⟩

theorem threshold_near {P : ℝ → Prop} (fin : threshold P ≠ ⊤) (hh : 0 < h) :
    ∃ r, 0 ≤ r ∧ P r ∧ r < (threshold P).toReal + h := by
  have pos : 0 < (threshold P).toReal + h := by positivity
  have lt : threshold P < ENNReal.ofReal ((threshold P).toReal + h) := by
    exact (ENNReal.toReal_lt_toReal fin ENNReal.ofReal_ne_top).mp
      (by rw [ENNReal.toReal_ofReal pos.le]; linarith)
  unfold threshold at lt
  obtain ⟨r,hr⟩ := iInf_lt_iff.mp lt
  exact ⟨r.val,r.property.1,r.property.2,(ENNReal.ofReal_lt_ofReal_iff pos).mp hr⟩

theorem triples (fin : D₃ X ≠ ⊤) (hh : (D₃ X).toReal < h) : Triple X h := by
  obtain ⟨r,_,t,rh⟩ := threshold_near (P := Triple X) fin (sub_pos.mpr hh)
  rw [← D₃,add_sub_cancel] at rh
  intro a b c x y z hx hy hz hab hac hbc
  obtain ⟨j,hj,k,l⟩ := t a b c x y z hx hy hz hab hac hbc
  exact ⟨j,by linarith,by linarith,by linarith⟩

theorem equal_le_four (X : Type*) [PseudoMetricSpace X] : E₄ X ≤ D₄ X := by
  refine le_iInf fun r => threshold_le r.property.1 ?_
  exact fun a b c d p v => r.property.2 a b c d p p p p v

end
end FourBalls
