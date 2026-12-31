import Light.MidDerivative
import Light.MeshLimit
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

namespace Light
open Set MeasureTheory
variable {X : Type*} [MetricSpace X] [CompleteSpace X]
  {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- The real-curve differentiability formulation of the Radon–Nikodým property. -/
def CurveRNP (Y : Type*) [NormedAddCommGroup Y] [NormedSpace ℝ Y] : Prop :=
  ∀ f : ℝ → Y, (∃ K, LipschitzWith K f) → ∀ᵐ t : ℝ, DifferentiableAt ℝ f t

theorem CurveRNP.derivative (h : CurveRNP Y) : CurveDerivative Y := by
  intro f hf
  have hex : ∃ t ∈ Ioo (0 : ℝ) 1, DifferentiableAt ℝ f t := by
    by_contra! bad
    have zero := measure_mono_null
      (show Ioo (0 : ℝ) 1 ⊆ {t | ¬ DifferentiableAt ℝ f t} from fun t ht => bad t ht)
      (ae_iff.mp (h f hf))
    simp [Real.volume_Ioo] at zero
  obtain ⟨t,ht,dt⟩ := hex
  exact ⟨t,ht,_,dt.hasDerivAt⟩

/-- On the selected curve every interior point fails norm differentiability. -/
theorem MeshSystem.nowhere (M : MeshSystem X) {C : ℝ} (hc : 0 < C)
    {f : X → Y} (light : Controls f C) :
    ∃ g : ℝ → X, LipschitzWith 1 g ∧
      ∀ t ∈ Ioo (0 : ℝ) 1, ∀ v : Y, ¬ HasDerivAt (f ∘ g) v t := by
  obtain ⟨g,hg,err⟩ := M.curve hc light
  refine ⟨g,hg,?_⟩
  intro t ht
  have := M.pos
  apply no_derivative_of_midpoints _ _ (show 0 < M.τ / (4*C) by positivity)
  intro r hr
  obtain ⟨j,hj,dj⟩ := M.small hc r hr
  obtain ⟨a,b,ha,hb,len,bad⟩ := err j hj t ⟨ht.1.le,ht.2.le⟩
  refine ⟨a,b,ha,hb,len.trans_lt dj,?_⟩
  rw [len,div_mul_eq_mul_div]
  exact bad

/-- Proposition on transverse midpoint chains, with the edge data given
directly in the complete ambient metric space. -/
theorem MeshSystem.obstruction (M : MeshSystem X) (hY : CurveRNP Y) :
    ¬ ∃ (f : X → Y) (K : NNReal) (C : ℝ), LipschitzWith K f ∧ 0 < C ∧ Controls f C := by
  rintro ⟨f,K,C,lip,hc,light⟩
  obtain ⟨g,hg,bad⟩ := M.nowhere hc light
  obtain ⟨t,ht,v,hv⟩ := hY.derivative (f ∘ g) ⟨_,lip.comp hg⟩
  exact bad t ht v hv

end Light
