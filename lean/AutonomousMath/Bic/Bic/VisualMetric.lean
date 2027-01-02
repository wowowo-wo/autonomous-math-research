import Bic.SphereBoundary
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

/-! # The visual metric in the example -/
noncomputable section
open Set MeasureTheory
namespace Bic

lemma integral_weight : (∫ t : ℝ in Ioi 0, t * Real.exp (-t)) = 1 := by
  have hg := Real.Gamma_nat_eq_factorial 1
  norm_num at hg
  have hi := Real.integral_rpow_mul_exp_neg_mul_Ioi (by norm_num : (0:ℝ) < 2)
    (by norm_num : (0:ℝ) < 1)
  norm_num [hg] at hi
  exact hi

namespace ExtendsBicombing
variable {X : Type*} [MetricSpace X] {σ : X → X → ℝ → X} {o : X}
  {h : ExtendsBicombing ∅ σ}

def visualDistance (v w : h.Rays o) :=
  ∫ t : ℝ in Ioi 0, dist (v.val.val t) (w.val.val t) * Real.exp (-t)

theorem visual_eq (hs : ScalingRays σ o) (v w : h.Rays o) :
    visualDistance v w = dist (h.evalOne v) (h.evalOne w) := by
  have hh : visualDistance v w =
      ∫ t : ℝ in Ioi 0, t*Real.exp (-t)*dist (h.evalOne v) (h.evalOne w) := by
    apply setIntegral_congr_fun measurableSet_Ioi
    intro t ht
    dsimp only
    rw [h.eval_dist hs,max_eq_left (show 0 ≤ t from le_of_lt ht)]
    ring
  rw [hh,integral_mul_const,integral_weight,one_mul]

end ExtendsBicombing

open ExtendsBicombing Topology

/-- At the critical rate a single space admits both a singleton boundary
and a boundary isometric to its unit sphere. The sphere contains a closed
copy of the countable product of closed unit intervals. -/
theorem critical_visual_boundaries :
    ∃ X : Type, ∃ _ : MetricSpace X, ProperSpace X ∧ Hyper X ∧
    ∃ (o : X) (σ τ : X → X → ℝ → X) (hσ : ExtendsBicombing ∅ σ)
      (hτ : ExtendsBicombing ∅ τ), CriticalPacking o ∧
      (∃ z : hτ.Rays o, ∀ w : hτ.Rays o, w = z) ∧
      (∃ f : hσ.Rays o ≃ₜ Metric.sphere o 1, ∀ v w, visualDistance v w = dist (f v) (f w)) ∧
      IsCompact (Metric.sphere o 1) ∧ Hyper (Metric.sphere o 1) ∧
      ∃ g : HilbertCube → Metric.sphere o 1, IsClosedEmbedding g := by
  obtain ⟨X,m,hp,hh,o,τ,σ,hc,hτ,hσ,he,hu,hr,hs,hk,δ,hd,hz,f,hf,hg⟩ := critical_switch
  exact ⟨X,m,hp,hh,o,σ,τ,hσ,hτ,hc,hτ.singleton he hu,⟨hσ.evalHomeo hs hr,visual_eq hs⟩,
    isCompact_sphere _ _,hk,sphere_embedding hd hz f hf hg⟩

end Bic
