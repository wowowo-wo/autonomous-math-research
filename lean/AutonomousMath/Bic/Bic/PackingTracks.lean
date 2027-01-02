import Bic.PowerEndpoint
import Bic.Transport
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! # Growth at one center implies tracking from every basepoint -/
noncomputable section
open Set Filter
namespace Bic.Rank
variable {X Y : Type*} [MetricSpace X] [MetricSpace Y]
  {o : X} {p z : Y} {F : X → Y} {e t α K R₀ : ℝ}

lemma sublinear_power {C γ d ε : ℝ} (hγ : γ < 1) (hε : 0 < ε) :
    ∃ R > (0:ℝ), ∀ t ≥ R, C*t^γ + d ≤ ε*t := by
  have ht := tendsto_rpow_atTop (show 0 < 1-γ by linarith)
  obtain ⟨R,hR⟩ := eventually_atTop.1 (ht.eventually (eventually_ge_atTop (2*C/ε)))
  refine ⟨max 1 (max R (2*d/ε)),by positivity,?_⟩
  intro t h
  obtain ⟨h₀,h₁⟩ := max_le_iff.mp h
  obtain ⟨h₂,h₃⟩ := max_le_iff.mp h₁
  have hp : 0 < t := by linarith
  have he : 2*C/ε ≤ t^(1-γ) := hR t h₂
  rw [Real.rpow_sub hp,Real.rpow_one,div_le_div_iff₀ hε (by positivity)] at he
  linarith only [he,(div_le_iff₀ hε).mp h₃]

namespace Radial
variable (A : Radial X o) (B : Radial Y p)

set_option maxRecDepth 4096 in
theorem packing_tracking (h : PowerBound z K α R₀) (hc : Hyperconvex Y)
    (hK : 1 ≤ K) (hα : 0 ≤ α) (hα' : α < 1/2)
    (hf : Rough F e) (hp : dist (F o) p ≤ e)
    (ht : 1 ≤ t) (ht' : R₀ ≤ t) (hz : dist z p + 2*e ≤ t) (x : X) :
    dist (F (A.path x t)) (B.path (F x) t) ≤
      multiplier (factor K α (4*e)) (1-decay α) * t^(1-decay α) + 3*e := by
  have he := hf.nonneg
  have htp : 0 < t := by linarith
  have hC : 0 < factor K α (4*e) := by
    exact lt_of_lt_of_le (by positivity) (factor_ge K α (by positivity : 0 ≤ 4*e))
  have hg : 1-decay α < 1 := by unfold decay; linarith
  let L := min (dist o x) (dist p (F x))
  rcases le_total L t with hl|hl
  · have hv := multiplier_pos (C := factor K α (4*e)) hC hg
    exact (A.tail_error B hf hp x hl).trans (le_add_of_nonneg_left (by positivity))
  have hpre (l : ℝ) (hll : l ∈ Icc t L) (u : ℝ) (hu : u ∈ Icc 0 l) :
      excess (F ∘ A.path x) (B.path (F x)) l u ≤ factor K α (4*e)*l^(1-decay α) := by
    have h₁ := hll.2.trans (min_le_left _ _)
    have h₂ := hll.2.trans (min_le_right _ _)
    have hs := hll.1
    refine h.excess_bound hc hK hα (ht.trans hs) (by linarith)
      ((hf.image (A.test x)).restrict h₁)
      (((B.test (F x)).rough_of_nonneg (by linarith : 0 ≤ 4*e)).restrict h₂) ?_ ?_ hu
    · intro v hv
      simp only [Function.comp_apply]
      linarith only [hz,hp,hs,hv.2,hf.le o (A.path x v),
        (A.position x hv.1 (hv.2.trans h₁)).1,dist_comm p (F o),
        dist_triangle4 z p (F o) (F (A.path x v))]
    · intro v hv
      linarith only [hz,he,hs,hv.2,(B.position (F x) hv.1 (hv.2.trans h₂)).1,
        dist_triangle z p (B.path (F x) v)]
  have hh := endpoint_power htp hl le_rfl hC (by unfold decay; linarith) hg hpre
  have hb := chord_bound (f := fun r => dist (F (A.path x r)) (B.path (F x) r))
    (L := L) (e := 3*e) (by rw [A.zero,B.zero]; linarith)
    (A.tail_error B hf hp x le_rfl) htp hl
  unfold excess at hh
  simp only [Function.comp_apply] at hh
  linarith only [hh,hb]

theorem sparse_tracks (h : Sparse z) (hc : Hyperconvex Y) (hf : Rough F e) :
    A.Tracks B F := by
  obtain ⟨K,α,R₀,hK,hα,hα',hh⟩ := h
  intro ε hε
  let E := max e (dist (F o) p)
  obtain ⟨R,hR,h₁⟩ := sublinear_power (C := multiplier (factor K α (4*E)) (1-decay α))
    (γ := 1-decay α) (d := 3*E) (by unfold decay; linarith) hε
  refine ⟨max (max R 1) (max R₀ (dist z p + 2*E)),by positivity,?_⟩
  intro u hu x
  obtain ⟨h₂,h₃⟩ := max_le_iff.mp hu
  exact (A.packing_tracking B hh hc hK hα hα' (hf.mono (le_max_left _ _))
    (le_max_right _ _) (max_le_iff.mp h₂).2 (max_le_iff.mp h₃).1 (max_le_iff.mp h₃).2 x).trans
    (h₁ u (max_le_iff.mp h₂).1)

end Radial
end Bic.Rank
