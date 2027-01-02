import Bic.DenseGrid

/-! # The first effective scale at a good sample -/
noncomputable section
open Set
namespace Bic.Rank

variable {X : Type*} [PseudoMetricSpace X] {a b : ℝ → X}
    {L D ε ρ κ p q d w z v r : ℝ}

def Trigger (a b : ℝ → X) (L D ε κ p d w r : ℝ) : Prop :=
  262144*ε ≤ κ*r^2 ∨ ∃ q z, Touch a b L D ε κ q d z ∧
    |w-z| ≤ r/2 ∧ 262144*ε ≤ |p-q| * r

lemma Touch.lower (h : Touch a b L D ε κ p d w)
    (g : Touch a b L D ε κ q d z) (hv : v ∈ Bic.Rank.zone L d) :
    (p-q)*(v-z)-ε ≤ err a b L κ p d v := by
  have h₁ := h.upper z (g.zone g.width (by rw [sub_self,abs_zero]; linarith only [g.width,g.shift]))
  have h₂ := g.upper v hv
  have h₃ := g.close
  unfold err
  unfold score support at h₁ h₂ h₃ ⊢
  linarith only [h₁,h₂,h₃]

lemma Touch.err_ge (h : Touch a b L D ε κ p d w) (hv : |v-w| ≤ D/16) :
    0 ≤ err a b L κ p d v :=
  sub_nonneg.mpr (h.upper v (h.zone h.width hv))

lemma Grid.Sample.first {i : Grid.Idx} (H : Regime L D ε ρ κ)
    (h : Grid.Sample a b L D κ ε ρ i w) :
    ¬ Trigger a b L D ε κ (Grid.tilt D ε i.1) (Grid.offset ρ i.2) w ρ := by
  have hρ := H.mesh
  have he := H.eps
  have hd := H.mesh_small
  have hp : |w+ρ-w| ≤ D/16 := abs_le.mpr ⟨by linarith,by linarith⟩
  have hm : |w-ρ-w| ≤ D/16 := abs_le.mpr ⟨by linarith,by linarith⟩
  rintro (hh|⟨q,z,g,hz,hq⟩)
  · linarith only [hh,H.flat,he]
  obtain ⟨hl,hr⟩ := abs_le.mp hz
  rcases le_total q (Grid.tilt D ε i.1) with ha|ha
  · rw [abs_of_nonneg (sub_nonneg.mpr ha)] at hq
    have hv := h.toTouch.lower g (h.toTouch.zone h.width hp)
    linarith only [hv,h.low,h.toTouch.err_ge hm,hq,he,mul_le_mul_of_nonneg_left hl
      (sub_nonneg.mpr ha)]
  · rw [abs_of_nonpos (sub_nonpos.mpr ha)] at hq
    have hv := h.toTouch.lower g (h.toTouch.zone h.width hm)
    linarith only [hv,h.low,h.toTouch.err_ge hp,hq,he,mul_le_mul_of_nonneg_left hr
      (sub_nonneg.mpr ha)]

namespace Grid
def step (ρ : ℝ) (k : ℕ) := 2^k*ρ

lemma step_pos (h : 0 < ρ) (k : ℕ) : 0 < step ρ k := by unfold step; positivity

lemma step_next (ρ : ℝ) (k : ℕ) : step ρ (k+1) = 2*step ρ k := by
  unfold step; rw [pow_succ]; ring

lemma step_base (h : 0 < ρ) (k : ℕ) : ρ ≤ step ρ k := by
  exact le_mul_of_one_le_left h.le (one_le_pow₀ (by norm_num))

lemma triggered (H : Regime L D ε ρ κ) (a b : ℝ → X) (p d w : ℝ) :
    ∃ k, Trigger a b L D ε κ p d w (step ρ k) := by
  have hp := H.mesh
  have hc := H.curv
  obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt (262144*ε/(κ*ρ^2)) (by norm_num : (1:ℝ) < 2)
  refine ⟨k,Or.inl ?_⟩
  have hv := (div_lt_iff₀ (by positivity : 0 < κ*ρ^2)).mp hk
  have he : (2:ℝ)^k ≤ ((2:ℝ)^k)^2 := by
    rw [sq]; exact le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by norm_num))
  unfold step
  linarith only [hv,mul_le_mul_of_nonneg_right he (by positivity : 0 ≤ κ*ρ^2)]

end Grid
end Bic.Rank
