import Light.FiniteRounds
import Light.FlatEnergy

namespace Light
universe v
variable {X : Type*} [MetricSpace X] {a b : X} {L δ C : ℝ} {k : ℕ}

/-- One finite set works simultaneously for all targets satisfying the
quadratic midpoint inequality, with the same depth threshold as flat_quadratic. -/
theorem finite_flat_quadratic (c : 0 < C) (d : 0 < δ) (pos : 0 < k)
    (h : Rounds δ C (1 - 1/(2*(k:ℝ))) k a b L)
    (depth : 8*C^2/δ^2 < k) :
    ∃ W : Set X, W.Finite ∧ a ∈ W ∧ b ∈ W ∧
      ∀ (Y : Type v) [MetricSpace Y], MidpointPower Y 2 1 →
        ¬ ∃ f : W → Y, LipschitzWith 1 f ∧ Controls f C := by
  obtain ⟨W,hw,ha,hb,rounds⟩ := h.finite_subspace
  exact ⟨W,hw,ha,hb,fun _ _ mid => flat_quadratic mid c d pos rounds depth⟩

/-- The marks are independent even of the exponent and modulus. Every
larger subspace inherits the obstruction whenever the energy test succeeds. -/
theorem finite_flat_energy (c : 0 < C) (d : 0 < δ) (pos : 0 < k)
    (h : Rounds δ C (1 - 1/(2*(k:ℝ))) k a b L) :
    ∃ W : Set X, W.Finite ∧ a ∈ W ∧ b ∈ W ∧
      ∀ U : Set X, W ⊆ U → ∀ (Y : Type v) [MetricSpace Y] (p κ : ℝ),
        1 ≤ p → 0 < κ → MidpointPower Y p κ → 2 < k * (κ * (δ/(2*C)) ^ p) →
          ¬ ∃ f : U → Y, LipschitzWith 1 f ∧ Controls f C := by
  obtain ⟨W,hw,ha,hb,keep⟩ := h.finite_marks
  refine ⟨W,hw,ha,hb,?_⟩
  intro U hu Y _ p κ hp hk mid depth
  exact flat_energy hp hk mid c d pos (keep U hu (hu ha) (hu hb)) depth

end Light
