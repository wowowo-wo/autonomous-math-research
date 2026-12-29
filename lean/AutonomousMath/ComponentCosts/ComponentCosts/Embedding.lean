import ComponentCosts.GermMatrix
import ComponentCosts.CornerRep

namespace ComponentCosts.Observations

open Systems Filter

variable {μ ρ : ℝ} {S : Set ℝ} {K L : Type} [Field K] [Field L] {d e : ℕ}

/-- The change of width is exactly the dimension of a representation
of the source field over an ultrapower of the target field. -/
theorem embedding_criterion (hμ : 1 ≤ μ) (hρ : 1 ≤ ρ) (bad : LocalObstruction S (μ*μ) ρ)
    (hd : 0 < d) (he : 0 < e) :
    (∀ P : Input 1, P.onScales S → P.resolved ρ →
      e * P.cost hμ K d ≤ d * P.cost hμ L e) ↔
    e ∣ d ∧ ∃ (ι : Type) (U : Ultrafilter ι),
      Nonempty (L →+* Rep (Germ (U : Filter ι) K) (d / e)) := by
  rw [universal_comparison hμ hρ hd he, or_iff_right (not_not.mpr bad)]
  constructor
  · intro tr
    obtain ⟨ι,U,⟨f⟩⟩ := transfer_ultrapower_iff.mp tr
    exact ⟨width_dvd hd he tr,ι,U,restrict_corner he ((repUltra K d U).toRingHom.comp f)⟩
  · rintro ⟨dvd,ι,U,⟨f⟩⟩
    obtain ⟨g⟩ := extend_corner dvd f
    exact transfer_of_germ ((repUltra K d U).symm.toRingHom.comp g)

/-- When the source field is finite, no enlargement of the target field is needed. -/
theorem finite_embedding_criterion [Finite L] (hμ : 1 ≤ μ) (hρ : 1 ≤ ρ)
    (bad : LocalObstruction S (μ*μ) ρ) (hd : 0 < d) (he : 0 < e) :
    (∀ P : Input 1, P.onScales S → P.resolved ρ →
      e * P.cost hμ K d ≤ d * P.cost hμ L e) ↔
    e ∣ d ∧ Nonempty (L →+* Rep K (d / e)) := by
  rw [universal_comparison hμ hρ hd he, or_iff_right (not_not.mpr bad)]
  constructor
  · intro tr
    obtain ⟨f⟩ := transfer_finite_iff.mp tr
    exact ⟨width_dvd hd he tr,restrict_corner he f⟩
  · rintro ⟨dvd,⟨f⟩⟩
    exact transfer_finite_iff.mpr (extend_corner dvd f)

end ComponentCosts.Observations
