import Light.RadialDimension
import Light.RadialLength

namespace Light
open Filter

/-- Arclength geodesics, using an isometry on the closed parameter interval. -/
def Geodesic (X : Type*) [MetricSpace X] : Prop :=
  ∀ x y : X, ∃ γ : ℝ → X, γ 0 = x ∧ γ (dist x y) = y ∧
    ∀ a ∈ Set.Icc 0 (dist x y), ∀ b ∈ Set.Icc 0 (dist x y), dist (γ a) (γ b) = dist a b

variable {X : Type*} [MetricSpace X]

theorem Geodesic.interpolates (g : Geodesic X) : Interpolates X := by
  intro x y u hu huv
  obtain ⟨γ,hx,hy,hi⟩ := g x y
  have hu' : u ∈ Set.Icc 0 (dist x y) := ⟨hu,huv⟩
  refine ⟨γ u, ?_, ?_⟩
  · have hh := hi 0 (show (0:ℝ) ∈ Set.Icc 0 (dist x y) from ⟨le_rfl,dist_nonneg⟩) u hu'
    rwa [hx, dist_comm (0:ℝ), Real.dist_eq, sub_zero, abs_of_nonneg hu] at hh
  · have hh := hi u hu' (dist x y) (show dist x y ∈ Set.Icc 0 (dist x y) from ⟨dist_nonneg,le_rfl⟩)
    rwa [hy, dist_comm u, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr huv)] at hh

theorem radial_main [Nontrivial X] (g : Geodesic X)
    (hg : liminf (coverRatio X) atTop = 0) :
    UniformRadial X ∧ IsLeast {n | AdmitsLightMap X n} 1 :=
  ⟨radial_criterion g.interpolates hg, radial_dimension g.interpolates hg⟩

theorem radial_length_main [Nontrivial X] [MeasurableSpace X] [BorelSpace X]
    (g : Geodesic X) {A : ℝ} (hA : LinearLength X A) (o : X) :
    LipschitzWith 1 (dist o) ∧ Controls (dist o) (Real.exp (3000*A)) :=
  radial_exponential g.interpolates hA o

end Light
