import Light.TwinDimension

namespace Light.Twin
open Set
noncomputable section
variable {p : Plan} {x y z : V} {j : ℕ}

open UniformSpace Charts Filter

/-- A concrete existence statement with no geometric input. The covering
bound is the lower bound only. The dimension here is Hausdorff dimension. -/
theorem one_dimensional :
    ∃ (B : Type) (_ : MetricSpace B), Nontrivial B ∧ CompactSpace B ∧
      Geodesic B ∧ dimH (univ : Set B) = 1 ∧
      (∀ t : ℝ, 2 ≤ t → ENNReal.ofReal (1/262144) ≤ coverRatio B t) ∧
      ∀ U : Set B, IsOpen U → U.Nonempty →
        dimH U = 1 ∧ (∀ n, ¬ AdmitsLightMap U n) ∧
        (∀ (Y : Type*) [NormedAddCommGroup Y] [NormedSpace ℝ Y], CurveRNP Y →
          ¬ ∃ (f : U → Y) (L : NNReal) (C : ℝ), LipschitzWith L f ∧ 0 < C ∧ Controls f C) ∧
        (∀ (Y : Type*) [MetricSpace Y],
          (∀ (x : ℕ → Y) (r : ℕ → ℝ), (∀ i, 0 < r i) →
            Tendsto r atTop (nhds 0) → PointedLimit Plane x r) →
          ¬ ∃ (f : U → Y) (L : NNReal) (C : ℝ), LipschitzWith L f ∧ 0 < C ∧ Controls f C) := by
  refine ⟨Limit quartic,inferInstance,pair _,compact _,geodesic _,quartic_dimension,
    lower _,fun U ho hn => ⟨open_dimension rapid_quartic ho hn,local_infinite _ ho hn,?_,?_⟩⟩
  · intro Y _ _ h
    exact local_rnp quartic h ho hn
  intro Y _ flat
  exact open_flat quartic ho hn (hilbert_cn (H:=Plane)) flat

end
end Light.Twin
