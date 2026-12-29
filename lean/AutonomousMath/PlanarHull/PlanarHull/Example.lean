import PlanarHull.HullCone
import PlanarHull.ConeNet
import PlanarHull.HullTransfer

/-! # One grid and a common choice of centers

For this grid the same centers witness the diameter packing in the cone
and the failure of local approximation, regardless of the injective
extension. A second choice of centers realizes all separable spaces.
-/


namespace PlanarHull
noncomputable section


open Filter Topology TopologicalSpace

theorem example_grid (ω : ℕ → ℝ) (nn : ∀ k, 0 ≤ ω k) (mono : Monotone ω)
    (large : ∀ n : ℕ, ∃ m : ℕ, (n:ℝ) ≤ ω m)
    (sub : Tendsto (fun k : ℕ => ω k / (k:ℝ)) atTop (𝓝 0)) :
    ∃ (w : ℤ → ℕ) (p : ℕ → Pt),
      (∀ x y, (man x y : ℝ) ≤ dist w x y ∧ dist w x y ≤ (man x y : ℝ) + 1 + ω (man x y)) ∧
      (∀ D : ConeData Pt, Nonempty (AsymptoticCone (gridMetric w) D ≃ᵢ (ℝ × ℝ))) ∧
      (∀ (X : Type*) [MetricSpace X] [Finite X], ∃ F : X → Hull w, Isometry F) ∧
      (∀ u : Ultrafilter ℕ, ∀ hu : (u : Filter ℕ) ≤ atTop,
        let D := hullData w (fun n => p (n+1)) u hu
        (¬ SeparableSpace (AsymptoticCone (hullMetric w) D)) ∧
          ∃ F : Packing.Parameter → AsymptoticCone (hullMetric w) D,
            (∀ a, Dist.dist (F a) (hullOrigin D) = 1) ∧
            ∀ a c, a ≠ c → Dist.dist (F a) (F c) = 2) ∧
      (∃ q : ℕ → Hull w, ∀ u : Ultrafilter ℕ, ∀ hu : (u : Filter ℕ) ≤ atTop,
        ∀ (X : Type*) [MetricSpace X] [SeparableSpace X],
          ∃ F : X → AsymptoticCone (hullMetric w) (Series.data q u hu), Isometry F) ∧
      Tendsto (fun n => Compare.error (dist w) hullDist (p n) (vertex w (p n)) n / n)
        atTop (𝓝 1) := by
  obtain ⟨w,upper,bands⟩ := plane ω nn mono large
  obtain ⟨p,h⟩ := Compare.diameter_packing bands
  refine ⟨w,p,fun x y => ⟨dist_ge w x y,upper x y⟩,cone_plane sub upper,?_,
    h.cone (hullMetric w) (Hull.injective w) (vertex w) (vertex_dist w),
    Series.all_separable bands,?_⟩
  · intro X _ _
    have m : Metric (@Dist.dist X _) :=
      ⟨_root_.dist_self,_root_.dist_comm,_root_.dist_triangle⟩
    obtain ⟨F,f⟩ := contains_finite bands m
    exact ⟨f.into,f.isometry⟩
  exact h.maximal (H := 0) (gridMetric w) (hullMetric w) (Hull.injective w) id
    (vertex w) (fun _ _ => rfl) (fun a => ⟨a,(dist_self w a).le⟩) (vertex_dist w)

end
end PlanarHull
