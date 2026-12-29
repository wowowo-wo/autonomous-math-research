import PlanarHull.Example
import PlanarHull.LocalInjective
import PlanarHull.Subdivision

/-! # The vertex metric of the unit-edge graph and its injective hull -/


namespace PlanarHull
noncomputable section


open Filter Topology TopologicalSpace
namespace Subdivision

variable {w : ℤ → ℕ}

instance vertices (w : ℤ → ℕ) : Nonempty (V w) := ⟨V.old (0,0)⟩

abbrev E (w : ℤ → ℕ) := LocalHull (distance (w := w))

def center (w : ℤ → ℕ) (p : Pt) : E w := localVertex (metric w) (V.old p)

theorem original (w : ℤ → ℕ) (p q : Pt) :
    localDist (center w p) (center w q) = dist w p q := by
  rw [center,center,local_vertex_dist,iso]

theorem finite_spaces (bands : ∀ k : ℕ, 0 < k → Nonempty (Band w (k*k)))
    (X : Type*) [MetricSpace X] [Finite X] :
    ∃ F : X → E w, ∀ x y, localDist (F x) (F y) = Dist.dist x y := by
  obtain ⟨T,_,isoT⟩ := Hull.embed (localMetric (metric w)) (local_injective (metric w))
    (center w) (original w)
  have m : Metric (@Dist.dist X _) :=
    ⟨_root_.dist_self,_root_.dist_comm,_root_.dist_triangle⟩
  obtain ⟨F,f⟩ := contains_finite bands m
  exact ⟨T ∘ f.into, fun x y => (isoT _ _).trans (f.distance x y)⟩

theorem boxes (bands : ∀ k : ℕ, 0 < k → Nonempty (Band w (k*k)))
    (I : Type*) [Fintype I] [Nonempty I] (L : ℝ) :
    ∃ F : (I → Set.Icc (0:ℝ) L) → E w, ∀ x y,
      IsLUB (Set.range fun i => |(x i).val-(y i).val|) (localDist (F x) (F y)) := by
  obtain ⟨T,_,isoT⟩ := Hull.embed (localMetric (metric w)) (local_injective (metric w))
    (center w) (original w)
  obtain ⟨F,f⟩ := cubes bands I L
  let z := fun (x : I → Set.Icc (0:ℝ) L) i => (x i).val
  refine ⟨fun x => T (f.into x),?_⟩
  intro x y
  rw [isoT,f.distance]
  obtain ⟨i,hi⟩ := supGap.max z x y
  apply IsGreatest.isLUB
  refine ⟨⟨i,hi⟩,?_⟩
  rintro _ ⟨j,rfl⟩
  exact supGap.le z x y j

theorem separable_spaces (bands : ∀ k : ℕ, 0 < k → Nonempty (Band w (k*k))) :
    ∃ q : ℕ → E w, ∀ u : Ultrafilter ℕ, ∀ hu : (u : Filter ℕ) ≤ atTop,
      ∀ (X : Type*) [MetricSpace X] [SeparableSpace X],
        ∃ F : X → AsymptoticCone (localMetric (metric w)) (Series.extensionData q u hu),
          Isometry F := by
  obtain ⟨q,e⟩ := Series.universal_injective (localMetric (metric w))
    (local_injective (metric w)) (center w) (original w) bands
  refine ⟨q,?_⟩
  intro u hu X _ _
  cases isEmpty_or_nonempty X with
  | inl empty => exact ⟨isEmptyElim,isometry_iff_dist_eq.mpr fun x => isEmptyElim x⟩
  | inr ne =>
    obtain ⟨F,lub⟩ := e u hu
    obtain ⟨z,h,k⟩ := separable (A := X)
    refine ⟨fun x => F ⟨z x,k x⟩,isometry_iff_dist_eq.mpr fun x y => ?_⟩
    exact (lub ⟨z x,k x⟩ ⟨z y,k y⟩).unique (h x y)

/-- Simultaneous conclusions on the unit subdivision, using the actual
extremal functions on all vertices, including newly inserted ones. -/
theorem unit_graph (ω : ℕ → ℝ) (nn : ∀ k, 0 ≤ ω k) (mono : Monotone ω)
    (large : ∀ n : ℕ, ∃ m : ℕ, (n:ℝ) ≤ ω m)
    (sub : Tendsto (fun k : ℕ => ω k / (k:ℝ)) atTop (𝓝 0)) :
    ∃ (w : ℤ → ℕ) (p : ℕ → Pt),
      (∀ x y : Pt, (man x y : ℝ) ≤ distance (V.old (w := w) x) (V.old y) ∧
        distance (V.old (w := w) x) (V.old y) ≤ (man x y : ℝ) + 1 + ω (man x y)) ∧
      (∀ D : ConeData (V w), Nonempty (AsymptoticCone (metric w) D ≃ᵢ (ℝ × ℝ))) ∧
      (∀ (X : Type*) [MetricSpace X] [Finite X],
        ∃ F : X → E w, ∀ x y, localDist (F x) (F y) = Dist.dist x y) ∧
      (∀ u : Ultrafilter ℕ, ∀ hu : (u : Filter ℕ) ≤ atTop,
        let D := extensionData (center w) (fun n => p (n+1)) u hu
        (¬ SeparableSpace (AsymptoticCone (localMetric (metric w)) D)) ∧
          ∃ F : Packing.Parameter → AsymptoticCone (localMetric (metric w)) D,
            (∀ a, Dist.dist (F a) (extensionOrigin (localMetric (metric w)) D) = 1) ∧
            ∀ a c, a ≠ c → Dist.dist (F a) (F c) = 2) ∧
      (∃ q : ℕ → E w, ∀ u : Ultrafilter ℕ, ∀ hu : (u : Filter ℕ) ≤ atTop,
        ∀ (X : Type*) [MetricSpace X] [SeparableSpace X],
          ∃ F : X → AsymptoticCone (localMetric (metric w)) (Series.extensionData q u hu),
            Isometry F) ∧
      Tendsto (fun n => Compare.error distance localDist
        (V.old (w := w) (p n)) (center w (p n)) n / n) atTop (𝓝 1) := by
  obtain ⟨w,upper,bands⟩ := plane ω nn mono large
  obtain ⟨p,h⟩ := Compare.diameter_packing bands
  refine ⟨w,p,?_,cone_plane_net sub upper (metric w) V.old (iso w) (near w),
    finite_spaces bands,h.cone (localMetric (metric w)) (local_injective (metric w))
      (center w) (original w),separable_spaces bands,?_⟩
  · intro x y
    rw [iso]
    exact ⟨dist_ge w x y,upper x y⟩
  exact h.maximal (metric w) (localMetric (metric w)) (local_injective (metric w))
    V.old (center w) (iso w) (near w) (original w)

end Subdivision

end
end PlanarHull
