import PlanarHull.Series
import PlanarHull.Separable

/-! # A single choice of hull points for all bounded sequences -/


namespace PlanarHull
noncomputable section


open Filter Topology

namespace Series

variable {w : ℤ → ℕ}

def data (q : ℕ → Hull w) (u : Ultrafilter ℕ) (hu : (u : Filter ℕ) ≤ atTop) :
    ConeData (Hull w) := ⟨q,rate,pos,large,u,hu⟩

abbrev Bounded := {x : ℕ → ℝ // bounded x}

/-- The coordinates of a single metric cone contain the supremum metric
on all bounded real sequences. -/
theorem universal (bands : ∀ n : ℕ, 0 < n → Nonempty (Band w (n*n))) :
    ∃ q : ℕ → Hull w, ∀ u : Ultrafilter ℕ, ∀ hu : (u : Filter ℕ) ≤ atTop,
      ∃ F : Bounded → AsymptoticCone (hullMetric w) (data q u hu),
        ∀ x y, IsLUB (Set.range fun i => |x.val i - y.val i|) (Dist.dist (F x) (F y)) := by
  obtain ⟨G,g⟩ := maps bands
  let zero : ℕ → ℝ := fun _ => 0
  let q := fun n => G n zero
  refine ⟨q,?_⟩
  intro u hu
  let D := data q u hu
  have fit (x : Bounded) : ∀ᶠ n in (u : Filter ℕ), fits x.val n :=
    (eventually x.property).filter_mono hu
  have good (x : Bounded) : ∃ C : ℝ, ∀ᶠ n in (D.ultra : Filter ℕ),
      hullDist (G n x.val) (D.base n) / D.scale n ≤ C := by
    obtain ⟨R,h⟩ := x.property
    refine ⟨R,?_⟩
    apply (fit x).mono
    intro n hn
    change hullDist (G n x.val) (G n zero) / rate n ≤ R
    rw [g]
    exact upper hn (fun _ => by simpa [zero] using (pos n).le) (by simpa [zero] using h)
  let p (x : Bounded) : Representative (hullMetric w) D := ⟨fun n => G n x.val,good x⟩
  refine ⟨fun x => SeparationQuotient.mk (p x),?_⟩
  intro x y
  have lim : Tendsto (fun n => gap n x.val y.val / rate n) (u : Filter ℕ)
      (𝓝 (Dist.dist (SeparationQuotient.mk (p x)) (SeparationQuotient.mk (p y)))) := by
    apply (cone_distance (p x) (p y)).congr
    intro n
    exact congrArg (· / rate n) (g n x.val y.val)
  constructor
  · rintro _ ⟨i,rfl⟩
    apply ge_of_tendsto lim
    filter_upwards [fit x,fit y,(eventually_ge_atTop i).filter_mono hu] with n h k le
    exact lower h k i le
  intro a ha
  apply le_of_tendsto lim
  filter_upwards [fit x,fit y] with n h k
  exact upper h k (fun i => ha (Set.mem_range_self i))

/-- Every separable metric space embeds in the same cone. -/
theorem all_separable (bands : ∀ n : ℕ, 0 < n → Nonempty (Band w (n*n))) :
    ∃ q : ℕ → Hull w, ∀ u : Ultrafilter ℕ, ∀ hu : (u : Filter ℕ) ≤ atTop,
      ∀ (A : Type*) [MetricSpace A] [TopologicalSpace.SeparableSpace A],
        ∃ F : A → AsymptoticCone (hullMetric w) (data q u hu), Isometry F := by
  obtain ⟨q,univ⟩ := universal bands
  refine ⟨q,?_⟩
  intro u hu A _ _
  cases isEmpty_or_nonempty A with
  | inl empty => exact ⟨isEmptyElim,isometry_iff_dist_eq.mpr fun x => isEmptyElim x⟩
  | inr ne =>
    obtain ⟨F,lub⟩ := univ u hu
    obtain ⟨z,iso,h⟩ := separable (A := A)
    refine ⟨fun a => F ⟨z a,h a⟩, isometry_iff_dist_eq.mpr fun a b => ?_⟩
    exact (lub ⟨z a,h a⟩ ⟨z b,h b⟩).unique (iso a b)

end Series

end
end PlanarHull
