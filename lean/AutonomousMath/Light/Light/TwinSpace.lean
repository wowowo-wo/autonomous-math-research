import Light.TwinModels
namespace Light.Twin
open Filter Metric Set
universe u
/-- Uniform covers at any prescribed pair of relative scales. -/
def Covers (Y : Type u) [MetricSpace Y] : Prop :=
  ∀ R e : ℝ, 0 < R → 0 < e → ∃ N : ℕ, ∀ z : Y, ∀ r : ℝ, 0 < r →
    ∃ p : Fin N → Y, (∀ i, dist (p i) z ≤ R*r) ∧
      ∀ y ∈ closedBall z (R*r), ∃ i, dist y (p i) < e*r

/-- A pointed approximation on balls, with a margin on the source
for points lying on the boundary of the target ball. -/
def Approx {Y Z : Type*} [MetricSpace Y] [MetricSpace Z] (z : Y) (o : Z) (r R e : ℝ) : Prop :=
  ∃ F : Y → Z, F z = o ∧
    (∀ x ∈ closedBall z ((R+e)*r), ∀ y ∈ closedBall z ((R+e)*r),
      |dist (F x) (F y) - dist x y/r| < e) ∧
    ∀ v ∈ closedBall o R, ∃ x ∈ closedBall z ((R+e)*r), dist (F x) v < e

/-- A completed limit of all bounded sequences. -/
structure Realization {Y : Type u} [MetricSpace Y] (z : Y) (r : ℕ → ℝ)
    (l : Ultrafilter ℕ) (Z : Type u) [MetricSpace Z] (o : Z) where
  pt : (ℕ → Y) → Z
  origin : pt (fun _ => z) = o
  dense : ∀ v : Z, ∀ e : ℝ, 0 < e → ∃ a : ℕ → Y, dist (pt a) v < e ∧
    ∃ T : ℝ, ∀ i, dist (a i) z ≤ T*r i
  limit : ∀ a b : ℕ → Y, (∃ T : ℝ, ∀ i, dist (a i) z ≤ T*r i) →
    (∃ T : ℝ, ∀ i, dist (b i) z ≤ T*r i) →
    Tendsto (fun i => dist (a i) (b i)/r i) (l : Filter ℕ) (nhds (dist (pt a) (pt b)))

end Light.Twin
