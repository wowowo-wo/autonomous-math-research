import Light.TwinSpace
import Mathlib.Topology.MetricSpace.Completion

namespace Light.Twin
open Filter Topology Set Metric UniformSpace

universe u
variable {Y : Type u} [MetricSpace Y]

namespace Blowup

/-- Only bounded streams contribute to a pointed limit.
The ultrafilter and scale are parameters of the distance. -/
structure Stream (z : Y) {r : ℕ → ℝ} (hr : ∀ i, 0 < r i) (l : Ultrafilter ℕ) where
  get : ℕ → Y
  bound : ∃ T : ℝ, ∀ i, dist (get i) z ≤ T*r i

variable {z : Y} {r : ℕ → ℝ} {hr : ∀ i, 0 < r i} {l : Ultrafilter ℕ}

noncomputable def gap (x y : Stream z hr l) (i : ℕ) : ℝ :=
  dist (x.get i) (y.get i) / r i

noncomputable def separation (x y : Stream z hr l) : ℝ :=
  (l : Filter ℕ).limUnder (gap x y)

/-- The two radius bounds place all rescaled pair distances in one compact interval. -/
theorem pair_limit (x y : Stream z hr l) :
    Tendsto (gap x y) (l : Filter ℕ) (𝓝 (separation x y)) := by
  obtain ⟨A,hA⟩ := x.bound
  obtain ⟨B,hB⟩ := y.bound
  have h (i : ℕ) : gap x y i ∈ Icc 0 (A+B) := by
    refine ⟨div_nonneg dist_nonneg (hr i).le,(div_le_iff₀ (hr i)).mpr ?_⟩
    rw [add_mul]
    exact (dist_triangle_right _ _ z).trans (add_le_add (hA i) (hB i))
  obtain ⟨t,_,ht⟩ := isCompact_Icc.ultrafilter_le_nhds (l.map (gap x y))
    (show map (gap x y) (l : Filter ℕ) ≤ 𝓟 (Icc 0 (A+B)) from
      le_principal_iff.mpr (mem_map.mpr (Eventually.of_forall h)))
  exact tendsto_nhds_limUnder ⟨t,ht⟩

noncomputable instance : PseudoMetricSpace (Stream z hr l) where
  dist := separation
  dist_self x := tendsto_nhds_unique (pair_limit x x) (by unfold gap; simp)
  dist_comm x y := tendsto_nhds_unique (pair_limit x y) (by
    rw [show gap x y = gap y x by funext i;unfold gap;rw [dist_comm]]
    exact pair_limit y x)
  dist_triangle x y w := le_of_tendsto_of_tendsto (pair_limit x w)
    ((pair_limit x y).add (pair_limit y w))
    (Eventually.of_forall fun i => by
      dsimp only [gap]
      rw [← add_div]
      exact div_le_div_of_nonneg_right (dist_triangle _ _ _) (hr i).le)

end Blowup

open Blowup

/-- The representation requires no covering assumption and also works
for principal ultrafilters. Unbounded sequences are sent to the origin. -/
theorem realize (z : Y) {r : ℕ → ℝ} (hr : ∀ i, 0 < r i) (l : Ultrafilter ℕ) :
    ∃ (Z : Type u) (_ : MetricSpace Z) (_ : CompleteSpace Z) (o : Z),
      Nonempty (Realization z r l Z o) := by
  classical
  let B (a : ℕ → Y) := ∃ T : ℝ, ∀ i, dist (a i) z ≤ T*r i
  have hz : B (fun _ => z) := ⟨0,by simp⟩
  let root : Stream z hr l := ⟨fun _ => z,hz⟩
  let pt (a : ℕ → Y) : Completion (Stream z hr l) :=
    if h : B a then (⟨a,h⟩ : Stream z hr l) else root
  have rep (a : ℕ → Y) (h : B a) : pt a = (↑(⟨a,h⟩ : Stream z hr l) : Completion _) := by
    simp [pt,h]
  refine ⟨Completion (Stream z hr l),inferInstance,inferInstance,↑root,
    ⟨⟨pt,rep _ hz,?_,?_⟩⟩⟩
  · intro v e he
    obtain ⟨x,hx⟩ := denseRange_iff.mp Completion.denseRange_coe v e he
    refine ⟨x.get,?_,x.bound⟩
    rw [rep _ x.bound,dist_comm]
    exact hx
  · intro a b ha hb
    rw [rep _ ha,rep _ hb,Completion.dist_eq]
    exact pair_limit (⟨a,ha⟩ : Stream z hr l) ⟨b,hb⟩

end Light.Twin
