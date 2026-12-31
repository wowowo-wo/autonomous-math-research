import Light.ProfileGraph
import Mathlib.Topology.MetricSpace.Completion

namespace Light.Sharp.Limit
open Filter Topology Set UniformSpace

def G (m : ℕ) := Net (tree m 0)
noncomputable instance (m : ℕ) : MetricSpace (G m) := netMetric (tree_linked m 0)

noncomputable def root (m : ℕ) : G m :=
  ⟨(0,2^m),(leaf_route m 0 0 (by positivity)).mem.1⟩

theorem root_dist {m : ℕ} (x : G m) : dist (root m) x ≤ 2^m := by
  obtain ⟨_,h,h'⟩ := route_short m 0 _ x.mem
  exact (cost_le (u := root m) (v := x) h).trans h'

theorem geo (m : ℕ) : Geodesic (G m) := by
  obtain ⟨F,hf,hf'⟩ := realize (tree_linked m 0) ⟨_,(root m).mem⟩
  exact geodesic_net (tree_linked m 0) hf hf' (tree_compact m 0)

structure Stream where
  get : ∀ m, G m

noncomputable def U : Ultrafilter ℕ := Ultrafilter.of atTop
noncomputable def L : Filter ℕ := U
instance : L.NeBot := U.neBot

noncomputable def d (x y : Stream) (m : ℕ) := dist (x.get m) (y.get m) / 2^m
noncomputable def D (x y : Stream) := L.limUnder (d x y)

theorem tend (x y : Stream) : Tendsto (d x y) L (𝓝 (D x y)) := by
  have h (m : ℕ) : d x y m ∈ Icc 0 2 := by
    unfold d
    refine ⟨by positivity,(div_le_iff₀ (by positivity)).mpr ?_⟩
    linarith [dist_triangle_left (x.get m) (y.get m) (root m),root_dist (x.get m),root_dist (y.get m)]
  obtain ⟨z,_,hz⟩ := isCompact_Icc.ultrafilter_le_nhds (U.map (d x y))
    (show map (d x y) L ≤ 𝓟 (Icc 0 2) from le_principal_iff.mpr (mem_map.mpr (Eventually.of_forall h)))
  exact tendsto_nhds_limUnder ⟨z,hz⟩

noncomputable instance : PseudoMetricSpace Stream where
  dist := D
  dist_self x := tendsto_nhds_unique (tend x x) (by unfold d; simp)
  dist_comm x y := tendsto_nhds_unique (tend x y) (by
    rw [show d x y = d y x by funext m; unfold d; rw [dist_comm]]
    exact tend y x)
  dist_triangle x y z := le_of_tendsto_of_tendsto (tend x z) ((tend x y).add (tend y z))
    (Eventually.of_forall fun m => by
      dsimp only [d]; rw [← add_div]
      exact div_le_div_of_nonneg_right (dist_triangle _ _ _) (by positivity))

abbrev X := Completion Stream

noncomputable def origin : X := (⟨root⟩ : Stream)

theorem td (x y : Stream) : Tendsto (d x y) L (𝓝 (dist (x:X) (y:X))) := by
  rw [Completion.dist_eq]
  exact tend x y

end Light.Sharp.Limit
