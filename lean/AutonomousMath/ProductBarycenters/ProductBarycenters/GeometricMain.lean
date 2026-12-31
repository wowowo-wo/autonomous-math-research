import ProductBarycenters.Alignment
import ProductBarycenters.Compact
import ProductBarycenters.Two

namespace Split
variable {X Y : Type} [MetricSpace X] [MetricSpace Y]

def Endpoints (X : Type) [MetricSpace X] :=
  ∃ x y : X, ∀ z, dist z x + dist z y = dist x y

theorem space_dist (X : Type) [MetricSpace X] : Space (dist : X → X → ℝ) :=
  ⟨dist_self,dist_comm,dist_triangle⟩

theorem separated_dist (X : Type) [MetricSpace X] : Separated (dist : X → X → ℝ) :=
  fun _ _ e => dist_eq_zero.mp e

theorem compact_tight [CompactSpace X] [Nonempty X] (hx : Hyperconvex (dist : X → X → ℝ)) :
    Tight (dist : X → X → ℝ) ↔ Endpoints X := by
  rw [aligned_iff (space_dist X) hx]
  refine ⟨fun h => compact_endpoints h,?_⟩
  rintro ⟨x,y,h⟩ n z ε hp
  exact ⟨x,y,fun i => by rw [h]; exact lt_add_of_pos_right _ hp⟩

theorem geometric [Nontrivial X] [Nontrivial Y]
    (hx : Hyperconvex (dist : X → X → ℝ)) (hy : Hyperconvex (dist : Y → Y → ℝ)) :
    CoupledRigid (dist : X → X → ℝ) (dist : Y → Y → ℝ) ↔
    Aligned (dist : X → X → ℝ) ∧ Aligned (dist : Y → Y → ℝ) := by
  rw [(hyper_product (space_dist X) (space_dist Y) (separated_dist X) (separated_dist Y) hx hy).2,
    aligned_iff (space_dist X) hx,aligned_iff (space_dist Y) hy]

theorem compact_rigidity [Nontrivial X] [Nontrivial Y] [CompactSpace X] [CompactSpace Y]
    (hx : Hyperconvex (dist : X → X → ℝ)) (hy : Hyperconvex (dist : Y → Y → ℝ)) :
    CoupledRigid (dist : X → X → ℝ) (dist : Y → Y → ℝ) ↔ Endpoints X ∧ Endpoints Y := by
  rw [(hyper_product (space_dist X) (space_dist Y) (separated_dist X) (separated_dist Y) hx hy).2,
    compact_tight hx,compact_tight hy]
end Split
