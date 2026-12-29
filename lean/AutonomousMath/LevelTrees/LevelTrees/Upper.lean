import LevelTrees.UpperForest
import LevelTrees.UpperObserved
import LevelTrees.UpperRobust
import LevelTrees.Ratio

/-! # Upper bounds from minimum spanning trees on upper level sets -/

namespace LevelTrees.Upper
open Finset
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V] {d d' : Table V} {r : V → ℝ} {B : Edges V}
  {n : ℕ} {data : ℕ → Multiset ℝ}

/-- There is a common named weighted minimum tree at each nonempty positive
level. We allow any common minimizing spanning set, including in case of ties. -/
def Compatible (d d' : Table V) (r : V → ℝ) : Prop :=
  ∀ t, 0 < t → (level r t).Nonempty → ∃ T, Span T (level r t) ∧
    length d T = mst d (level r t) ∧ length d' T = mst d' (level r t) ∧
    ∀ e ∈ T, d e.1 e.2 = d' e.1 e.2

theorem compatible_of_same (same : ∀ t, 0 < t → Same d d' (level r t)) :
    Compatible d d' r := by
  intro t ht _
  obtain ⟨T,sp,l,u,eq,_⟩ := same t ht
  exact ⟨T,sp.toSpan,l,u,eq⟩

variable [DecidableEq V]

/-- The label objective from a list of uncapped tree edge weights at each of
the chosen levels, with n any upper bound on the number of positive labels. -/
theorem potential_readout (hd : Metric d) (hr : ∀ x, 0 ≤ r x)
    (size : (positive r).card ≤ n) (obs : Reports d r (rounds n) data) :
    potential d r ≤ readout (highest r) (rounds n) data ∧
      readout (highest r) (rounds n) data ≤ (2*(rounds n:ℝ)+1)*potential d r := by
  rw [obs.read hd]
  exact bounds hd (rounds_ge n) hr (size.trans (rounds_cover n))

/-- The demand objective with the same input format. One may take n to be
the number of vertices or twice the number of demands. -/
theorem demand_readout (hd : Metric d) (lab : Labels d B r)
    (size : (positive r).card ≤ n) (obs : Reports d r (rounds n) data) :
    opt d B ≤ readout (highest r) (rounds n) data ∧
      readout (highest r) (rounds n) data ≤ (2*(rounds n:ℝ)+3)*opt d B := by
  rw [obs.read hd]
  exact demand_bounds hd (rounds_ge n) lab (size.trans (rounds_cover n))

theorem potential_upper (hd : Metric d) (hd' : Metric d') (hr : ∀ x, 0 ≤ r x)
    (obs : Compatible d d' r) (size : (positive r).card ≤ n) :
    potential d r ≤ (2*(rounds n:ℝ)+1)*potential d' r := by
  obtain ⟨_,a,a'⟩ := common_reports (rounds_ge n) obs
  exact potential_uncertainty hd hd' (rounds_ge n) hr (size.trans (rounds_cover n)) a a'

theorem demand_upper (hd : Metric d) (hd' : Metric d')
    (agree : ∀ e ∈ B, d e.1 e.2 = d' e.1 e.2)
    (obs : Compatible d d' (labels d B)) (size : (positive (labels d B)).card ≤ n) :
    opt d B ≤ (2*(rounds n:ℝ)+3)*opt d' B := by
  have lab' : Labels d' B (labels d B) := by
    rw [labels_agree agree]
    exact label_spec hd' _
  obtain ⟨_,a,a'⟩ := common_reports (rounds_ge n) obs
  exact demand_uncertainty hd hd' (rounds_ge n) (label_spec hd B) lab'
    (size.trans (rounds_cover n)) a a'

theorem demand_upper_count (hd : Metric d) (hd' : Metric d')
    (agree : ∀ e ∈ B, d e.1 e.2 = d' e.1 e.2)
    (obs : Compatible d d' (labels d B)) :
    opt d B ≤ (2*(rounds (2*B.card):ℝ)+3)*opt d' B :=
  demand_upper hd hd' agree obs (label_spec hd B).count

end
end LevelTrees.Upper
