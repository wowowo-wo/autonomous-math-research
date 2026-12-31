import Light.TwinSpace

namespace Light.Twin
open Filter Metric Set
universe u

theorem net_dense {Y Z : Type u} [MetricSpace Y] [MetricSpace Z] {z : Y} {r : ℕ → ℝ}
    {l : Ultrafilter ℕ} {o : Z} (hr : ∀ i, 0 < r i) (m : Realization z r l Z o)
    {R S e : ℝ} (rs : R < S) (ep : 0 < e) {N : ℕ} (p : ℕ → Fin N → Y)
    (hp : ∀ i j, dist (p i j) z ≤ S*r i)
    (cover : ∀ i, ∀ y ∈ closedBall z (S*r i), ∃ j, dist y (p i j) < e*r i) :
    ∀ v ∈ closedBall o R, ∃ j, dist (m.pt (fun i => p i j)) v < 2*e := by
  intro v hv
  obtain ⟨a,ha,hb⟩ := m.dense v (min e (S-R)) (lt_min ep (sub_pos.mpr rs))
  obtain ⟨he,hs⟩ := lt_min_iff.mp ha
  have inside : dist (m.pt a) o < S := by
    linarith [dist_triangle (m.pt a) v o,mem_closedBall.mp hv]
  have hz := m.limit a (fun _ => z) hb ⟨0,by simp⟩
  rw [m.origin] at hz
  by_contra! far
  have away (j : Fin N) : ∀ᶠ i in (l : Filter ℕ), e < dist (a i) (p i j)/r i := by
    apply (m.limit a (fun i => p i j) hb ⟨S,fun i => hp i j⟩).eventually
    apply lt_mem_nhds
    rw [dist_comm]
    linarith [far j,dist_triangle (m.pt (fun i => p i j)) (m.pt a) v]
  obtain ⟨i,hi,hj⟩ := ((hz.eventually (gt_mem_nhds inside)).and
    (eventually_all.mpr away)).exists
  obtain ⟨j,near⟩ := cover i (a i) (mem_closedBall.mpr ((div_lt_iff₀ (hr i)).mp hi).le)
  exact ((div_lt_iff₀ (hr i)).mpr near).not_ge (hj j).le

theorem proper_model {Y Z : Type u} [MetricSpace Y] [MetricSpace Z] [CompleteSpace Z]
    {z : Y} {r : ℕ → ℝ} {l : Ultrafilter ℕ} {o : Z}
    (h : Covers Y) (hr : ∀ i, 0 < r i) (m : Realization z r l Z o) : ProperSpace Z := by
  constructor
  intro x R
  refine isCompact_iff_totallyBounded_isComplete.mpr ⟨Metric.totallyBounded_iff.mpr ?_,
    isClosed_closedBall.isComplete⟩
  intro ε he
  let T := R + dist x o
  let S := max T 0 + 1
  have sp : 0 < S := by unfold S; positivity
  have ts : T < S := by unfold S; linarith [le_max_left T 0]
  obtain ⟨N,H⟩ := h S (ε/2) sp (half_pos he)
  choose p hp cover using fun i => H z (r i) (hr i)
  let q := fun j : Fin N => m.pt (fun i => p i j)
  refine ⟨range q,finite_range q,?_⟩
  intro v hv
  have vt : v ∈ closedBall o T :=
    mem_closedBall.mpr ((dist_triangle v x o).trans (add_le_add_left (mem_closedBall.mp hv) _))
  obtain ⟨j,hj⟩ := net_dense hr m ts (half_pos he) p hp cover v vt
  rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)] at hj
  exact mem_iUnion₂.mpr ⟨q j,mem_range_self _,mem_ball.mpr ((dist_comm _ _).trans_lt hj)⟩

end Light.Twin
