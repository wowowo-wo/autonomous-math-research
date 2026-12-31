import Light.TwinSpace

namespace Light.Twin
open Filter Metric Set

/-- A uniform bound on the number of half-radius balls. Centers may
lie outside the ball being covered. -/
def Doubling (Y : Type*) [MetricSpace Y] : Prop :=
  ∃ N : ℕ, ∀ z : Y, ∀ r : ℝ, 0 < r → ∃ p : Fin N → Y,
    ∀ y ∈ closedBall z r, ∃ i, dist y (p i) ≤ r/2

variable {Y : Type*} [MetricSpace Y]

theorem dyadic_covers (h : Doubling Y) (k : ℕ) :
    ∃ N : ℕ, ∀ z : Y, ∀ r : ℝ, 0 < r → ∃ p : Fin N → Y,
      ∀ y ∈ closedBall z r, ∃ i, dist y (p i) ≤ (1/2:ℝ)^k * r := by
  obtain ⟨d,hd⟩ := h
  induction k with
  | zero =>
    refine ⟨1,fun z r _ => ⟨fun _ => z,fun y hy => ⟨0,?_⟩⟩⟩
    simpa using mem_closedBall.mp hy
  | succ k ih =>
    obtain ⟨N,hN⟩ := ih
    refine ⟨d*N,fun z r hr => ?_⟩
    obtain ⟨a,ha⟩ := hd z r hr
    choose p hp using fun i => hN (a i) (r/2) (by positivity)
    let g := (finProdFinEquiv (m:=d) (n:=N)).symm
    refine ⟨fun j => p (g j).1 (g j).2,fun y hy => ?_⟩
    obtain ⟨i,hi⟩ := ha y hy
    obtain ⟨j,hj⟩ := hp i y (mem_closedBall.mpr hi)
    refine ⟨g.symm (i,j),?_⟩
    simp only [Equiv.apply_symm_apply,pow_succ]
    exact hj.trans_eq (by ring)

/-- Recenter every occupied ball at one of the points it covers,
using its doubled radius. Empty pieces use the original center. -/
theorem doubling_covers (h : Doubling Y) : Covers Y := by
  intro R e hR he
  have lim := (tendsto_pow_atTop_nhds_zero_of_lt_one (show (0:ℝ) ≤ 1/2 by norm_num)
    (by norm_num)).mul_const (2*R)
  rw [zero_mul] at lim
  obtain ⟨k,hk⟩ := (lim.eventually (gt_mem_nhds he)).exists
  change (1/2:ℝ)^k * (2*R) < e at hk
  obtain ⟨N,hN⟩ := dyadic_covers h k
  refine ⟨N,fun z r hr => ?_⟩
  obtain ⟨a,ha⟩ := hN z (R*r) (by positivity)
  let t := (1/2:ℝ)^k * (R*r)
  have small : t+t < e*r := by
    rw [show t+t = (1/2:ℝ)^k * (2*R) * r by unfold t; ring]
    exact mul_lt_mul_of_pos_right hk hr
  have select (i : Fin N) : ∃ x : Y, dist x z ≤ R*r ∧
      ∀ y ∈ closedBall z (R*r), dist y (a i) ≤ t → dist y x < e*r := by
    by_cases H : ∃ y ∈ closedBall z (R*r), dist y (a i) ≤ t
    · obtain ⟨x,hx,hxi⟩ := H
      exact ⟨x,mem_closedBall.mp hx,fun y _ hy =>
        lt_of_le_of_lt ((dist_triangle_right y x (a i)).trans (add_le_add hy hxi)) small⟩
    exact ⟨z,by rw [dist_self]; positivity,fun y hy hi => (H ⟨y,hy,hi⟩).elim⟩
  choose p hp using select
  refine ⟨p,fun i => (hp i).1,fun y hy => ?_⟩
  obtain ⟨i,hi⟩ := ha y hy
  exact ⟨i,(hp i).2 y hy hi⟩

end Light.Twin
