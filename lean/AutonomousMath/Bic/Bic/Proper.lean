import Bic.Sector
import Bic.Ray
import Mathlib.Topology.MetricSpace.Cauchy
import Mathlib.Topology.MetricSpace.ProperSpace

/-! # Properness of a hyperconvex tight extension of the sector -/
open Set Filter Metric
noncomputable section
namespace Bic

/-- The closed balls containing a tail of a Cauchy sequence have a common point. -/
theorem Hyper.complete {X : Type*} [MetricSpace X] (h : Hyper X) : CompleteSpace X := by
  apply Metric.complete_of_cauchySeq_tendsto
  intro u hu
  let B : Set (X × ℝ) := {b | ∀ᶠ n in atTop, dist (u n) b.1 ≤ b.2}
  have hp : ∀ b ∈ B, ∀ c ∈ B, dist b.1 c.1 ≤ b.2 + c.2 := by
    intro b hb c hc
    obtain ⟨n, hnb, hnc⟩ := (Eventually.and hb hc).exists
    exact (dist_triangle_left b.1 c.1 (u n)).trans (add_le_add hnb hnc)
  obtain ⟨x, hx⟩ := h B hp
  refine ⟨x, Metric.tendsto_atTop.mpr fun ε hε => ?_⟩
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hu _ (half_pos hε)
  refine ⟨N, fun n hn => ?_⟩
  rw [dist_comm]
  exact (hx (u n, ε/2) (eventually_atTop.mpr
    ⟨N, fun m hm => (hN m hm n hn).le⟩)).trans_lt (half_lt_self hε)

namespace Sector

theorem gauge_le_max (p q : Sector) : gauge p q ≤ max p.r q.r := by
  have hp := le_max_left p.r q.r
  have hq := le_max_right p.r q.r
  have hd : |p.r - q.r| ≤ max p.r q.r :=
    abs_le.mpr ⟨by linarith [p.radial], by linarith [q.radial]⟩
  have hz : |p.x - q.x| ≤ max p.r q.r / 2 :=
    abs_le.mpr ⟨by linarith [q.thin, q.pos, p.pos], by linarith [p.thin, p.pos, q.pos]⟩
  refine max_le hd (ell_le (p.radial.trans hp) ?_)
  nlinarith [pow_le_pow_left₀ (abs_nonneg _) hd 2,
    pow_le_pow_left₀ (abs_nonneg _) hz 2, sq_abs (p.r-q.r), sq_abs (p.x-q.x),
    sq_nonneg (max p.r q.r)]

theorem gauge_of_double {p q : Sector} (hq : 2*q.r ≤ p.r) : gauge p q = p.r - q.r := by
  have hd : 0 ≤ p.r - q.r := by linarith [q.radial]
  unfold gauge
  rw [cost_dominated, abs_of_nonneg hd]
  rw [abs_of_nonneg hd]
  have he : |p.x - q.x| ≤ (p.r - q.r)/2 :=
    abs_le.mpr ⟨by linarith [p.pos, q.pos, q.thin], by linarith [p.thin, p.pos, q.pos]⟩
  linarith

variable {X : Type*} [MetricSpace X] {i : Sector → X}

/-- A far sector point measures exactly the distance to the vertex, with reversed sign. -/
theorem dist_far (hi : ∀ a b, dist (i a) (i b) = gauge a b) (h : Hyper X) (ht : Tight i)
    {z : X} {v : Sector} (hv : 4 * dist z (i o) ≤ v.r) :
    dist z (i v) = v.r - dist z (i o) := by
  have hn : 0 ≤ dist z (i o) := dist_nonneg
  apply le_antisymm
  · apply ht.test h _ _ (by linarith)
    intro u
    rw [hi]
    by_cases hu : 2 * u.r ≤ v.r
    · rw [gauge_of_double hu]
      have t := dist_triangle z (i u) (i o)
      rw [hi, gauge_o] at t
      linarith
    · have t := dist_triangle_left (i u) (i o) z
      rw [hi, gauge_o] at t
      exact (gauge_le_max v u).trans (max_le (by linarith) (by linarith))
  · have t := dist_triangle_left (i v) (i o) z
    rw [hi, gauge_o] at t
    linarith

/-- Bounds on both sides of a profile on the sector up to radius `4 * R` suffice.
The value at the vertex controls all remaining radii. -/
theorem dist_le_of_tests (hi : ∀ a b, dist (i a) (i b) = gauge a b) (h : Hyper X) (ht : Tight i)
    {R δ : ℝ} {x y : X} (hx : dist x (i o) ≤ R) (hy : dist y (i o) ≤ R) (hδ : 0 ≤ δ)
    (hc : ∀ a : Sector, a.r ≤ 4*R → |dist x (i a) - dist y (i a)| ≤ δ) :
    dist x y ≤ δ := by
  apply ht.test h _ _ hδ
  intro a
  rcases le_total a.r (4*R) with ha | ha
  · linarith [(abs_le.mp (hc a ha)).1]
  · rw [dist_far hi h ht (show 4 * dist y (i o) ≤ a.r by linarith),
      dist_far hi h ht (show 4 * dist x (i o) ≤ a.r by linarith)]
    have ho : o.r ≤ 4*R := by change 0 ≤ 4*R; linarith [dist_nonneg (x:=x) (y:=i o)]
    linarith [(abs_le.mp (hc o ho)).2]

/-- Finite test sets come from finite covers of the sector in the coordinate square. -/
private theorem finite_tests (M : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (β : Type) (_ : Fintype β) (T : β → Sector), (∀ b, (T b).r ≤ M) ∧
      ∀ a : Sector, a.r ≤ M → ∃ b, gauge a (T b) ≤ δ := by
  let S := (fun p : Sector => (p.r, p.x)) '' {p | p.r ≤ M}
  have hs : S ⊆ Icc 0 M ×ˢ Icc 0 M := by
    rintro _ ⟨p, hp, rfl⟩
    exact ⟨⟨p.radial, hp⟩, ⟨p.pos, le_trans (by linarith [p.thin,p.pos] : p.x ≤ p.r) hp⟩⟩
  have hb : TotallyBounded S := (isCompact_Icc.prod isCompact_Icc).totallyBounded.subset hs
  obtain ⟨s, hsub, hfin, hcov⟩ := finite_approx_of_totallyBounded hb _ (half_pos hδ)
  have ht : ∀ b : s, ∃ p : Sector, p.r ≤ M ∧ (p.r, p.x) = b.val := fun b => hsub b.property
  choose T hT eT using ht
  refine ⟨s, hfin.fintype, T, hT, fun a ha => ?_⟩
  obtain ⟨b, hb, hdist⟩ := mem_iUnion₂.mp (hcov (show (a.r,a.x) ∈ S from ⟨a,ha,rfl⟩))
  let c : s := ⟨b,hb⟩
  change dist (a.r, a.x) c.val < δ/2 at hdist
  rw [← eT c, Prod.dist_eq, Real.dist_eq, Real.dist_eq] at hdist
  obtain ⟨hr, hx⟩ := max_lt_iff.mp hdist
  refine ⟨c, (cost_le _ _).trans ?_⟩
  dsimp only at hr hx
  linarith

/-- Record the distances at finitely many nearby sector points to finite precision. -/
theorem totallyBounded_at_vertex (hi : ∀ a b, dist (i a) (i b) = gauge a b) (h : Hyper X)
    (ht : Tight i) (R : ℝ) : TotallyBounded (closedBall (i o) R) := by
  classical
  apply Metric.totallyBounded_of_finite_discretization
  intro ε hε
  have hδ : 0 < ε/8 := by positivity
  obtain ⟨β, hβ, T, hT, hcover⟩ := finite_tests (4*R) hδ
  obtain ⟨s, hfin, hcov⟩ := Metric.totallyBounded_iff.mp
    (isCompact_Icc (a := (0:ℝ)) (b := 5*R)).totallyBounded _ hδ
  let : Fintype s := hfin.fintype
  have approx (x : closedBall (i o) R) (b : β) :
      ∃ v : s, |dist x.val (i (T b)) - v.val| < ε/8 := by
    have hm : dist x.val (i (T b)) ∈ Icc 0 (5*R) := by
      refine ⟨dist_nonneg, ?_⟩
      have t := dist_triangle_right x.val (i (T b)) (i o)
      rw [hi, gauge_o] at t
      linarith [hT b, mem_closedBall.mp x.property]
    obtain ⟨v,hv,he⟩ := mem_iUnion₂.mp (hcov hm)
    exact ⟨⟨v,hv⟩, by simpa only [mem_ball,Real.dist_eq] using he⟩
  choose F hF using approx
  refine ⟨ULift (β → s), by infer_instance, fun x => ⟨F x⟩, ?_⟩
  intro x y hxy
  refine lt_of_le_of_lt (dist_le_of_tests hi h ht (mem_closedBall.mp x.property)
    (mem_closedBall.mp y.property) (half_pos hε).le ?_) (half_lt_self hε)
  intro a ha
  obtain ⟨b,hb⟩ := hcover a ha
  have close (z : closedBall (i o) R) : |dist z.val (i a) - (F z b).val| ≤ ε/4 := by
    have t := abs_dist_sub_le (i a) (i (T b)) z.val
    rw [hi, dist_comm (i a), dist_comm (i (T b))] at t
    have t' := abs_le.mp (t.trans hb)
    have u := abs_lt.mp (hF z b)
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hx := abs_le.mp (close x)
  have hy := abs_le.mp (close y)
  have eq : F x = F y := congrArg ULift.down hxy
  rw [eq] at hx
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem proper (hi : ∀ a b, dist (i a) (i b) = gauge a b) (h : Hyper X) (ht : Tight i) :
    ProperSpace X := by
  let := h.complete
  refine ⟨fun x r => ?_⟩
  have hb := totallyBounded_at_vertex hi h ht (r + dist x (i o))
  exact (hb.subset (closedBall_subset_closedBall' le_rfl)).isCompact_of_isClosed isClosed_closedBall

end Sector
end Bic
