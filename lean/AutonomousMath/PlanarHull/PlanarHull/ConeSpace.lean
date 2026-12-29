import PlanarHull.Family
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.MetricSpace.Basic

/-! # Pointed metric cones

The distance function is explicit, so the lattice uses the shortest-walk
distance and never the product metric on integer pairs. We keep sequences
bounded on an ultrafilter set. Changing the other entries to the corresponding
basepoints gives uniformly bounded representatives of the same points.
-/

namespace PlanarHull
open Filter Topology
noncomputable section

theorem gridMetric (w : ℤ → ℕ) : Metric (dist w) :=
  ⟨dist_self w,dist_comm w,dist_triangle w⟩

structure ConeData (A : Type*) where
  base : ℕ → A
  scale : ℕ → ℝ
  pos : ∀ n, 0 < scale n
  grows : Tendsto scale atTop atTop
  ultra : Ultrafilter ℕ
  free : (ultra : Filter ℕ) ≤ atTop

variable {A : Type*} {r : A → A → ℝ}

structure Representative (m : Metric r) (D : ConeData A) where
  seq : ℕ → A
  bound : ∃ C : ℝ, ∀ᶠ n in (D.ultra : Filter ℕ), r (seq n) (D.base n) / D.scale n ≤ C

theorem ultra_limit {u : Ultrafilter ℕ} {f : ℕ → ℝ} {C : ℝ}
    (h : ∀ᶠ n in (u : Filter ℕ), |f n| ≤ C) :
    Tendsto f (u : Filter ℕ) (𝓝 (limUnder (u : Filter ℕ) f)) := by
  obtain ⟨x,_,hx⟩ := (isCompact_Icc (a := -C) (b := C)).ultrafilter_le_nhds'
    (u.map f) (show ∀ᶠ n in (u : Filter ℕ), f n ∈ Set.Icc (-C) C from
      h.mono fun _ hn => abs_le.mp hn)
  have t : Tendsto f (u : Filter ℕ) (𝓝 x) := hx
  rwa [t.limUnder_eq]

namespace Representative

variable {m : Metric r} {D : ConeData A}

def gap (p q : Representative m D) (n : ℕ) : ℝ :=
  r (p.seq n) (q.seq n) / D.scale n

private theorem gap_triangle (p q s : Representative m D) (n : ℕ) :
    p.gap s n ≤ p.gap q n + q.gap s n := by
  unfold gap
  rw [← add_div]
  exact div_le_div_of_nonneg_right (m.tri ..) (D.pos n).le

instance : Dist (Representative m D) :=
  ⟨fun p q => limUnder (D.ultra : Filter ℕ) (p.gap q)⟩

theorem dist_limit (p q : Representative m D) :
    Tendsto (p.gap q) (D.ultra : Filter ℕ) (𝓝 (Dist.dist p q)) := by
  obtain ⟨C,hp⟩ := p.bound
  obtain ⟨K,hq⟩ := q.bound
  apply ultra_limit (C := C + K)
  filter_upwards [hp,hq] with n h k
  unfold gap
  have nn (x y : A) : 0 ≤ r x y := by linarith [m.tri x y x,m.sym x y,m.diag x]
  rw [abs_of_nonneg (div_nonneg (nn ..) (D.pos n).le)]
  refine le_trans ?_ (add_le_add h k)
  rw [← add_div, m.sym (q.seq n) (D.base n)]
  exact div_le_div_of_nonneg_right (m.tri ..) (D.pos n).le

instance : PseudoMetricSpace (Representative m D) where
  dist_self p := by
    apply tendsto_nhds_unique (dist_limit p p)
    exact (tendsto_const_nhds (x := (0:ℝ))).congr (fun n => by simp [gap,m.diag])
  dist_comm p q := by
    apply tendsto_nhds_unique (dist_limit p q)
    exact (dist_limit q p).congr (fun n => by unfold gap; rw [m.sym])
  dist_triangle p q s :=
    le_of_tendsto_of_tendsto (dist_limit p s) ((dist_limit p q).add (dist_limit q s))
      (Eventually.of_forall (gap_triangle p q s))

end Representative

/-- The metric quotient identifies representatives at rescaled distance tending to zero. -/
abbrev AsymptoticCone (m : Metric r) (D : ConeData A) :=
  SeparationQuotient (Representative m D)

theorem cone_distance {m : Metric r} {D : ConeData A} (p q : Representative m D) :
    Tendsto (fun n => r (p.seq n) (q.seq n) / D.scale n) (D.ultra : Filter ℕ)
      (𝓝 (Dist.dist (SeparationQuotient.mk p) (SeparationQuotient.mk q))) :=
  p.dist_limit q

end
end PlanarHull
