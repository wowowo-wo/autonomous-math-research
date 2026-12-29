import PlanarHull.HullInjective
import PlanarHull.ConeSpace
import PlanarHull.BallLimit
import Mathlib.Analysis.Real.Cardinality
import Mathlib.Order.Filter.AtTopBot.Archimedean

/-! # A nonseparable cone with basepoints on the embedded graph -/

namespace PlanarHull
noncomputable section
open Filter Topology TopologicalSpace

variable {A : Type*} {r : A → A → ℝ} {w : ℤ → ℕ}

def extensionData (j : Pt → A) (b : ℕ → Pt) (u : Ultrafilter ℕ) (hu : (u : Filter ℕ) ≤ atTop) :
    ConeData A where
  base n := j (b n)
  scale n := ((n+1:ℕ) : ℝ)
  pos n := Nat.cast_pos.mpr n.succ_pos
  grows := tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
  ultra := u
  free := hu

private def originRep (m : Metric r) (D : ConeData A) : Representative m D :=
  ⟨D.base,0,Eventually.of_forall fun _ => by rw [m.diag,zero_div]⟩

def extensionOrigin (m : Metric r) (D : ConeData A) : AsymptoticCone m D :=
  SeparationQuotient.mk (originRep m D)

def hullData (w : ℤ → ℕ) (b : ℕ → Pt) (u : Ultrafilter ℕ) (hu : (u : Filter ℕ) ≤ atTop) :
    ConeData (Hull w) :=
  extensionData (vertex w) b u hu

def hullOrigin (D : ConeData (Hull w)) : AsymptoticCone (hullMetric w) D :=
  extensionOrigin (hullMetric w) D

private theorem nonseparable {Y : Type*} [MetricSpace Y] (F : Packing.Parameter → Y)
    (eq : ∀ a c, a ≠ c → Dist.dist (F a) (F c) = 2) : ¬ SeparableSpace Y := by
  intro sep
  let : Nonempty Y := ⟨F ⟨0,le_rfl,zero_lt_one⟩⟩
  have get (a : Packing.Parameter) := (denseRange_denseSeq Y).exists_dist_lt (F a)
    (show (0:ℝ) < 1/2 by linarith)
  let j (a : Packing.Parameter) := (get a).choose
  have hit (a : Packing.Parameter) : Dist.dist (F a) (denseSeq Y (j a)) < 1/2 :=
    (get a).choose_spec
  have inj : Function.Injective j := by
    intro a c heq
    by_contra ne
    have h := hit c
    rw [← heq] at h
    linarith only [hit a,h,eq a c ne,dist_triangle_right (F a) (F c) (denseSeq Y (j a))]
  have hc : (Set.Ico (0:ℝ) 1).Countable := Set.countable_coe_iff.mp inj.countable
  rw [← Cardinal.le_aleph0_iff_set_countable, Cardinal.mk_Ico_real zero_lt_one] at hc
  exact Cardinal.aleph0_lt_continuum.not_ge hc

/-- The same sequence of graph vertices works for every free ultrafilter.
The unit sphere contains a continuum of points at mutual distance two. -/
theorem Compare.Packed.cone {t : ℕ → Pt} (pack : Compare.Packed w t) (m : Metric r) (inj : InjectiveMetric r)
    (j : Pt → A) (grid : ∀ p q, r (j p) (j q) = dist w p q)
    :
    ∀ u : Ultrafilter ℕ, ∀ hu : (u : Filter ℕ) ≤ atTop,
      let D := extensionData j (fun n => t (n+1)) u hu
      (¬ SeparableSpace (AsymptoticCone m D)) ∧
        ∃ F : Packing.Parameter → AsymptoticCone m D,
          (∀ a, Dist.dist (F a) (extensionOrigin m D) = 1) ∧
          ∀ a c, a ≠ c → Dist.dist (F a) (F c) = 2 := by
  obtain ⟨T,fixes,iso⟩ := Hull.embed m inj j grid
  let b (n : ℕ) := t (n+1)
  have data (n : ℕ) := pack (n+1) n.succ_pos
  let f (a : Packing.Parameter) (n : ℕ) := (data n).choose (Packing.index a n)
  intro u hu
  let D := extensionData j b u hu
  have unit (a : Packing.Parameter) (n : ℕ) :
      r (T (f a n)) (D.base n) / D.scale n = 1 := by
    have hit : r (T (f a n)) (D.base n) = D.scale n := by
      change r (T (f a n)) (j (b n)) = D.scale n
      rw [← fixes,iso]
      exact (data n).choose_spec.1 _
    rw [hit,div_self (D.pos n).ne']
  let p (a : Packing.Parameter) : Representative m D :=
    ⟨fun n => T (f a n), 1, Eventually.of_forall fun n => (unit a n).le⟩
  let F (a : Packing.Parameter) := SeparationQuotient.mk (p a)
  have apart (a c : Packing.Parameter) (ne : a ≠ c) : Dist.dist (F a) (F c) = 2 := by
    apply tendsto_nhds_unique (cone_distance (p a) (p c))
    refine (tendsto_const_nhds (x := (2:ℝ))).congr' ?_
    apply EventuallyEq.filter_mono _ hu
    obtain ⟨N,hN⟩ := Packing.distinct ne
    filter_upwards [eventually_ge_atTop N] with n hn
    have sep : hullDist (f a n) (f c n) = 2*D.scale n :=
      (data n).choose_spec.2 _ _ (hN n hn)
    change 2 = r (T (f a n)) (T (f c n)) / D.scale n
    rw [iso,sep,mul_div_cancel_right₀ _ (D.pos n).ne']
  refine ⟨nonseparable F apart,F,?_,apart⟩
  intro a
  exact tendsto_nhds_unique (cone_distance (p a) (originRep m D))
    ((tendsto_const_nhds (x := (1:ℝ))).congr fun n => (unit a n).symm)

theorem hull_cone_injective (m : Metric r) (inj : InjectiveMetric r)
    (j : Pt → A) (grid : ∀ p q, r (j p) (j q) = dist w p q)
    (bands : ∀ n : ℕ, 0 < n → Nonempty (Band w (n*n))) :
    ∃ b : ℕ → Pt, ∀ u : Ultrafilter ℕ, ∀ hu : (u : Filter ℕ) ≤ atTop,
      let D := extensionData j b u hu
      (¬ SeparableSpace (AsymptoticCone m D)) ∧
        ∃ F : Packing.Parameter → AsymptoticCone m D,
          (∀ a, Dist.dist (F a) (extensionOrigin m D) = 1) ∧
          ∀ a c, a ≠ c → Dist.dist (F a) (F c) = 2 := by
  obtain ⟨p,pack⟩ := Compare.diameter_packing bands
  exact ⟨fun n => p (n+1),pack.cone m inj j grid⟩

theorem hull_cone (bands : ∀ n : ℕ, 0 < n → Nonempty (Band w (n*n))) :
    ∃ b : ℕ → Pt, ∀ u : Ultrafilter ℕ, ∀ hu : (u : Filter ℕ) ≤ atTop,
      let D := hullData w b u hu
      (¬ SeparableSpace (AsymptoticCone (hullMetric w) D)) ∧
        ∃ F : Packing.Parameter → AsymptoticCone (hullMetric w) D,
          (∀ a, Dist.dist (F a) (hullOrigin D) = 1) ∧
          ∀ a c, a ≠ c → Dist.dist (F a) (F c) = 2 :=
  hull_cone_injective (hullMetric w) (Hull.injective w) (vertex w) (vertex_dist w) bands

end
end PlanarHull
