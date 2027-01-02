import Bic.Radial
import Mathlib.Topology.UniformSpace.Pi
import Mathlib.Topology.UniformSpace.Equiv

/-! # The visual closure and its infinite paths -/
noncomputable section
open Set Filter Topology
namespace Bic.Rank.Radial

variable {X : Type*} [MetricSpace X] {o : X}
variable (A : Radial X o)

/-- Compatibility of truncations. Negative times give redundant coordinates. -/
def Compatible (z : ℝ → X) : Prop := ∀ t s, t ≤ s → A.path (z s) t = z t

/-- The topology and uniformity are induced from the product. -/
abbrev Visual := {z : ℝ → X // A.Compatible z}

def point (x : X) : A.Visual := ⟨A.path x,A.nested x⟩

lemma point_injective : Function.Injective A.point := by
  intro x y h
  let s := max (dist o x) (dist o y)
  have hh : A.path x s = A.path y s := congrFun (congrArg Subtype.val h) s
  rwa [A.stop x s (le_max_left _ _),A.stop y s (le_max_right _ _)] at hh

lemma coord (t : ℝ) : UniformContinuous (fun z : A.Visual => z.val t) :=
  uniformContinuous_pi.mp (uniformContinuous_subtype_val (p := A.Compatible)) t

lemma approx (z : A.Visual) : Tendsto (fun s => A.point (z.val s)) atTop (𝓝 z) := by
  refine tendsto_subtype_rng.mpr (tendsto_pi_nhds.mpr fun t => ?_)
  exact tendsto_const_nhds.congr' ((eventually_ge_atTop t).mono fun s hs => (z.property t s hs).symm)

lemma dense : DenseRange A.point :=
  fun z => mem_closure_of_tendsto (A.approx z) (Eventually.of_forall fun _ => mem_range_self _)

lemma closure_eq : closure (range A.path) = {z | A.Compatible z} := by
  ext z
  constructor
  · intro hz t s hts
    have h : IsClosed {w : ℝ → X | A.path (w s) t = w t} :=
      isClosed_eq ((A.uniform_projection t).continuous.comp (continuous_apply s)) (continuous_apply t)
    exact closure_minimal (by rintro _ ⟨x,rfl⟩; exact A.nested x t s hts) h hz
  · intro hz
    exact mem_closure_of_tendsto (tendsto_subtype_rng.mp (A.approx ⟨z,hz⟩))
      (Eventually.of_forall fun _ => mem_range_self _)

/-- Thus a single coordinate uniformly controls everything up to that time. -/
lemma earlier (x y : A.Visual) {s t : ℝ} (h : t ≤ s) :
    dist (x.val t) (y.val t) ≤ 2 * dist (x.val s) (y.val s) := by
  simpa only [x.property t s h,y.property t s h] using A.projection t (x.val s) (y.val s)

def Infinite (z : A.Visual) : Prop := ∀ s : ℝ, 0 ≤ s → dist o (z.val s) = s

abbrev Boundary := {z : A.Visual // A.Infinite z}

lemma infinite_iff (z : A.Visual) : A.Infinite z ↔ z ∉ range A.point := by
  constructor
  · rintro hin ⟨x,rfl⟩
    have h := hin (dist o x+1) (by positivity)
    change dist o (A.path x (dist o x+1)) = _ at h
    rw [A.stop x _ (by linarith)] at h
    linarith
  intro hn s hs
  by_contra h
  have past (t : ℝ) (ht : s ≤ t) : z.val t = z.val s := by
    have hlt : dist o (z.val t) < s := by
      by_contra! hle
      exact h (by rw [← z.property s t ht]; exact (A.position (z.val t) hs hle).1)
    exact (A.stop _ _ hlt.le).symm.trans (z.property _ _ ht)
  apply hn
  refine ⟨z.val s,Subtype.ext (funext fun t => ?_)⟩
  rcases le_total t s with hts|hts
  · exact z.property t s hts
  change A.path (z.val s) t = z.val t
  rw [← past t hts]
  exact z.property t t le_rfl

lemma ray_segment (z : A.Boundary) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    dist (z.val.val s) (z.val.val t) = t-s := by
  have h := (A.position (z.val.val t) hs (hst.trans_eq (z.property t (hs.trans hst)).symm)).2
  rwa [z.val.property s t hst,z.property t (hs.trans hst)] at h

end Bic.Rank.Radial
