import PlanarHull.Realization
import Mathlib.Topology.MetricSpace.Isometry

/-! # The extremal-function metric and the embedded grid -/

namespace PlanarHull
noncomputable section

variable {A : Type*} {w : ℤ → ℕ} {r : A → A → ℝ} {F : A → Pt → ℝ}

def Hull (w : ℤ → ℕ) := {f : Pt → ℝ // Extremal (dist w) f}

def hullDist (f g : Hull w) := sSup (Set.range fun p => |f.val p - g.val p|)

def vertex (w : ℤ → ℕ) (p : Pt) : Hull w := by
  refine ⟨dist w p,?_,?_⟩
  · intro x y
    rw [dist_comm w p x]
    exact dist_triangle ..
  · intro x ε he
    exact ⟨p,by rw [dist_self,dist_comm w x p]; linarith⟩

theorem Hull.nn (f : Hull w) (p : Pt) : 0 ≤ f.val p := by
  have b := f.property.1 p p
  rw [dist_self] at b
  linarith

theorem Hull.lip (f : Hull w) (x y : Pt) : f.val x ≤ dist w y x + f.val y := by
  apply le_of_forall_pos_le_add
  intro ε h
  obtain ⟨z,hz⟩ := f.property.2 x ε h
  linarith [f.property.1 y z,dist_triangle w x y z,dist_comm w x y]

private theorem anchor_bound (f : Hull w) (p x : Pt) :
    |f.val x - dist w p x| ≤ f.val p := by
  exact abs_le.mpr ⟨by linarith [f.property.1 p x],by linarith [f.lip x p]⟩

theorem hull_bound (f g : Hull w) :
    BddAbove (Set.range fun p => |f.val p - g.val p|) := by
  let o : Pt := (0,0)
  refine ⟨f.val o + g.val o,?_⟩
  rintro _ ⟨x,rfl⟩
  refine (abs_sub_le _ (dist w o x) _).trans (add_le_add (anchor_bound f o x) ?_)
  rw [abs_sub_comm]
  exact anchor_bound g o x

theorem eval_le (f g : Hull w) (p : Pt) :
    |f.val p - g.val p| ≤ hullDist f g :=
  le_csSup (hull_bound f g) (Set.mem_range_self p)

theorem hullDist_le {C : ℝ} (f g : Hull w) (h : ∀ p, |f.val p - g.val p| ≤ C) :
    hullDist f g ≤ C := by
  apply csSup_le (Set.range_nonempty _)
  rintro _ ⟨p,rfl⟩
  exact h p

/-- The distance to a grid vertex is exactly evaluation at that vertex. -/
theorem hull_anchor (f : Hull w) (p : Pt) : hullDist f (vertex w p) = f.val p := by
  refine le_antisymm (hullDist_le _ _ (anchor_bound f p)) ?_
  have h : |f.val p - dist w p p| ≤ hullDist f (vertex w p) := eval_le _ _ p
  rwa [dist_self,sub_zero,abs_of_nonneg (f.nn p)] at h

theorem vertex_dist (w : ℤ → ℕ) (p q : Pt) :
    hullDist (vertex w p) (vertex w q) = dist w p q :=
  hull_anchor _ _

theorem hullMetric (w : ℤ → ℕ) : Metric (@hullDist w) := by
  constructor
  · intro f
    apply le_antisymm (hullDist_le _ _ (by simp))
    exact (abs_nonneg _).trans (eval_le f f (0,0))
  · intro f g
    apply le_antisymm
    · exact hullDist_le f g fun p => (abs_sub_comm ..).trans_le (eval_le g f p)
    · exact hullDist_le g f fun p => (abs_sub_comm ..).trans_le (eval_le f g p)
  · intro f g h
    exact hullDist_le f h fun p =>
      (abs_sub_le ..).trans (add_le_add (eval_le f g p) (eval_le g h p))

instance : MetricSpace (Hull w) where
  dist := hullDist
  dist_self := (hullMetric w).diag
  dist_comm := (hullMetric w).sym
  dist_triangle := (hullMetric w).tri
  eq_of_dist_eq_zero := by
    intro f g h
    apply Subtype.ext
    funext p
    exact sub_eq_zero.mp (abs_nonpos_iff.mp ((eval_le f g p).trans_eq h))

namespace Isometric

def into (h : Isometric w r F) (a : A) : Hull w := ⟨F a,h.1 a⟩

theorem distance (h : Isometric w r F) (a b : A) :
    hullDist (h.into a) (h.into b) = r a b :=
  (h.2 a b).csSup_eq (Set.range_nonempty _)

theorem anchor (h : Isometric w r F) (a : A) (p : Pt) :
    hullDist (h.into a) (vertex w p) = F a p :=
  hull_anchor _ _

theorem isometry [PseudoMetricSpace A] (h : Isometric w Dist.dist F) :
    Isometry h.into :=
  isometry_iff_dist_eq.mpr h.distance

end Isometric
end
end PlanarHull
