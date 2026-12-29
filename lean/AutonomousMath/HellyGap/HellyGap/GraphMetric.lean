import HellyGap.Coordinates
import Mathlib.Combinatorics.SimpleGraph.Metric

/-! # The graph and its shortest-path metric

The formula in `HellyGap.Coordinates` computes the ordinary graph
distance on a finite connected simple graph. All edges have unit cost.
-/

namespace HellyGap

/-- Vertices of the triangle with `k` marked levels. -/
abbrev Vertex (k : Nat) := {p : Point // Valid k p}

instance vertexNonempty (k : Nat) : Nonempty (Vertex k) :=
  ⟨⟨(0,0),nil_valid k⟩⟩

/-- Ordinary square-grid coordinates. -/
def grid {k : Nat} (p : Vertex k) : Fin (top k+1) × Fin (top k+1) :=
  let h := p.property
  (⟨((p.val.2+p.val.1)/2).toNat, by unfold Valid at h; omega⟩,
   ⟨((p.val.2-p.val.1)/2).toNat, by unfold Valid at h; omega⟩)

theorem grid_injective (k : Nat) : Function.Injective (grid (k := k)) := by
  intro p q e
  have hp := p.property
  have hq := q.property
  have h₁ := congrArg (fun a => a.1.val) e
  have h₂ := congrArg (fun a => a.2.val) e
  simp only [grid] at h₁ h₂
  unfold Valid at hp hq
  apply Subtype.ext
  apply Prod.ext <;> omega

instance vertexFinite (k : Nat) : Finite (Vertex k) :=
  Finite.of_injective grid (grid_injective k)

/-- Keep the grid edges respecting the third coordinate. -/
def graph (k : Nat) : SimpleGraph (Vertex k) where
  Adj p q := Step p.val q.val
  symm := ⟨fun _ _ e => step_comm e⟩
  loopless := ⟨fun p e => by
    have hs := step_distance (p := p.val) (q := p.val) e
    rw [distance_self] at hs
    omega⟩

/-- Each edge maps to a horizontal or vertical unit grid segment. -/
theorem grid_edge {k : Nat} {p q : Vertex k} (e : (graph k).Adj p q) :
    ((grid p).1.val : Int) - (grid q).1.val = 0 ∧
      (((grid p).2.val : Int) - (grid q).2.val).natAbs = 1 ∨
    ((grid p).2.val : Int) - (grid q).2.val = 0 ∧
      (((grid p).1.val : Int) - (grid q).1.val).natAbs = 1 := by
  have hp := p.property
  have hq := q.property
  change Step p.val q.val at e
  unfold Step at e
  unfold Valid at hp hq
  simp only [grid]
  omega

/-- Any walk has at least the length given by the formula. -/
theorem distance_lower {k : Nat} {p q : Vertex k} (w : (graph k).Walk p q) :
    distance p.val q.val ≤ w.length := by
  induction w with
  | nil => rw [SimpleGraph.Walk.length_nil, distance_self]
  | @cons p u q e w ih =>
    have ht := distance_triangle p.val u.val q.val
    rw [step_distance (p := p.val) (q := u.val) e] at ht
    rw [SimpleGraph.Walk.length_cons]
    omega

private theorem decrease {k : Nat} {p q : Vertex k} (hne : p ≠ q)
    (hy : p.val.2 ≤ q.val.2) :
    ∃ u : Vertex k, (graph k).Adj p u ∧ distance u.val q.val < distance p.val q.val := by
  have hu : ∃ u, Valid k u ∧ Step p.val u ∧ distance u q.val < distance p.val q.val := by
    by_cases he : p.val.2 = q.val.2
    · exact lateral_step p.property q.property he (fun h => hne (Subtype.ext h))
    exact ascend_step p.property q.property (by omega)
  obtain ⟨u,hv,e,lt⟩ := hu
  exact ⟨⟨u,hv⟩,e,lt⟩

/-- Starting a step at the lower end, and reversing if necessary,
constructs a walk attaining the bound. -/
theorem shortest_walk {k : Nat} (p q : Vertex k) :
    ∃ w : (graph k).Walk p q, w.length = distance p.val q.val := by
  by_cases he : p = q
  · subst q
    exact ⟨.nil, (distance_self p.val).symm⟩
  by_cases hy : p.val.2 ≤ q.val.2
  · obtain ⟨u,e,lt⟩ := decrease he hy
    obtain ⟨w,hw⟩ := shortest_walk u q
    have h := distance_lower (.cons e w)
    rw [SimpleGraph.Walk.length_cons] at h
    exact ⟨.cons e w, by rw [SimpleGraph.Walk.length_cons]; omega⟩
  obtain ⟨u,e,lt⟩ := decrease (Ne.symm he) (by omega)
  obtain ⟨w,hw⟩ := shortest_walk u p
  have h := distance_lower (.cons e w)
  rw [SimpleGraph.Walk.length_cons, distance_comm q.val p.val] at h
  rw [distance_comm q.val p.val] at lt
  exact ⟨(SimpleGraph.Walk.cons e w).reverse, by
    rw [SimpleGraph.Walk.length_reverse, SimpleGraph.Walk.length_cons]; omega⟩
termination_by distance p.val q.val
decreasing_by
  · exact lt
  · rw [distance_comm p.val q.val]; exact lt

theorem connected (k : Nat) : (graph k).Connected := by
  constructor
  intro p q
  obtain ⟨w,_⟩ := shortest_walk p q
  exact ⟨w⟩

/-- Exact distance formula with Mathlib's unweighted graph metric. -/
theorem graph_dist (k : Nat) (p q : Vertex k) :
    (graph k).dist p q = distance p.val q.val := by
  obtain ⟨w,hw⟩ := shortest_walk p q
  obtain ⟨v,hv⟩ := (connected k).exists_walk_length_eq_dist p q
  exact Nat.le_antisymm ((SimpleGraph.dist_le w).trans (Nat.le_of_eq hw))
    ((distance_lower v).trans (Nat.le_of_eq hv))

end HellyGap
