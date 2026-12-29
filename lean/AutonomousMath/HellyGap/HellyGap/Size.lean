import HellyGap.Graph
import Mathlib.Combinatorics.SimpleGraph.Diam
import Mathlib.Data.Nat.Log
import Mathlib.Combinatorics.SimpleGraph.Bipartite
import Mathlib.SetTheory.Cardinal.Finite

/-! # Sparsity and size of the examples

The map `grid` places the vertices injectively in a finite square, and
`grid_edge` sends every edge to a horizontal or vertical unit segment.
Here we also verify bipartiteness, a degree bound and an explicit size
bound for the graphs with large unrestricted Helly gap.
-/

namespace HellyGap

/-- Color a row by the parity of its height. -/
theorem bipartite (k : Nat) : (graph k).IsBipartite := by
  refine ⟨SimpleGraph.Coloring.mk (fun p => ⟨p.val.2.toNat % 2,by omega⟩) ?_⟩
  intro p q e h
  have hp := p.property.1
  have hq := q.property.1
  have hs := (show Step p.val q.val from e).2.1
  have he : p.val.2.toNat % 2 = q.val.2.toNat % 2 := congrArg Fin.val h
  omega

/-- The two signs of a step identify a neighbor. -/
theorem neighbor_bound {k : Nat} (p : Vertex k) :
    Nat.card ((graph k).neighborSet p) ≤ 4 := by
  let direction : (graph k).neighborSet p → Bool × Bool :=
    fun q => (decide (q.val.val.1 < p.val.1),decide (q.val.val.2 < p.val.2))
  have hinj : Function.Injective direction := by
    intro q u he
    have hq : Step p.val q.val.val := q.property
    have hu : Step p.val u.val.val := u.property
    have hx := congrArg Prod.fst he
    have hy := congrArg Prod.snd he
    simp only [direction,decide_eq_decide] at hx hy
    unfold Step at hq hu
    apply Subtype.ext
    apply Subtype.ext
    apply Prod.ext <;> omega
  have h := Nat.card_le_card_of_injective direction hinj
  rw [Nat.card_eq_fintype_card (α := Bool × Bool)] at h
  exact h

theorem degree_le_four {k : Nat} (p : Vertex k) [Fintype ((graph k).neighborSet p)] :
    (graph k).degree p ≤ 4 := by
  rw [← SimpleGraph.card_neighborSet_eq_degree, ← Nat.card_eq_fintype_card]
  exact neighbor_bound p

/-- Number of vertices bounded by the enclosing square. -/
theorem vertex_bound (k : Nat) : Nat.card (Vertex k) ≤ (top k+1)^2 := by
  have h := Nat.card_le_card_of_injective grid (grid_injective k)
  rw [Nat.card_prod,Nat.card_fin] at h
  rw [pow_two]
  exact h

private theorem side (k : Nat) : top k+1 = 4*2^k := by
  have h : 0 < (2:Nat)^k := Nat.pow_pos (by decide)
  unfold top edgeLevel
  omega

/-- An exponential bound on the order at any prescribed error. -/
theorem obstruction_size (h : Nat) : Nat.card (Vertex (2*h+2)) ≤ 256*16^h := by
  have hb := vertex_bound (2*h+2)
  rw [side, Nat.add_comm (2*h) 2, pow_add, ← mul_assoc, mul_pow,
    pow_mul 2 2 h, ← pow_mul, Nat.mul_comm h 2, pow_mul, Nat.add_comm 2 (2*h)] at hb
  exact hb

/-- A family of small, bounded-degree bipartite graphs with unbounded
ratio of unrestricted to equal-radius error. -/
theorem bounded_degree_gap (h : Nat) :
    ∃ (V : Type) (_ : Finite V) (G : SimpleGraph V),
      G.Connected ∧ G.IsBipartite ∧ (∀ p, Nat.card (G.neighborSet p) ≤ 4) ∧
      Nat.card V ≤ 256*16^h ∧ EqualRadius G 1 ∧ ¬ EqualRadius G 0 ∧ ¬ AllRadii G h :=
  ⟨Vertex (2*h+2),inferInstance,graph _,connected _,bipartite _,neighbor_bound,
    obstruction_size h,equalRadius_one _,not_equalRadius_zero (by omega),not_allRadii h⟩

/-- At an odd top row, the total shift above any lower row cannot
exceed their height difference. An even starting row gives one unit
of slack. -/
private theorem shift_to_odd {y L : Nat} (h : y ≤ L) (ho : L % 2 = 1) :
    rise L + y ≤ rise y + L ∧ (y % 2 = 0 → rise L + y < rise y + L) := by
  by_cases e : y = L
  · subst y; omega
  obtain ⟨ha,hb⟩ := shift_to_odd (show y+1 ≤ L by omega) ho
  by_cases he : y % 2 = 0
  · have hr := rise_even (y := (y:Int)) (by omega) (by omega)
    rw [Int.natCast_add, Int.natCast_one, hr] at ha
    omega
  have hs := hb (by omega)
  have := rise_lipschitz (show (y:Int) ≤ ((y+1:Nat):Int) by omega)
  omega
termination_by L-y
decreasing_by omega

private theorem z_sides {k : Nat} (p : Vertex k) :
    -(top k:Int) + rise (top k) ≤ z p.val ∧ z p.val ≤ (top k:Int) + rise (top k) := by
  have hp := p.property
  have hm := rise_mono hp.2.1
  unfold Valid at hp
  have ht := (shift_to_odd (show p.val.2.toNat ≤ top k by omega) (top_odd k)).1
  rw [Int.toNat_of_nonneg hp.1] at ht
  unfold z
  omega

/-- The diameter is attained by the two top corners. -/
theorem graph_diam (k : Nat) : (graph k).diam = 2*top k := by
  apply Nat.le_antisymm
  · obtain ⟨p,q,he⟩ := (graph k).exists_dist_eq_diam
    rw [← he,graph_dist]
    apply distance_le.mpr
    have hp := p.property
    have hq := q.property
    have hzp := z_sides p
    have hzq := z_sides q
    unfold Valid at hp hq
    omega
  let p : Vertex k := ⟨((top k:Int),top k), by simp only [Valid]; omega⟩
  let q : Vertex k := ⟨(-(top k:Int),top k), by simp only [Valid]; omega⟩
  have hd := SimpleGraph.dist_le_diam (u := p) (v := q)
    (SimpleGraph.connected_iff_ediam_ne_top.mp (connected k))
  rw [graph_dist,distance_le] at hd
  simp only [p,q] at hd
  omega

/-- Counting the dyadic levels requires only a lower estimate on
the height at which a given number of marks has appeared. -/
private theorem mark_height (y : Nat) : 2 * 2^(marks y) ≤ y+2 := by
  rw [marks.eq_1]
  split
  · rw [Nat.pow_zero]; omega
  have := mark_height ((y-2)/2)
  rw [Nat.pow_succ]
  omega
termination_by y
decreasing_by omega

/-- A single smaller radius already forces logarithmic growth. -/
theorem graph_small_exception {k h : Nat} (H : ExceptionalAt (graph k) k (top k-k) h) :
    k ≤ h + Nat.log 2 k := by
  obtain ⟨c,hc,hb⟩ := triple_bounds k
  obtain ⟨x,hx,hy,hz⟩ := H.triple (p := c 0) (q := c 1) (z := c 2)
    (hc 0 1) (hc 0 2) (hc 1 2)
  have he : k ≤ h + marks (k+h) := by
    apply hb
    refine ⟨x,fun i => ?_⟩
    have hi : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    rcases hi with rfl|rfl|rfl
    · exact hx
    · exact hy
    · exact hz
  by_cases hk : k ≤ h
  · omega
  have hp := mark_height (k+h)
  have hl := Nat.le_log_of_pow_le (show 1 < 2 by decide)
    (show 2^(marks (k+h)) ≤ k by omega)
  omega

theorem graph_equalGap {k : Nat} (hk : 1 ≤ k) : equalGap (graph k) = 1 := by
  have hu := equalGap_le (equalRadius_one k)
  have hl : equalGap (graph k) ≠ 0 := by
    intro he
    have h : EqualRadius (graph k) (equalGap (graph k)) := equalGap_spec (connected k)
    rw [he] at h
    exact not_equalRadius_zero hk h
  omega

theorem graph_hellyGap_ge (k : Nat) : k ≤ hellyGap (graph k) + Nat.log 2 k :=
  graph_small_exception (AllRadii.oneException (hellyGap_spec (connected k)) k (top k-k))

theorem graph_hellyGap_gt (h : Nat) : h < hellyGap (graph (2*h+2)) := by
  by_contra! hh
  apply not_allRadii h
  intro I c r hd
  obtain ⟨x,hx⟩ := hellyGap_spec (connected (2*h+2)) c r hd
  exact ⟨x,fun i => (hx i).trans (Nat.add_le_add_left hh (r i))⟩

end HellyGap
