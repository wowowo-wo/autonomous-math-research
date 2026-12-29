import HellyGap.ExceptionalBounds
import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions

/-! # Sharp gaps on cycles of length divisible by four

For each vertex of the cycle there is an antipode at distance half the
circumference. Thus the family of all balls of radius one quarter of the
circumference forces the full half-diameter bound on the Helly gap.
-/

namespace HellyGap.Cycle

open SimpleGraph

variable {n l : ℕ}

private theorem adjacent {x y : Fin n} (h : 1 < n) :
    (cycleGraph n).Adj x y ↔
      x.val+1 = y.val ∨ y.val+1 = x.val ∨
      x.val+1 = n ∧ y.val = 0 ∨ y.val+1 = n ∧ x.val = 0 := by
  rw [cycleGraph_adj']
  rcases lt_trichotomy x y with lt|eq|gt
  · rw [Fin.coe_sub_iff_lt.mpr lt, Fin.sub_val_of_le lt.le]
    omega
  · subst y
    rw [Fin.sub_val_of_le (le_refl x)]
    omega
  rw [Fin.coe_sub_iff_lt.mpr gt, Fin.sub_val_of_le gt.le]
  omega

/-- Any walk either covers the ordinary separation of its endpoints,
or covers the complementary arc through the cut between the last and
first vertices. -/
private theorem walk_bound {x y : Fin n} (h : 1 < n) (w : (cycleGraph n).Walk x y) :
    x.val ≤ y.val+w.length ∧ y.val ≤ x.val+w.length ∨
    n+x.val ≤ y.val+w.length ∨ n+y.val ≤ x.val+w.length := by
  induction w with
  | nil => simp
  | cons edge w ih =>
    have := (adjacent h).mp edge
    rw [Walk.length_cons]
    omega

private theorem along {x y : Fin n} (h : 1 < n) (le : x.val ≤ y.val) :
    (cycleGraph n).dist x y ≤ y.val-x.val := by
  have c : (cycleGraph n).Connected := {preconnected := preconnected_cycleGraph, nonempty := ⟨x⟩}
  obtain ⟨y,hy⟩ := y
  change x.val ≤ y at le
  induction y, le using Nat.le_induction with
  | base => simp
  | succ y le ih =>
    have hy' : y < n := by omega
    have step : (cycleGraph n).Adj ⟨y,hy'⟩ ⟨y+1,hy⟩ := (adjacent h).mpr (.inl rfl)
    apply (c.dist_triangle (v := ⟨y,hy'⟩)).trans
    rw [dist_eq_one_iff_adj.mpr step]
    have := ih hy'
    dsimp only at this ⊢
    omega

/-- Cutting the cycle at zero gives the lengths of the two arcs. -/
theorem dist_sorted {x y : Fin n} (h : 1 < n) (le : x.val ≤ y.val) :
    (cycleGraph n).dist x y = min (y.val-x.val) (n+x.val-y.val) := by
  have c : (cycleGraph n).Connected := {preconnected := preconnected_cycleGraph, nonempty := ⟨x⟩}
  apply Nat.le_antisymm
  · refine le_min (along h le) ?_
    let a : Fin n := ⟨0,by omega⟩
    let b : Fin n := ⟨n-1,by omega⟩
    have step : (cycleGraph n).Adj a b := (adjacent h).mpr (by dsimp [a,b]; omega)
    have d₁ := along (x := a) (y := x) h (Nat.zero_le _)
    have d₂ := along (x := y) (y := b) h (by dsimp [b]; omega)
    rw [dist_comm] at d₁ d₂
    apply (c.dist_triangle (v := a)).trans
    apply (Nat.add_le_add_left (c.dist_triangle (v := b)) _).trans
    rw [dist_eq_one_iff_adj.mpr step]
    dsimp only [a,b] at d₁ d₂ ⊢
    omega
  obtain ⟨w,hw⟩ := c.exists_walk_length_eq_dist x y
  have := walk_bound h w
  omega

abbrev Vertex (l : ℕ) := Fin (4*l)
abbrev graph (l : ℕ) := cycleGraph (4*l)

theorem order (l : ℕ) : Nat.card (Vertex l) = 4*l := Nat.card_fin _

theorem connected (hl : 0 < l) : (graph l).Connected :=
  {preconnected := preconnected_cycleGraph, nonempty := ⟨⟨0,by omega⟩⟩}

theorem bipartite (l : ℕ) : (graph l).IsBipartite :=
  IsBipartite.cycleGraph_of_even ⟨2*l,by omega⟩

theorem degree_two (hl : 0 < l) (x : Vertex l) : (graph l).degree x = 2 := by
  have aux : ∀ n, 3 ≤ n → ∀ y : Fin n, (cycleGraph n).degree y = 2 := by
    rintro (_|_|_|n) hn y <;> first | omega | exact cycleGraph_degree_three_le
  exact aux _ (by omega) x

theorem neighbor_bound (hl : 0 < l) (x : Vertex l) :
    Nat.card ((graph l).neighborSet x) ≤ 2 := by
  rw [Nat.card_eq_fintype_card, card_neighborSet_eq_degree, degree_two hl]

theorem dist_le_half (hl : 0 < l) (x y : Vertex l) : (graph l).dist x y ≤ 2*l := by
  have h : 1 < 4*l := by omega
  unfold graph
  rcases le_total x.val y.val with le|le
  · rw [dist_sorted h le]
    omega
  rw [dist_comm, dist_sorted h le]
  omega

/-- Every vertex has an antipode exactly half a turn away. -/
theorem antipode (hl : 0 < l) (x : Vertex l) :
    ∃ y : Vertex l, (graph l).dist x y = 2*l := by
  have h : 1 < 4*l := by omega
  unfold graph
  by_cases hx : x.val < 2*l
  · refine ⟨⟨x.val+2*l,by omega⟩, ?_⟩
    rw [dist_sorted h (by dsimp; omega)]
    dsimp
    omega
  refine ⟨⟨x.val-2*l,by omega⟩, ?_⟩
  rw [dist_comm, dist_sorted h (by dsimp; omega)]
  dsimp
  omega

theorem diam (hl : 0 < l) : (graph l).diam = 2*l := by
  have c := connected hl
  have := c.nonempty
  apply Nat.le_antisymm
  · obtain ⟨x,y,h⟩ := (graph l).exists_dist_eq_diam
    rw [← h]
    exact dist_le_half hl x y
  obtain ⟨x⟩ := c.nonempty
  obtain ⟨y,h⟩ := antipode hl x
  rw [← h]
  exact dist_le_diam (connected_iff_ediam_ne_top.mp c)

theorem radius (hl : 0 < l) : (graph l).radius = ↑(2*l) := by
  have c := connected hl
  have := c.nonempty
  apply le_antisymm
  · apply radius_le_ediam.trans
    rw [← natCast_diam_eq_ediam_iff.mpr (connected_iff_ediam_ne_top.mp c), diam hl]
  obtain ⟨x,hx⟩ := (graph l).exists_eccent_eq_radius
  obtain ⟨y,hy⟩ := antipode hl x
  rw [← hx, ← hy]
  exact natCast_dist_le_edist.trans edist_le_eccent

/-- The radius-l balls about all vertices are compatible. A simultaneous
solution must cover the ball centered at its antipode. -/
theorem gaps (hl : 0 < l) :
    equalGap (graph l) = l ∧ hellyGap (graph l) = l ∧ tripleGap (graph l) ≤ l := by
  have c := connected hl
  have upper := helly_gap_half_diameter c
  rw [diam hl] at upper
  obtain ⟨h₁,h₂,h₃,_⟩ := four_gaps c
  have comp : ∀ x y : Vertex l, (graph l).dist x y ≤ l+l := fun x y =>
    (dist_le_half hl x y).trans (by omega)
  obtain ⟨x,hx⟩ := equalGap_spec c id l comp
  obtain ⟨y,h⟩ := antipode hl x
  rw [dist_comm] at h
  have hy : (graph l).dist y x ≤ l + equalGap (graph l) := hx y
  omega

/-- Traverse the four sides of the integer square, counting each
corner at the beginning of its outgoing side. -/
def grid (x : Vertex l) : Fin (l+1) × Fin (l+1) :=
  if a : x.val < l then (⟨x.val,by omega⟩,0)
  else if b : x.val < 2*l then (Fin.last l,⟨x.val-l,by omega⟩)
  else if c : x.val < 3*l then (⟨3*l-x.val,by omega⟩,Fin.last l)
  else (0,⟨4*l-x.val,by omega⟩)

theorem grid_injective (l : ℕ) : Function.Injective (grid (l := l)) := by
  intro x y h
  have h₁ := congrArg (fun p => p.1.val) h
  have h₂ := congrArg (fun p => p.2.val) h
  apply Fin.ext
  unfold grid at h₁ h₂
  split_ifs at h₁ h₂ <;> simp only [Fin.val_zero, Fin.val_last] at h₁ h₂ <;> omega

/-- The image of each edge is a horizontal or vertical unit segment. -/
theorem grid_edge {x y : Vertex l} (e : (graph l).Adj x y) :
    ((grid x).1.val : Int) - (grid y).1.val = 0 ∧
      (((grid x).2.val : Int) - (grid y).2.val).natAbs = 1 ∨
    ((grid x).2.val : Int) - (grid y).2.val = 0 ∧
      (((grid x).1.val : Int) - (grid y).1.val).natAbs = 1 := by
  have := x.isLt
  have step := (adjacent (by omega : 1 < 4*l)).mp e
  unfold grid
  split_ifs <;> simp only [Fin.val_zero, Fin.val_last] <;> omega

end HellyGap.Cycle
