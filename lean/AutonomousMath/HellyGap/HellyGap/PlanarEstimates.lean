import HellyGap.PlanarGrid
import HellyGap.Cycle

/-! # Estimates for subdivided grid triangles

Uniform subdivision scales the obstruction from three balls, up to the
distance to the nearest original vertex. In the equal-radius estimate we
retain the rounding terms so that subdivision of length one costs nothing.
-/

namespace HellyGap.Planar

variable {V : Type} {G : SimpleGraph V} {n l : ℕ}

/-- Convert the integer coordinate tests from the triangle and cycle drawings. -/
private theorem from_fin (f : V → Fin n × Fin n) (inj : Function.Injective f)
    (e : ∀ ⦃x y⦄, G.Adj x y →
      ((f x).1.val : Int) - (f y).1.val = 0 ∧
        (((f x).2.val : Int) - (f y).2.val).natAbs = 1 ∨
      ((f x).2.val : Int) - (f y).2.val = 0 ∧
        (((f x).1.val : Int) - (f y).1.val).natAbs = 1) : InGrid G n := by
  refine ⟨fun p => ((f p).1.val,(f p).2.val),?_,fun p => ⟨(f p).1.isLt,(f p).2.isLt⟩,?_⟩
  · exact fun _ _ h =>
      inj (Prod.ext (Fin.ext (congrArg Prod.fst h)) (Fin.ext (congrArg Prod.snd h)))
  intro p q h
  have := e h
  simp only [UnitEdge]
  omega

theorem triangle_grid (k : ℕ) : InGrid (graph k) (top k+1) :=
  from_fin grid (grid_injective k) (@grid_edge k)

theorem cycle_grid (l : ℕ) : InGrid (Cycle.graph l) (l+1) :=
  from_fin Cycle.grid (Cycle.grid_injective l) (@Cycle.grid_edge l)

private theorem marks_bound (y : ℕ) : 6 * marks y ≤ y := by
  rw [marks.eq_1]
  split
  · omega
  have := marks_bound ((y-2)/2)
  by_cases low : (y-2)/2 < 6
  · rw [marks.eq_1,ite_eq_left low]
    omega
  omega
termination_by y
decreasing_by omega

/-- The three balls at the top side and bottom corner already suffice. -/
theorem triangle_triple (k : ℕ) : 5*k ≤ 7*tripleGap (graph k) := by
  obtain ⟨c,hc,hb⟩ := triple_bounds k
  obtain ⟨x,hx,hy,hz⟩ := tripleGap_spec (connected k) (c 0) (c 1) (c 2)
    (top k-k) (top k-k) k (hc 0 1) (hc 0 2) (hc 1 2)
  have he : k ≤ tripleGap (graph k) + marks (k+tripleGap (graph k)) := by
    apply hb
    refine ⟨x,fun i => ?_⟩
    have hi : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    rcases hi with rfl|rfl|rfl
    · exact hx
    · exact hy
    · exact hz
  have := marks_bound (k+tripleGap (graph k))
  omega

open Subdivision

variable [Finite V]

theorem subdivide_diam (hg : G.Connected) (hl : 0 < l) :
    (Subdivision.graph G l).diam ≤ l*(G.diam+1) := by
  have hne := hg.nonempty
  have c := Subdivision.connected hg hl
  have := c.nonempty
  obtain ⟨x,y,he⟩ := (Subdivision.graph G l).exists_dist_eq_diam
  obtain ⟨p,hp⟩ := dense G hl x
  obtain ⟨q,hq⟩ := dense G hl y
  have h : G.dist p q ≤ G.diam :=
    SimpleGraph.dist_le_diam (SimpleGraph.connected_iff_ediam_ne_top.mp hg)
  rw [SimpleGraph.dist_comm] at hq
  have hd := Nat.mul_le_mul_left l h
  rw [← Subdivision.distance hg hl] at hd
  rw [← he,Nat.mul_succ]
  exact (c.dist_triangle.trans (Nat.add_le_add hp
    (c.dist_triangle.trans (Nat.add_le_add hd hq)))).trans (by omega)

theorem subdivide_triple (hg : G.Connected) (hl : 0 < l) :
    l*tripleGap G ≤ tripleGap (Subdivision.graph G l) + l/2 := by
  let T := tripleGap (Subdivision.graph G l)
  have c := Subdivision.connected hg hl
  rw [mul_comm, ← Nat.le_div_iff_mul_le hl]
  apply tripleGap_le
  intro x y z a b d xy xz yz
  have scale {p q : V} {r s : ℕ} (h : G.dist p q ≤ r+s) :
      (Subdivision.graph G l).dist (old G l p) (old G l q) ≤ l*r+l*s := by
    rw [Subdivision.distance hg hl,← mul_add]
    exact Nat.mul_le_mul_left _ h
  obtain ⟨w,hx,hy,hz⟩ := tripleGap_spec c (old G l x) (old G l y) (old G l z)
    (l*a) (l*b) (l*d) (scale xy) (scale xz) (scale yz)
  obtain ⟨q,hq⟩ := dense G hl w
  have back {p : V} {r : ℕ} (h : (Subdivision.graph G l).dist (old G l p) w ≤ l*r+T) :
      G.dist p q ≤ r+(T+l/2)/l := by
    have h' := c.dist_triangle.trans (Nat.add_le_add h hq)
    rw [Subdivision.distance hg hl] at h'
    suffices G.dist p q-r ≤ (T+l/2)/l by omega
    rw [Nat.le_div_iff_mul_le hl,mul_comm,Nat.mul_sub]
    omega
  exact ⟨q,back hx,back hy,back hz⟩

theorem subdivide_equal (hg : G.Connected) (hl : 0 < l) (h : EqualRadius G 1) :
    equalGap (Subdivision.graph G l) ≤ 2*l + 2*(l/2) - 1 := by
  apply equalGap_le
  intro I x r comp
  choose p hp using fun i => dense G hl (x i)
  obtain ⟨q,hq⟩ := h p (roundUp l r) fun i j =>
    project_pair hg hl (hp i) (hp j) (comp i j)
  refine ⟨old G l q,fun i => ?_⟩
  have h₁ := Nat.mul_le_mul_left l (hq i)
  rw [← Subdivision.distance hg hl,Nat.mul_succ] at h₁
  refine ((Subdivision.connected hg hl).dist_triangle.trans (Nat.add_le_add (hp i) h₁)).trans ?_
  have := rounding hl r
  omega

end HellyGap.Planar
