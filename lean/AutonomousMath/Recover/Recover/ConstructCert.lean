import Recover.ConstructPairs
import Recover.ConstructMetric

/-! # Uniqueness from the measured sums and differences -/

namespace Recover.Grid
open Point Body

variable {h f p : ℕ} {u : Secret h f p} {e : Table (Label h f p)}

private def Reads (u : Secret h f p) (e : Table (Label h f p)) : Prop :=
  ∀ q : Probe h f p, e (edge u q).1 (edge u q).2 = d u (edge u q).1 (edge u q).2

private theorem Reads.atCenter (a : Reads u e) (y : Label h f p) :
    e (.inl center) y = d u (.inl center) y := a (.atCenter y)

private theorem Reads.atRoot (a : Reads u e) (y : Label h f p) :
    e (.inl root) y = d u (.inl root) y := a (.atRoot y)

private theorem Reads.atAnchor (a : Reads u e) (b : Fin f) (y : Label h f p) :
    e (.inr (b, anchor)) y = d u (.inr (b, anchor)) y := a (.atAnchor b y)

private theorem Reads.incidence (a : Reads u e) (x : Cell h) (t : Fin 2) :
    e (.inl (cell x)) (.inl (marker (t, coord x t))) = 1 := by
  simpa [edge, d, raw, base] using a (.incidence x t)

private theorem Reads.internal (a : Reads u e) (b : Fin f) (x y : Body p) :
    e (.inr (b,x)) (.inr (b,y)) = (within x y : ℝ) := by
  simpa [edge, d, raw, blocks] using a (.internal b x y)

/-- A sum through z forces the upper bound. A difference through w forces
the lower bound. -/
private theorem pin (m : Metric e) {x y : Label h f p} (z w : Label h f p)
    (up : e x z + e y z = d u x y) (lo : e x w + d u x y = e y w) :
    e x y = d u x y := by
  apply le_antisymm
  · rw [← up, m.symm y z]
    exact m.tri x z y
  · have h := m.tri y x w
    rw [m.symm y x, ← lo, add_comm (e x w)] at h
    exact le_of_add_le_add_right h

private theorem Reads.cell_marker (a : Reads u e) (m : Metric e)
    (x : Cell h) (y : Marker h) :
    e (.inl (cell x)) (.inl (marker y)) = d u (.inl (cell x)) (.inl (marker y)) := by
  obtain ⟨t,j⟩ := y
  by_cases inc : coord x t = j
  · subst j
    exact a (.incidence x t)
  · apply pin m (.inl root) (.inl (marker (t, coord x t)))
    · rw [m.symm _ (.inl root), m.symm (.inl (marker _)) (.inl root),
        a.atRoot, a.atRoot]
      norm_num [d, raw, base, inc]
    · have he := a (.markers (t,j) (t, coord x t))
      simp only [edge] at he
      rw [a.incidence, he]
      norm_num [d, raw, base, inc, Ne.symm inc]

private theorem Reads.cells (a : Reads u e) (m : Metric e) (x y : Cell h) :
    e (.inl (cell x)) (.inl (cell y)) = d u (.inl (cell x)) (.inl (cell y)) := by
  by_cases same : x = y
  · subst y
    rw [m.diag, (metric u).diag]
  have sep : ∃ t, coord y t ≠ coord x t := by
    by_cases h1 : y.1 = x.1
    · exact ⟨1, show y.2 ≠ x.2 from fun h2 => same (Prod.ext h1 h2).symm⟩
    · exact ⟨0, h1⟩
  obtain ⟨t,ht⟩ := sep
  apply pin m (.inl root) (.inl (marker (t, coord x t)))
  · rw [m.symm _ (.inl root), m.symm (.inl (cell y)) (.inl root), a.atRoot, a.atRoot]
    norm_num [d, raw, base, same]
  · rw [a.incidence, a.cell_marker m]
    norm_num [d, raw, base, same, ht]

private theorem Reads.block_cell (a : Reads u e) (m : Metric e) (b : Fin f)
    (v : Body p) (x : Cell h) :
    e (.inr (b,v)) (.inl (cell x)) = d u (.inr (b,v)) (.inl (cell x)) := by
  have hv : e (.inl (cell x)) (.inr (b, vert (u (x,b)))) = 2 := by
    simpa [edge, d, raw, spoke, link] using a (.selectedV x b)
  have hh : e (.inl (cell x)) (.inr (b, horiz (u (x,b)))) = 5 := by
    simpa [edge, d, raw, spoke, link] using a (.selectedH x b)
  cases v with
  | anchor => exact a (.atAnchor _ _)
  | vert j | horiz j =>
    by_cases hit : u (x,b) = j
    · subst j
      rw [m.symm, (metric u).symm]
      first | exact a (.selectedV _ _) | exact a (.selectedH _ _)
    · apply pin m (.inr (b, vert (u (x,b)))) (.inr (b, horiz (u (x,b))))
      · rw [a.internal, hv]
        norm_num [d, raw, spoke, link, within, hit, Ne.symm hit]
      · rw [a.internal, hh]
        norm_num [d, raw, spoke, link, within, hit, Ne.symm hit]

private theorem Reads.block_marker (a : Reads u e) (m : Metric e) (b : Fin f)
    (v : Body p) (y : Marker h) :
    e (.inr (b,v)) (.inl (marker y)) = d u (.inr (b,v)) (.inl (marker y)) := by
  apply pin m (.inl center) (.inr (b,anchor))
  · rw [m.symm _ (.inl center), m.symm (.inl (marker _)) (.inl center),
      a.atCenter, a.atCenter]
    simp [d, raw, spoke, base, add_comm]
  · rw [a.internal, m.symm (.inl (marker _)) _, a.atAnchor]
    cases v <;> norm_num [d, raw, spoke, radius, within]

private theorem Reads.two_blocks (a : Reads u e) (m : Metric e) (b c : Fin f)
    (v w : Body p) :
    e (.inr (b,v)) (.inr (c,w)) = d u (.inr (b,v)) (.inr (c,w)) := by
  by_cases same : b = c
  · subst c
    exact a (.internal b v w)
  apply pin m (.inl center) (.inr (b,anchor))
  · rw [m.symm _ (.inl center), m.symm (.inr (c,w)) (.inl center), a.atCenter, a.atCenter]
    simp [d, raw, spoke, blocks, same]
  · rw [a.internal, m.symm (.inr (c,w)) _, a.atAnchor]
    cases v <;> norm_num [d, raw, blocks, same, radius, within, ← add_assoc]

private theorem Reads.points (a : Reads u e) (m : Metric e) (x y : Point h) :
    e (.inl x) (.inl y) = d u (.inl x) (.inl y) := by
  cases x <;> cases y <;>
    first
    | exact a.atRoot _
    | exact a.atCenter _
    | exact a (.markers _ _)
    | exact a.cells m _ _
    | exact a.cell_marker m _ _
    | rw [m.symm, (metric u).symm]
      first | exact a.atRoot _ | exact a.atCenter _ | exact a.cell_marker m _ _

private theorem Reads.mixed (a : Reads u e) (m : Metric e)
    (b : Fin f) (v : Body p) (y : Point h) :
    e (.inr (b,v)) (.inl y) = d u (.inr (b,v)) (.inl y) := by
  cases y with
  | center =>
    rw [m.symm, (metric u).symm]
    exact a.atCenter _
  | root =>
    rw [m.symm, (metric u).symm]
    exact a.atRoot _
  | cell x => exact a.block_cell m b v x
  | marker y => exact a.block_marker m b v y

theorem cert (u : Secret h f p) : Cert (d u) (queries u) := by
  intro e m he
  have a : Reads u e := fun q => he _ (edge_mem u q)
  funext x y
  rcases x with x | ⟨b,v⟩ <;> rcases y with y | ⟨c,w⟩
  · exact a.points m x y
  · rw [m.symm, (metric u).symm]
    exact a.mixed m c w x
  · exact a.mixed m b v y
  · exact a.two_blocks m b c v w

end Recover.Grid
