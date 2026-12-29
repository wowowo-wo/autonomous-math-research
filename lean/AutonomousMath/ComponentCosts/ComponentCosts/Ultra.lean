import ComponentCosts.Vertex

/-! Replacing the original gadget distances by three ultrametric levels.
The only short edges that change their deadline behavior are paid pairs. -/
namespace ComponentCosts.Gadget

open Vertex
open scoped Classical

variable {ι : Type} {a b c q : ℝ}

def twin (x y : Vertex ι) : Prop :=
  ∃ i, (x = core i ∧ y = probe i) ∨ (x = probe i ∧ y = core i)

noncomputable def ultra (a b c : ℝ) (x y : Vertex ι) : ℝ :=
  if x = y then 0 else if x = hub ∨ y = hub then c else if twin x y then a else b

private theorem twin_symm {x y : Vertex ι} (h : twin x y) : twin y x := by
  obtain ⟨i, h⟩ := h
  exact ⟨i, by tauto⟩

private theorem twin_unique {x y z : Vertex ι} (h : twin x y) (g : twin y z) : x = z := by
  obtain ⟨i, h⟩ := h
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simpa [twin, eq_comm] using g

theorem ultra_symm (a b c : ℝ) (x y : Vertex ι) : ultra a b c x y = ultra a b c y x := by
  have e : twin x y ↔ twin y x := ⟨twin_symm, twin_symm⟩
  unfold ultra
  split_ifs <;> first | rfl | tauto

theorem ultra_pos (ha : 0 < a) (hab : a < b) (hbc : b < c)
    {x y : Vertex ι} (ne : x ≠ y) : 0 < ultra a b c x y := by
  simp only [ultra, ite_eq_right ne]
  split_ifs
  exacts [ha.trans (hab.trans hbc), ha, ha.trans hab]

theorem ultra_nonneg (ha : 0 < a) (hab : a < b) (hbc : b < c)
    (x y : Vertex ι) : 0 ≤ ultra a b c x y := by
  by_cases h : x = y
  · simp [ultra, h]
  · exact (ultra_pos ha hab hbc h).le

theorem strong (ha : 0 < a) (hab : a < b) (hbc : b < c)
    (x y z : Vertex ι) :
    ultra a b c x z ≤ max (ultra a b c x y) (ultra a b c y z) := by
  by_cases hxz : x = z
  · rw [hxz]
    exact le_max_of_le_right (by simpa [ultra] using ultra_nonneg ha hab hbc y z)
  by_cases hxy : x = y
  · subst y
    exact le_max_right _ _
  by_cases hyz : y = z
  · subst y
    exact le_max_left _ _
  by_cases h : x = hub ∨ z = hub
  · rcases h with rfl | rfl
    · exact le_max_of_le_left (by simp [ultra, hxz, hxy])
    · exact le_max_of_le_right (by simp [ultra, hxz, hyz])
  have small : ultra a b c x z ≤ b := by
    simp only [ultra, ite_eq_right hxz, ite_eq_right h]
    split
    · exact hab.le
    · exact le_rfl
  have large {u v : Vertex ι} (ne : u ≠ v) (nt : ¬ twin u v) : b ≤ ultra a b c u v := by
    simp only [ultra, ite_eq_right ne, ite_eq_right nt]
    split
    · exact hbc.le
    · exact le_rfl
  by_cases t : twin x y
  · exact le_max_of_le_right (small.trans (large hyz (fun g => hxz (twin_unique t g))))
  · exact le_max_of_le_left (small.trans (large hxy t))

@[instance_reducible] noncomputable def ultraMetric (ha : 0 < a) (hab : a < b) (hbc : b < c) :
    MetricSpace (Vertex ι) where
  dist := ultra a b c
  dist_self x := by simp [ultra]
  dist_comm := ultra_symm _ _ _
  dist_triangle x y z := (strong ha hab hbc x y z).trans (max_le
    (le_add_of_nonneg_right (ultra_nonneg ha hab hbc y z))
    (le_add_of_nonneg_left (ultra_nonneg ha hab hbc x y)))
  eq_of_dist_eq_zero := by
    intro x y h
    by_contra ne
    exact (ultra_pos ha hab hbc ne).ne h.symm

private theorem short (U : ι → Set ι) {x y : Vertex ι} (ar : arrow x y) :
    (∃ i, obs U i = {x,y}) ∨ twin x y := by
  obtain ⟨i, hx, hy⟩ := ar
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
  · exact Or.inl ⟨.paid (.test i), rfl⟩
  · exact Or.inl ⟨.paid (.left i), rfl⟩
  · exact Or.inr ⟨i, Or.inl ⟨rfl,rfl⟩⟩
  · exact Or.inl ⟨.paid (.right i), Set.pair_comm _ _⟩

private theorem twin_arrow {x y : Vertex ι} (t : twin x y) : arrow x y ∨ arrow y x := by
  obtain ⟨i, h⟩ := t
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact Or.inl ⟨i, Or.inr rfl, Or.inl rfl⟩
  · exact Or.inr ⟨i, Or.inr rfl, Or.inl rfl⟩

theorem compare {ι : Type} (U : ι → Set ι) {a b c q : ℝ}
    (ha : 0 < a) (hab : a < b) (hbc : b < c)
    (hq : 1 < q) (hm : b ≤ q*a) (hn : c ≤ q*b) (hl : q*a < c) (x y : Vertex ι) :
    (∃ i, obs U i = {x,y}) ∨
      ∀ u v : Vertex ι, length q u v ≤ q * length q x y ↔ ultra a b c u v ≤ q * ultra a b c x y := by
  have pos := zero_lt_one.trans hq
  have gt : 1 < min q 2 := lt_min hq (by norm_num)
  have big : q < q * min q 2 := lt_mul_of_one_lt_right pos gt
  have mid : min q 2 ≤ q := min_le_left _ _
  by_cases xy : x = y
  · right
    intro u v
    by_cases uv : u = v
    · simp [length, ultra, xy, uv]
    · have lp : 0 < length q u v := by
        simp only [length, ite_eq_right uv]
        split_ifs
        exacts [pos.trans big, zero_lt_one, zero_lt_one.trans gt]
      simp [show length q x y = 0 by simp [length, xy],
        show ultra a b c x y = 0 by simp [ultra, xy], lp.not_ge, (ultra_pos ha hab hbc uv).not_ge]
  by_cases hubpair : x = hub ∨ y = hub
  · left
    rcases hubpair with rfl | rfl
    · exact ⟨.paid (.fan ⟨y, Ne.symm xy⟩), rfl⟩
    · exact ⟨.paid (.fan ⟨x, xy⟩), Set.pair_comm _ _⟩
  by_cases t : twin x y
  · right
    intro u v
    have old : length q x y = 1 := by simp [length, xy, hubpair, twin_arrow t]
    have new : ultra a b c x y = a := by simp [ultra, xy, hubpair, t]
    rw [old, new, mul_one]
    by_cases uv : u = v
    · simp [length, ultra, uv, pos.le, (ha.trans_le (hab.le.trans hm)).le]
    by_cases hh : u = hub ∨ v = hub
    · simp [length, ultra, uv, hh, big.not_ge, hl.not_ge]
    · have ol : length q u v ≤ q := by
        simp only [length, ite_eq_right uv, ite_eq_right hh]
        split
        · exact hq.le
        · exact mid
      have ne : ultra a b c u v ≤ q*a := by
        simp only [ultra, ite_eq_right uv, ite_eq_right hh]
        split
        · exact hab.le.trans hm
        · exact hm
      exact iff_of_true ol ne
  by_cases ar : arrow x y ∨ arrow y x
  · left
    rcases ar with h | h
    · exact (short U h).resolve_right t
    · obtain ⟨i, eq⟩ := (short U h).resolve_right (fun g => t (twin_symm g))
      exact ⟨i, eq.trans (Set.pair_comm _ _)⟩
  right
  intro u v
  have old : length q x y = min q 2 := by simp [length, xy, hubpair, ar]
  have new : ultra a b c x y = b := by simp [ultra, xy, hubpair, t]
  rw [old, new]
  apply iff_of_true
  · unfold length
    split_ifs
    exacts [(pos.trans big).le, le_rfl, (hq.trans big).le, mid.trans big.le]
  · unfold ultra
    split_ifs
    exacts [ha.le.trans (hab.le.trans (hbc.le.trans hn)), hn,
      hab.le.trans (hbc.le.trans hn), hbc.le.trans hn]

end ComponentCosts.Gadget
