import PlaneFit.Trail

/-! Splitting a list by total edge weight. -/

namespace PlaneFit

variable {V : Type*} {r : V → V → ℝ} {l : Edges V}

/-- Stop at the first step whose inclusion raises the prefix weight to `t`. -/
private theorem first_crossing {t : ℝ} (ht : 0 < t) (h : t ≤ total r l) :
    ∃ (a b : Edges V) (i j : V), l = a ++ (i, j) :: b ∧
      total r a < t ∧ t ≤ total r a + r i j := by
  induction l generalizing t with
  | nil => exact (ht.not_ge (by simpa using h)).elim
  | cons e l ih =>
    obtain ⟨x, y⟩ := e
    rw [total_cons] at h
    by_cases hx : t ≤ r x y
    · exact ⟨[], l, x, y, rfl, ht, by simpa using hx⟩
    obtain ⟨a, b, i, j, he, ha, hb⟩ := ih (t := t - r x y)
      (by linarith only [hx]) (by linarith only [h])
    refine ⟨(x, y) :: a, b, i, j, by rw [he, List.cons_append], ?_, ?_⟩
    · rw [total_cons]
      linarith only [ha]
    · rw [total_cons]
      linarith only [hb]

/-- Either split into two parts each carrying at least a quarter of the
weight, or isolate a single edge carrying at least half of it. -/
theorem midpoint (hr : ∀ i j, 0 < r i j) (hl : l ≠ []) :
    (∃ a b : Edges V, l = a ++ b ∧ total r l ≤ 4 * total r a ∧ total r l ≤ 4 * total r b) ∨
    (∃ (a b : Edges V) (i j : V), l = a ++ (i, j) :: b ∧ total r l ≤ 2 * r i j) := by
  have hp := total_pos hr hl
  obtain ⟨a, b, i, j, he, ha, hb⟩ := first_crossing (r := r) (l := l) (t := total r l / 4)
    (by linarith only [hp]) (by linarith only [hp])
  by_cases h : total r l ≤ 4 * total r b
  · left
    refine ⟨a ++ [(i, j)], b, by rw [he, List.append_assoc]; rfl, ?_, h⟩
    rw [total_append, total_cons, total_nil, add_zero]
    linarith only [hb]
  · right
    refine ⟨a, b, i, j, he, ?_⟩
    have hsum : total r l = total r a + (r i j + total r b) := by
      rw [he, total_append, total_cons]
    linarith only [ha, h, hsum]

end PlaneFit
