import ComponentCosts.Dichotomy

/-! The sharp aspect ratio threshold. Two positive distances, or positive
distances separated by more than the deadline factor, always give linear cost. -/

namespace ComponentCosts.Observations

variable {μ C q : ℝ}

/-- Above q the shortest permitted distance 1 can be followed by two
successively reachable distances, the last beyond its own deadline. -/
theorem no_obstruction_Icc (hq : 1 < q) (hC : 1 ≤ C) :
    (¬ Obstruction (Set.Icc (1 : ℝ) C) q) ↔ C ≤ q := by
  constructor
  · intro no
    by_contra! gt
    let b := min q (C / q)
    have pos : 0 < q := zero_lt_one.trans hq
    have hb : 1 < b := lt_min hq ((one_lt_div pos).mpr gt)
    have bc : b < q * b := lt_mul_of_one_lt_left (zero_lt_one.trans hb) hq
    have top : q * b ≤ C := (le_div_iff₀' pos).mp (min_le_right _ _)
    exact no ⟨1, ⟨le_rfl, hC⟩, b, ⟨hb.le, bc.le.trans top⟩,
      q * b, ⟨(hb.trans bc).le, top⟩, zero_lt_one, hb, bc, hq,
      by rw [mul_one]; exact min_le_left _ _, le_rfl,
      by rw [mul_one]; exact lt_mul_of_one_lt_right pos hb⟩
  · rintro bound ⟨a, ha, b, _, c, hc, t⟩
    exact t.skip.not_ge (hc.2.trans (bound.trans
      (le_mul_of_one_le_right (zero_le_one.trans hq.le) ha.1)))

/-- For normalized nonzero distances in [1,C], universal integral
linear cost holds exactly through the endpoint C = μ². -/
theorem aspect_ratio (hμ : 1 < μ) (hC : 1 ≤ C) :
    (∀ P : Input 1, P.onScales (Set.Icc 1 C) → P.linearCost hμ.le) ↔ C ≤ μ * μ :=
  (all_metrics _ hμ.le).symm.trans (no_obstruction_Icc (Gadget.squared hμ) hC)

/-- Every larger aspect ratio permits all prescribed attainment sets,
already among ultrametrics with a full observation. -/
theorem aspect_prescribed (hμ : 1 < μ) (large : μ * μ < C) (M : AddSubmonoid ℕ) :
    ∃ (P : Input 1) (u : ℕ), P.onScales (Set.Icc 1 C) ∧ P.strongTriangle ∧
      P.closedRanges ∧ 0 < u ∧
      ∀ (K : Type) [Field K] (d r : ℕ), 0 < d →
        (P.Budget hμ.le K d r ↔ u*d < r ∨ (u*d = r ∧ d ∈ M)) := by
  apply prescribed hμ.le _ M
  have hq := Gadget.squared hμ
  by_contra no
  exact large.not_ge ((no_obstruction_Icc hq (hq.trans large).le).mp no)

/-- Two allowed distances cannot contain a strictly increasing triple. -/
theorem two_distances (hμ : 1 ≤ μ) (P : Input 1) {a b : ℝ}
    (within : P.onScales {a,b}) : P.linearCost hμ := by
  refine rigidity hμ ?_ P within
  rintro ⟨x, hx, y, hy, z, hz, t⟩
  have xy := t.ab.ne
  have yz := t.bc.ne
  have xz := (t.ab.trans t.bc).ne
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy hz
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;>
    rcases hz with rfl | rfl <;> contradiction

/-- It is enough that consecutive distinct positive distances be too
far apart to meet one another's deadlines. -/
theorem separated_scales (hμ : 1 ≤ μ) {S : Set ℝ}
    (sep : ∀ a ∈ S, ∀ b ∈ S, 0 < a → a < b → (μ*μ)*a < b)
    (P : Input 1) (within : P.onScales S) : P.linearCost hμ := by
  refine rigidity hμ ?_ P within
  rintro ⟨x, hx, y, hy, _, _, t⟩
  exact (sep x hx y hy t.pos t.ab).not_ge t.first

end ComponentCosts.Observations
