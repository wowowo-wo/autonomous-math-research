import IntervalLink.MassCount

/-!
# Selecting required pairs on a geometric grid

A binary cut witnesses that an edge is required on its span. In any
interval that still has a violated pair at a grid threshold, a shortest
span among violated pairs gives such a cut. Its first grid level already
contributes the edge.
-/

open Finset Real
namespace IntervalLink.Mass

variable {V : Type*} [LinearOrder V] {d : V → V → ℝ} {q s t : ℝ} {x y : V}

/-- A required pair admits a cut crossed by no other edge in its span. -/
def Required (d : V → V → ℝ) (t : ℝ) (x y : V) : Prop :=
  x < y ∧ d x y ≤ t ∧ ∃ c : V → Prop, ¬ (c x ↔ c y) ∧
    ∀ a ∈ span x y, ∀ b ∈ span x y, a < b → d a b ≤ t →
      a ≠ x ∨ b ≠ y → (c a ↔ c b)

theorem Required.lower (h : Required d t x y) (he : d x y ≤ s) (le : s ≤ t) :
    Required d s x y := by
  obtain ⟨xy, _, c, diff, cut⟩ := h
  exact ⟨xy, he, c, diff, fun a ha b hb ab e => cut a ha b hb ab (e.trans le)⟩

private theorem stable_of_lt (hd : Metric d) {I : Set V} {c : V → Prop}
    (h : ∀ a ∈ I, ∀ b ∈ I, a < b → d a b ≤ t → (c a ↔ c b)) : Stable d t I c := by
  intro a ha b hb e
  rcases lt_trichotomy a b with lt | eq | gt
  · exact h a ha b hb lt e
  · rw [eq]
  · exact (h b hb a ha gt ((hd.symm b a).le.trans e)).symm

variable [Fintype V]

noncomputable def retained (d : V → V → ℝ) (q t : ℝ) : Finset (V × V) := by
  classical
  exact univ.filter fun e => Required d t e.1 e.2 ∧ t < q * d e.1 e.2

theorem retained_sub (hd : Metric d) (h2 : q ≤ 2) (ht : 0 < t) :
    retained d q t ⊆ layer d t := by
  classical
  rintro ⟨x, y⟩ h
  obtain ⟨⟨xy, he, c, diff, cut⟩, len⟩ := (mem_filter.mp h).2
  have hb : t < 2 * d x y := len.trans_le (mul_le_mul_of_nonneg_right h2 (hd.nonneg x y))
  refine mem_layer xy he hb (paid_of_cut hd ht xy.ne he diff ?_ ?_ ?_)
  · apply stable_of_lt hd
    intro a ha b hb ab e
    exact cut a ha.1 b hb.1 ab e (Or.inr hb.2)
  · apply stable_of_lt hd
    intro a ha b hb ab e
    exact cut a (prior_other x y ha) b (prior_other x y hb) ab e (Or.inl ha.2)
  · apply stable_of_lt hd
    intro a ha b hb' ab e
    refine cut a ha b hb' ab (by linarith only [e, ht]) ?_
    by_cases ax : a = x
    · right
      intro by'
      rw [ax, by'] at e
      linarith only [e, ht, hb]
    · exact Or.inl ax

private def extent (x y : V) : Finset V :=
  univ.filter fun a => x ≤ a ∧ a ≤ y

private theorem shortens {a b : V} (xy : x < y) (ha : a ∈ span x y)
    (hb : b ∈ span x y) (proper : a ≠ x ∨ b ≠ y) :
    (extent a b).card < (extent x y).card := by
  rw [span_of_le xy.le] at ha hb
  have inc : extent a b ⊆ extent x y := by
    intro z hz
    obtain ⟨az, zb⟩ := (mem_filter.mp hz).2
    exact mem_filter.mpr ⟨mem_univ z, ha.1.trans az, zb.trans hb.2⟩
  refine card_lt_card ((ssubset_iff_of_subset inc).mpr ?_)
  rcases proper with ax | by'
  · exact ⟨x, mem_filter.mpr ⟨mem_univ x, le_rfl, xy.le⟩,
      fun h => ax (le_antisymm (mem_filter.mp h).2.1 ha.1)⟩
  · exact ⟨y, mem_filter.mpr ⟨mem_univ y, xy.le, le_rfl⟩,
      fun h => by' (le_antisymm hb.2 (mem_filter.mp h).2.2)⟩

private theorem required_witness (xy : x < y) (he : d x y ≤ t)
    {c : V → Prop} (diff : ¬ (c x ↔ c y)) :
    ∃ a ∈ Set.Icc x y, ∃ b ∈ Set.Icc x y, Required d t a b ∧ ¬ (c a ↔ c b) := by
  classical
  let pool : Finset (V × V) := univ.filter fun e =>
    e.1 ∈ Set.Icc x y ∧ e.2 ∈ Set.Icc x y ∧ e.1 < e.2 ∧
      d e.1 e.2 ≤ t ∧ ¬ (c e.1 ↔ c e.2)
  have start : (x, y) ∈ pool :=
    mem_filter.mpr ⟨mem_univ _, ⟨le_rfl, xy.le⟩, ⟨xy.le, le_rfl⟩, xy, he, diff⟩
  obtain ⟨⟨a, b⟩, mem, short⟩ := pool.exists_min_image
    (fun e => (extent e.1 e.2).card) ⟨_, start⟩
  obtain ⟨ha, hb, ab, edge, bad⟩ := (mem_filter.mp mem).2
  refine ⟨a, ha, b, hb, ⟨ab, edge, c, bad, ?_⟩, bad⟩
  intro i hi j hj ij e proper
  by_contra broken
  have inc : span a b ⊆ Set.Icc x y := by
    rw [span_of_le ab.le]
    exact Set.Icc_subset_Icc ha.1 hb.2
  have shorter : (i, j) ∈ pool :=
    mem_filter.mpr ⟨mem_univ _, inc hi, inc hj, ij, e, broken⟩
  exact (not_lt_of_ge (short _ shorter)) (shortens ab hi hj proper)

/-- Start the finite grid at a minimum positive distance. -/
theorem grid_range (hd : Metric d) (hq : 1 < q) (hn : 2 ≤ Fintype.card V) :
    ∃ s : ℝ, 0 < s ∧ ∃ J : ℕ, ∀ x y, x < y → s ≤ d x y ∧ d x y ≤ s * q^J := by
  let _ : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp hn
  obtain ⟨a, b, ne⟩ := exists_pair_ne V
  let P := (univ : Finset (V × V)).filter fun e => e.1 ≠ e.2
  have ex : P.Nonempty := ⟨(a, b), mem_filter.mpr ⟨mem_univ _, ne⟩⟩
  obtain ⟨l, hl, lower⟩ := P.exists_min_image (fun e => d e.1 e.2) ex
  obtain ⟨u, _, upper⟩ := P.exists_max_image (fun e => d e.1 e.2) ex
  have pos := hd.pos l.1 l.2 (mem_filter.mp hl).2
  obtain ⟨J, hJ⟩ := pow_unbounded_of_one_lt (d u.1 u.2 / d l.1 l.2) hq
  refine ⟨d l.1 l.2, pos, J, ?_⟩
  intro x y xy
  have p : (x, y) ∈ P := mem_filter.mpr ⟨mem_univ _, xy.ne⟩
  exact ⟨lower _ p, (upper _ p).trans ((div_lt_iff₀' pos).mp hJ).le⟩

private theorem first_level {r : ℝ} {J : ℕ} (hq : 1 < q) (pos : 0 < r)
    (base : s ≤ r) (top : r ≤ s * q^J) :
    ∃ i ≤ J, r ≤ s * q^i ∧ s * q^i < q * r := by
  have ex : ∃ i : ℕ, r ≤ s * q^i := ⟨J, top⟩
  refine ⟨Nat.find ex, Nat.find_min' ex top, Nat.find_spec ex, ?_⟩
  generalize h : Nat.find ex = i
  cases i with
  | zero =>
    rw [pow_zero, mul_one]
    exact base.trans_lt (lt_mul_of_one_lt_left pos hq)
  | succ j =>
    have prev : s * q^j < r := lt_of_not_ge (Nat.find_min ex (show j < Nat.find ex by omega))
    rw [pow_succ, ← mul_assoc, mul_comm q r]
    exact mul_lt_mul_of_pos_right prev (zero_lt_one.trans hq)

noncomputable def grid (d : V → V → ℝ) (s q : ℝ) (J : ℕ) : Finset (V × V) :=
  (range J).biUnion fun j => retained d q (s * q^j)

theorem grid_serves (hd : Metric d) (hq : 1 < q) (hs : 0 < s) {J : ℕ}
    (cover : ∀ x y, x < y → s ≤ d x y ∧ d x y ≤ s * q^J) :
    Serves d (grid d s q (J + 1)) q := by
  classical
  intro x y xy c hc
  by_contra diff
  obtain ⟨j, jJ, he, ht⟩ := first_level hq (hd.pos _ _ xy.ne) (cover x y xy).1 (cover x y xy).2
  obtain ⟨a, ha, b, hb, req, bad⟩ := required_witness xy he diff
  obtain ⟨i, ij, edge, band⟩ := first_level hq (hd.pos _ _ req.1.ne)
    (cover a b req.1).1 req.2.1
  have le := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hq.le ij) hs.le
  have placed : (a, b) ∈ grid d s q (J + 1) :=
    mem_biUnion.mpr ⟨i, mem_range.mpr (by omega),
      mem_filter.mpr ⟨mem_univ _, req.lower edge le, band⟩⟩
  exact bad (hc a b placed ha hb (req.2.1.trans ht.le))

end IntervalLink.Mass
