import IntervalLink.CutStep

/-! # A linear number of edges for all pairs across one cut -/

namespace IntervalLink.Cut

open Finset OrderDual

variable {V : Type*} [LinearOrder V] {d : V → V → ℝ}
  {A B S : Finset V} {z r : ℝ}

private theorem range_cover (hd : Metric d) (hab : ∀ x ∈ A, ∀ y ∈ B, x < y) (hz : 0 < z) :
    ∃ r : ℝ, 0 < r ∧ ∃ n : ℕ, ∀ x ∈ A, ∀ y ∈ B, r < d x y ∧ d x y ≤ grid r z n := by
  let D := insert (1 : ℝ) ((A ×ˢ B).image (fun p => d p.1 p.2))
  have hD : D.Nonempty := ⟨1, mem_insert_self _ _⟩
  have hpos (t : ℝ) (ht : t ∈ D) : 0 < t := by
    rcases mem_insert.mp ht with rfl | ht
    · norm_num
    obtain ⟨⟨x, y⟩, hxy, rfl⟩ := mem_image.mp ht
    obtain ⟨hx, hy⟩ := mem_product.mp hxy
    exact hd.pos x y (hab x hx y hy).ne
  let r := D.min' hD / 2
  have hr : 0 < r := div_pos (hpos _ (min'_mem D hD)) (by norm_num)
  have hpow := ceil_pow (div_pos (hpos _ (max'_mem D hD)) hr) (show 1 < 1 + z by linarith)
  refine ⟨r, hr, ⌈Real.log (D.max' hD / r) / Real.log (1 + z)⌉₊, ?_⟩
  intro x hx y hy
  have hmem : d x y ∈ D := mem_insert_of_mem
    (mem_image.mpr ⟨(x, y), mem_product.mpr ⟨hx, hy⟩, rfl⟩)
  constructor
  · unfold r
    linarith [min'_le D _ hmem, hpos _ hmem]
  · apply (le_max' D _ hmem).trans
    rw [grid, mul_comm]
    exact (div_le_iff₀ hr).mp hpow

private theorem cover_grid (hd : Metric d) (hA : A ⊆ S) (hB : B ⊆ S)
    (hab : ∀ x ∈ A, ∀ y ∈ B, x < y)
    (hz : 0 < z) (hz' : z ≤ 1 / 2) (hr : 0 < r)
    (hsmall : ∀ x ∈ A, ∀ y ∈ B, r < d x y) (n : ℕ) :
    ∃ E : Finset (V × V), E.card ≤ S.card + 6 *
      ∑ i ∈ range n, budget d S z (grid r z (i + 1)) ∧
      Cross d A B E (2 + 8 * z) (grid r z n) := by
  obtain ⟨L, hL, hl⟩ := nearest d A toDual
  obtain ⟨R, hR, hrg⟩ := nearest d B id
  have hdis : Disjoint A B := disjoint_left.mpr
    (fun x hx hy => (hab x hx x hy).false)
  have hsize := card_le_card (union_subset hA hB)
  rw [card_union_of_disjoint hdis] at hsize
  suffices ∀ m : ℕ, ∃ E : Finset (V × V), L ⊆ E ∧ R ⊆ E ∧
      E.card ≤ S.card + 6 * ∑ i ∈ range m, budget d S z (grid r z (i + 1)) ∧
      Cross d A B E (2 + 8 * z) (grid r z m) by
    obtain ⟨E, _, _, hcard, he⟩ := this n
    exact ⟨E, hcard, he⟩
  intro m
  induction m with
  | zero =>
    refine ⟨L ∪ R, subset_union_left, subset_union_right, ?_, ?_⟩
    · exact (card_union_le L R).trans ((Nat.add_le_add hL hR).trans
        (hsize.trans (Nat.le_add_right _ _)))
    · intro x hx y hy hxy
      simp only [grid, pow_zero, mul_one] at hxy
      exact ((hsmall x hx y hy).not_ge hxy).elim
  | succ m ih =>
    obtain ⟨E, hle, hre, hcount, he⟩ := ih
    obtain ⟨D, hD, hcard, hserve⟩ := advance hd hA hB hab hl hrg hle hre he
      (grid_pos hr hz m) hz hz' (grid_succ r z m)
    refine ⟨D, hle.trans hD, hre.trans hD, ?_, hserve⟩
    rw [sum_range_succ, Nat.mul_add]
    omega

/-- All crossing pairs use a common set of edges. The count does not depend
on the ratio of the largest distance to the smallest one. -/
theorem across (hd : Metric d) (hA : A ⊆ S) (hB : B ⊆ S)
    (hab : ∀ x ∈ A, ∀ y ∈ B, x < y) (hz : 0 < z) (hz' : z ≤ 1 / 2) :
    ∃ E : Finset (V × V), E.card ≤ (1 + 6 * window z) * S.card ∧
      ∀ x ∈ A, ∀ y ∈ B, ∀ c,
        ConstantOn d E x y ((2 + 8 * z) * d x y) c → (c x ↔ c y) := by
  obtain ⟨r, hr, n, hrange⟩ := range_cover hd hab hz
  obtain ⟨E, hc, he⟩ := cover_grid hd hA hB hab hz hz' hr
    (fun x hx y hy => (hrange x hx y hy).1) n
  refine ⟨E, hc.trans ?_, fun x hx y hy => he x hx y hy (hrange x hx y hy).2⟩
  rw [Nat.add_mul, one_mul, Nat.mul_assoc]
  exact Nat.add_le_add_left (Nat.mul_le_mul_left 6 (sum_budget d S hr hz (by linarith) n)) _

end IntervalLink.Cut
