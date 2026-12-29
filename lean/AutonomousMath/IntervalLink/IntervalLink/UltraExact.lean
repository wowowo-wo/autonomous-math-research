import IntervalLink.Obstruction
import Mathlib.Data.Fintype.Prod

/-! # Exact preservation and forced pairs on ordered labels -/

namespace IntervalLink
open Finset

section
variable {V : Type*} [LinearOrder V] {d : V → V → ℝ} {q : ℝ} {x y : V}

/-- If no interior point is close enough to x, its only possible
neighbor in the interval is the other endpoint. -/
theorem forced_of_interior (hd : Metric d) (h : x < y)
    (far : ∀ z, x < z → z < y → q * d x y < d x z) : Forced d q x y := by
  refine ⟨h, fun E he => ?_⟩
  by_contra no
  have cut : ConstantOn d E x y (q * d x y) (fun z => x = z) := by
    intro a b hab ha hb near
    constructor
    · rintro rfl
      rcases hb.1.eq_or_lt with eq|lt
      · exact eq
      rcases hb.2.eq_or_lt with rfl|lt'
      · exact (no (.inl hab)).elim
      exact ((far b lt lt').not_ge near).elim
    · rintro rfl
      rcases ha.1.eq_or_lt with eq|lt
      · exact eq
      rcases ha.2.eq_or_lt with rfl|lt'
      · exact (no (.inr hab)).elim
      rw [hd.symm] at near
      exact ((far a lt lt').not_ge near).elim
  exact h.ne ((he x y h _ cut).mp rfl)

/-- Sort endpoints to count unordered pairs without double counting. -/
def orderedEdges (E : Finset (V × V)) :=
  E.image (fun e => (min e.1 e.2, max e.1 e.2))

theorem card_orderedEdges_le (E : Finset (V × V)) :
    (orderedEdges E).card ≤ E.card := card_image_le

theorem Forced.mem_hits {E : Finset (V × V)} (f : Forced d q x y) (he : Hits d E q) :
    (x,y) ∈ orderedEdges E := by
  rcases he x y f with h|h
  · exact mem_image.mpr ⟨(x,y), h, Prod.ext (min_eq_left f.1.le) (max_eq_right f.1.le)⟩
  exact mem_image.mpr ⟨(y,x), h, Prod.ext (min_eq_right f.1.le) (max_eq_left f.1.le)⟩

variable [Fintype V]

private def increasing (V : Type*) [LinearOrder V] [Fintype V] :=
  (univ : Finset (V × V)).filter (fun p => p.1 < p.2)

private theorem count_increasing (V : Type*) [LinearOrder V] [Fintype V] :
    Fintype.card V * (Fintype.card V - 1) = 2 * (increasing V).card := by
  rw [increasing, Fintype.card_product_filter_lt]
  generalize Fintype.card V = n
  cases n with
  | zero => simp
  | succ n =>
    rw [Nat.mul_comm 2]
    simpa using Nat.add_one_mul_choose_eq n 1

/-- One copy of each unordered pair suffices for exact preservation. -/
theorem complete (d : V → V → ℝ) :
    ∃ E : Finset (V × V), Serves d E 1 ∧
      Fintype.card V * (Fintype.card V - 1) = 2 * E.card := by
  refine ⟨increasing V, ?_, count_increasing V⟩
  intro x y h c same
  exact same x y (mem_filter.mpr ⟨mem_univ _,h⟩) ⟨le_rfl,h.le⟩ ⟨h.le,le_rfl⟩ (by simp)

end

variable {n : ℕ}

/-- All off-diagonal lengths are strictly between one and two and
decrease strictly as the index gap grows. -/
noncomputable def spanMetric (x y : Fin n) : ℝ :=
  if x = y then 0 else 2 - |(x.val : ℝ) - y.val| / ((n : ℝ) + 1)

private theorem span_bounds {x y : Fin n} (h : x ≠ y) :
    1 < spanMetric x y ∧ spanMetric x y < 2 := by
  have xv : (x.val : ℝ) < n := Nat.cast_lt.mpr x.isLt
  have yv : (y.val : ℝ) < n := Nat.cast_lt.mpr y.isLt
  have nv : (0 : ℝ) < n + 1 := by positivity
  have bound : |(x.val : ℝ) - y.val| < (n : ℝ) + 1 := by
    apply abs_lt.mpr
    constructor <;> linarith [Nat.cast_nonneg (α := ℝ) x.val, Nat.cast_nonneg (α := ℝ) y.val]
  have diff : (x.val : ℝ) ≠ y.val := by exact_mod_cast Fin.val_ne_iff.mpr h
  rw [spanMetric, ite_eq_right h]
  exact ⟨by linarith [(div_lt_one nv).mpr bound],
    sub_lt_self _ (div_pos (abs_pos.mpr (sub_ne_zero.mpr diff)) nv)⟩

theorem span_metric (n : ℕ) : Metric (spanMetric (n := n)) := by
  have nn (x y : Fin n) : 0 ≤ spanMetric x y := by
    by_cases h : x = y
    · simp [spanMetric, h]
    exact (zero_le_one.trans (span_bounds h).1.le)
  refine ⟨nn, by simp [spanMetric], fun x y h => zero_lt_one.trans (span_bounds h).1,
    ?_, ?_⟩
  · intro x y
    simp only [spanMetric, abs_sub_comm (x.val : ℝ) y.val, eq_comm (a := x) (b := y)]
  intro x y z
  by_cases xy : x = y
  · simp [xy, spanMetric]
  by_cases yz : y = z
  · simp [yz, spanMetric]
  by_cases xz : x = z
  · exact (show spanMetric x z = 0 by simp [spanMetric, xz]).le.trans
      (add_nonneg (nn _ _) (nn _ _))
  linarith [(span_bounds xz).2, (span_bounds xy).1, (span_bounds yz).1]

theorem span_forced {x y : Fin n} (h : x < y) : Forced spanMetric 1 x y := by
  apply forced_of_interior (span_metric n) h
  intro z hxz hzy
  have a : (x.val : ℝ) < z.val := Nat.cast_lt.mpr hxz
  have b : (z.val : ℝ) < y.val := Nat.cast_lt.mpr hzy
  rw [one_mul, spanMetric, ite_eq_right h.ne, spanMetric, ite_eq_right hxz.ne]
  apply sub_lt_sub_left
  apply div_lt_div_of_pos_right _ (by positivity)
  rw [abs_of_neg (sub_neg.mpr a), abs_of_neg (sub_neg.mpr (a.trans b))]
  linarith

/-- In the worst case exact preservation requires every unordered pair. -/
theorem hits_exact (n : ℕ) :
    ∃ d : Fin n → Fin n → ℝ, Metric d ∧
      ∀ E, Hits d E 1 → n * (n-1) ≤ 2 * E.card := by
  refine ⟨spanMetric, span_metric n, fun E he => ?_⟩
  have sub : increasing (Fin n) ⊆ orderedEdges E := by
    rintro ⟨x,y⟩ h
    exact (span_forced (mem_filter.mp h).2).mem_hits he
  have hc := count_increasing (Fin n)
  rw [Fintype.card_fin] at hc
  rw [hc]
  exact Nat.mul_le_mul_left _ ((card_le_card sub).trans (card_orderedEdges_le E))

theorem exact_upper (n : ℕ) (d : Fin n → Fin n → ℝ) :
    ∃ E, Serves d E 1 ∧ n * (n-1) = 2 * E.card := by
  simpa using complete d

end IntervalLink
