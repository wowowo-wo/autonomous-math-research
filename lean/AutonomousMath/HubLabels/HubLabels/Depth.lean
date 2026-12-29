import HubLabels.Region
import HubLabels.Weights

/-!
# From weighted row costs to weighted treedepth

The maximum row cost is minimized over injective ranks. The optimum is attained
because a maximum row cost is always the price of a vertex set. Applying
multiplicative weights and rounding the resulting list of ranks gives a bound
on every row of one order.
-/

namespace HubLabels

open Finset

/-- An elimination order represented by distinct natural number ranks. -/
abbrev Rank (V : Type*) := {r : V → ℕ // Function.Injective r}

variable {V : Type*} [Fintype V]

/-- Cost of the canonical row at `x` for the order `r`. -/
noncomputable def score (G : SimpleGraph V) (c : V → ℝ) (r : Rank V) (x : V) : ℝ :=
  price c (hubs G univ r.val x)

/-- Some order has all scores at most `D`, and every order has a score at
least `D`. Thus `D` is the minimum possible maximum score. -/
def IsOptimum (G : SimpleGraph V) (c : V → ℝ) (D : ℝ) : Prop :=
  (∃ r : Rank V, ∀ x, score G c r x ≤ D) ∧ ∀ r : Rank V, ∃ x, D ≤ score G c r x

/-- For every positive row weighting, one order approximates the weighted
sum of scores of every competing order. -/
def ApproxMean (G : SimpleGraph V) (c : V → ℝ) (α : ℝ) : Prop :=
  ∀ w : V → ℝ, (∀ x, 0 < w x) → ∃ r : Rank V, ∀ s : Rank V,
    (∑ x, w x * score G c r x) ≤ α * ∑ x, w x * score G c s x

/-- Each vertex belongs to its own canonical row. -/
theorem price_le_score (G : SimpleGraph V) (c : V → ℝ) (hc : ∀ x, 0 < c x)
    (r : Rank V) (x : V) : c x ≤ score G c r x := by
  have hx : x ∈ hubs G univ r.val x :=
    hubs_mem.mpr ⟨mem_univ _, .start (mem_filter.mpr ⟨mem_univ _, le_rfl⟩)⟩
  exact single_le_sum (fun y _ => (hc y).le) hx

variable [Nonempty V]

/-- The optimum exists even though the numerical ranks have no upper bound. -/
theorem exists_optimum (G : SimpleGraph V) (c : V → ℝ) : ∃ D, IsOptimum G c D := by
  classical
  let feasible := (univ : Finset V).powerset.filter fun S =>
    ∃ r : Rank V, ∀ x, score G c r x ≤ price c S
  have hmem (S : Finset V) : S ∈ feasible ↔ ∃ r : Rank V, ∀ x, score G c r x ≤ price c S := by
    simp [feasible]
  have hmax (r : Rank V) : ∃ x, hubs G univ r.val x ∈ feasible := by
    obtain ⟨x, _, hx⟩ := exists_max_image univ (score G c r) univ_nonempty
    exact ⟨x, (hmem _).mpr ⟨r, fun y => hx y (mem_univ _)⟩⟩
  let first : Rank V :=
    ⟨fun x => (Fintype.equivFin V x).val, Fin.val_injective.comp (Fintype.equivFin V).injective⟩
  obtain ⟨x, hx⟩ := hmax first
  obtain ⟨S, hS, hmin⟩ := exists_min_image feasible (price c) ⟨_, hx⟩
  refine ⟨price c S, (hmem S).mp hS, fun r => ?_⟩
  obtain ⟨y, hy⟩ := hmax r
  exact ⟨y, hmin _ hy⟩

/-- One weighted-sum oracle response at a particular weight vector. -/
def Answer (G : SimpleGraph V) (c : V → ℝ) (α : ℝ) (w : V → ℝ) (r : Rank V) : Prop :=
  ∀ s : Rank V, (∑ x, w x * score G c r x) ≤ α * ∑ x, w x * score G c s x

/-- One query per step, with row costs normalized by the total vertex price. -/
def Transcript (G : SimpleGraph V) (c : V → ℝ) (α : ℝ)
    (p : Fin (Fintype.card V * Fintype.card V) → Rank V) (w : V → ℝ) : Prop :=
  Replies (fun r x => score G c r x / price c univ) (Answer G c α) _ p w

omit [Nonempty V] in
theorem transcript_exists (G : SimpleGraph V) (c : V → ℝ) (α : ℝ)
    (hc : ∀ x, 0 < c x) (hmean : ApproxMean G c α) : ∃ p w, Transcript G c α p w := by
  have nonneg (r : Rank V) (x : V) : 0 ≤ score G c r x / price c univ :=
    div_nonneg ((hc x).le.trans (price_le_score G c hc r x))
      (sum_nonneg fun y _ => (hc y).le)
  obtain ⟨p,w,h,_⟩ := run_replies _ (Answer G c α) nonneg hmean
    (Fintype.card V * Fintype.card V)
  exact ⟨p,w,h⟩

/-- The distribution on the actual replies has a simultaneous guarantee. -/
theorem reply_average (G : SimpleGraph V) (c : V → ℝ) (α D : ℝ)
    (hc : ∀ x, 0 < c x) (hα : 1 ≤ α) (hopt : IsOptimum G c D)
    {p : Fin (Fintype.card V * Fintype.card V) → Rank V} {z : V → ℝ}
    (run : Transcript G c α p z) (x : V) :
    ∑ j, score G c (p j) x ≤ (Fintype.card V : ℝ)^2 * (2 * (α + 1) * D) := by
  obtain ⟨s, hs⟩ := hopt.1
  -- Every price is bounded by the optimum. Thus the total price bounds
  -- each row and is at most n times the optimum.
  have hvertex (x : V) : c x ≤ D := (price_le_score G c hc s x).trans (hs x)
  obtain ⟨x₀⟩ := ‹Nonempty V›
  have hD : 0 < D := (hc x₀).trans_le (hvertex x₀)
  let C := price c univ
  have hC : 0 < C := sum_pos (fun x _ => hc x) univ_nonempty
  have hCn : C ≤ (Fintype.card V : ℝ) * D := by
    simpa only [C, price, card_univ, nsmul_eq_mul] using
      sum_le_card_nsmul univ c D (fun x _ => hvertex x)
  have ha (r : Rank V) (x : V) : 0 ≤ score G c r x ∧ score G c r x ≤ C :=
    ⟨(hc x).le.trans (price_le_score G c hc r x),
      sum_le_sum_of_subset_of_nonneg (hubs_sub G univ r.val x) (fun y _ _ => (hc y).le)⟩
  -- Compare the weighted sum against an order attaining the optimum.
  have choose (w : V → ℝ) (hw : ∀ x, 0 < w x) (r : Rank V) (hr : Answer G c α w r) :
      ∑ x, w x * score G c r x ≤ α * D * ∑ x, w x := by
    apply (hr s).trans
    calc
      _ ≤ α * ∑ x, w x * D :=
        mul_le_mul_of_nonneg_left (sum_le_sum fun x _ =>
          mul_le_mul_of_nonneg_left (hs x) (hw x).le) (zero_le_one.trans hα)
      _ = α * D * ∑ x, w x := by rw [← sum_mul]; ring
  exact reply_bound (score G c) (le_refl _) hα hD hC hCn ha choose run x

/-- Every pointwise rounding of the actual replies achieves the stated guarantee. -/
theorem transcript_transfer (G : SimpleGraph V) (c : V → ℝ) (α D : ℝ)
    (hc : ∀ x, 0 < c x) (hα : 1 ≤ α) (hopt : IsOptimum G c D)
    {p : Fin (Fintype.card V * Fintype.card V) → Rank V} {z : V → ℝ}
    (run : Transcript G c α p z) (r : Rank V)
    (rounded : ∀ x, score G c r x ≤
      200 * ∑ i, ((Fintype.card V : ℝ)^2)⁻¹ * score G c (p i) x) (x : V) :
    score G c r x ≤ 400 * (α + 1) * D := by
  have hn : 0 < (Fintype.card V : ℝ)^2 := pow_pos (Nat.cast_pos.mpr Fintype.card_pos) _
  apply (rounded x).trans
  rw [← mul_sum]
  have b := (inv_mul_le_iff₀ hn).mpr (reply_average G c α D hc hα hopt run x)
  exact (mul_le_mul_of_nonneg_left b (by norm_num : (0 : ℝ) ≤ 200)).trans_eq (by ring)

end HubLabels
