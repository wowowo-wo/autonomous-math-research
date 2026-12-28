import FlowPath

/-! Exact metric duality for simultaneous simple-path flows. -/
noncomputable section
namespace FlowLift
open Finset

variable {A V E : Type} [DecidableEq E] (G : Graph A V E)

abbrev Route := {p : (A × A) × Finset E //
  G.Path (G.label p.1.1) (G.label p.1.2) p.2}

variable [Fintype A] [Fintype E]
open scoped Classical in
noncomputable instance : Fintype (Route G) := Fintype.ofFinite _

open scoped Classical
/-- Demands have one coordinate for each ordered pair. For the usual
unordered convention put the entire demand on one chosen orientation.
The paths themselves traverse edges in either direction. -/
def routes (y : A → A → ℝ) : Prop :=
  ∃ f : Route G → ℝ, (∀ p, 0 ≤ f p) ∧
    (∀ a b, (∑ p, if p.val.1 = (a,b) then f p else 0) = y a b) ∧
    (∀ e, (∑ p, if e ∈ p.val.2 then f p else 0) ≤ G.cap e)

def weight (y : A → A → ℝ) (w : A × A → ℝ) := ∑ p : A × A, y p.1 p.2 * w p

def load (f : Route G → ℝ) (e : E) := ∑ p, if e ∈ p.val.2 then f p else 0

theorem weighted_load (f : Route G → ℝ) (l : E → ℝ) :
    (∑ p, f p * ∑ e ∈ p.val.2, l e) = ∑ e, load G f e * l e := by
  simp only [load, sum_mul, ite_mul, zero_mul]
  rw [sum_comm (s := (univ : Finset E))]
  simp [mul_sum]

theorem weighted_bill (f : Route G → ℝ) (y : A → A → ℝ)
    (h : ∀ a b, (∑ p, if p.val.1 = (a,b) then f p else 0) = y a b)
    (w : A × A → ℝ) :
    weight y w = ∑ p, f p * w p.val.1 := by
  unfold weight
  simp_rw [← h, sum_mul]
  rw [sum_comm]
  simp [ite_mul]

theorem passes_of_routes (y : A → A → ℝ) (h : routes G y) : passes G y := by
  obtain ⟨f, hf, hd, hc⟩ := h
  intro r
  let w : A × A → ℝ := fun p => r.d (G.label p.1) (G.label p.2)
  let l := fun e => r.d (G.src e) (G.dst e)
  have he : bill G y r = weight y w := by simp only [bill, weight, Fintype.sum_prod_type, w]
  rw [he, weighted_bill G f y hd]
  calc
    _ ≤ ∑ p, f p * ∑ e ∈ p.val.2, l e :=
      sum_le_sum fun p _ => mul_le_mul_of_nonneg_left (p.property.triangle r) (hf p)
    _ = _ := weighted_load G f l
    _ ≤ cost G r := sum_le_sum fun e _ => mul_le_mul_of_nonneg_right (hc e) (r.nn _ _)

abbrev Pot (A E : Type) := (E → ℝ) × (A × A → ℝ)

def columns : Pot A E →ₗ[ℝ] (E ⊕ Route G → ℝ) where
  toFun x := Sum.elim x.1 (fun p => (∑ e ∈ p.val.2, x.1 e) + x.2 p.val.1)
  map_add' x y := by
    ext j
    cases j <;> simp [sum_add_distrib]
    ring
  map_smul' c x := by
    ext j
    cases j <;> simp [mul_add, mul_sum]

def rhs (y : A → A → ℝ) : Pot A E →ₗ[ℝ] ℝ where
  toFun x := (∑ e, G.cap e * x.1 e) + weight y x.2
  map_add' x z := by
    simp [weight, mul_add, sum_add_distrib]
    ring
  map_smul' c x := by
    simp [weight, mul_add, mul_sum, mul_left_comm]

theorem positive_rhs (y : A → A → ℝ) (hy : ∀ a b, 0 ≤ y a b)
    (hr : passes G y) (x : Pot A E) (hx : ∀ j, 0 ≤ columns G x j) :
    0 ≤ rhs G y x := by
  let K := ∑ p, |x.2 p|
  obtain ⟨r, he, hd⟩ := G.shortest x.1 (fun e => hx (.inl e)) K
    (sum_nonneg fun _ _ => abs_nonneg _)
  have hl (p : A × A) : -x.2 p ≤ r.d (G.label p.1) (G.label p.2) := by
    rcases hd (G.label p.1) (G.label p.2) with h|⟨q,hq,h⟩
    · rw [h]
      exact (neg_le_abs _).trans (single_le_sum (f := fun p => |x.2 p|)
        (fun _ _ => abs_nonneg _) (mem_univ p))
    rw [h]
    have hh : 0 ≤ (∑ e ∈ q, x.1 e) + x.2 p := hx (.inr ⟨(p,q), hq⟩)
    linarith
  change 0 ≤ (∑ e, G.cap e * x.1 e) + weight y x.2
  rw [← neg_le_iff_add_nonneg, weight, ← sum_neg_distrib]
  calc
    _ ≤ ∑ p : A × A, y p.1 p.2 * r.d (G.label p.1) (G.label p.2) := by
      refine sum_le_sum fun p _ => ?_
      rw [← mul_neg]
      exact mul_le_mul_of_nonneg_left (hl p) (hy _ _)
    _ = bill G y r := Fintype.sum_prod_type _
    _ ≤ cost G r := hr r
    _ ≤ _ := sum_le_sum fun e _ => mul_le_mul_of_nonneg_left (he e) (G.nn e)

theorem routes_of_passes (y : A → A → ℝ) (hy : ∀ a b, 0 ≤ y a b)
    (hr : passes G y) : routes G y := by
  have hs : ∃ x, ∀ j, 1 ≤ columns G x j := by
    refine ⟨(fun _ => 1, fun _ => 1), ?_⟩
    rintro (e|p)
    · exact le_rfl
    change (1 : ℝ) ≤ (∑ _e ∈ p.val.2, (1 : ℝ)) + 1
    simp
  obtain ⟨p, hp, he⟩ := positive_representation (columns G) (rhs G y) hs
    (positive_rhs G y hy hr)
  refine ⟨fun q => p (.inr q), fun q => hp _, ?_, ?_⟩
  · intro a b
    have h := he (0, fun z => if z = (a,b) then 1 else 0)
    simpa [Fintype.sum_sum_type, columns, rhs, weight, mul_ite] using h
  · intro e
    have h := he ((fun i => if i = e then 1 else 0), 0)
    have h' : p (.inl e) + (∑ q : Route G, if e ∈ q.val.2 then p (.inr q) else 0) =
        G.cap e := by
      simpa [Fintype.sum_sum_type, columns, rhs, weight, mul_ite] using h
    rw [← h']
    exact le_add_of_nonneg_left (hp (.inl e))

theorem routes_iff (y : A → A → ℝ) (hy : ∀ a b, 0 ≤ y a b) :
    routes G y ↔ passes G y :=
  ⟨passes_of_routes G y, routes_of_passes G y hy⟩

#print axioms routes_iff
end FlowLift
