import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Multiplicative weights for simultaneous row bounds

A weighted mean bound for each choice of positive row weights yields a uniform
distribution on a list of orders. Repetitions of an order count separately.
-/

namespace HubLabels

open Finset

variable {V P : Type*} [Fintype V] [Nonempty V]

/-- For a normalized cost in the unit interval, its update increases the
logarithm of the row weight by at least half the cost. -/
private lemma cost_le_log_update {u : ℝ} (hu : 0 ≤ u) (hu' : u ≤ 1) :
    u ≤ 2 * Real.log (1 + u) := by
  have h : u / 2 ≤ 2 * u / (u + 2) := by
    rw [le_div_iff₀ (by positivity : 0 < u + 2)]
    nlinarith [mul_le_mul_of_nonneg_left hu' hu]
  linarith [h.trans (Real.le_log_one_add_of_nonneg hu)]

/-- A transcript stores the replies in reverse time order. At each
step the next reply is tested against the current target weights. -/
inductive Replies (u : P → V → ℝ) (Good : (V → ℝ) → P → Prop) :
    (t : ℕ) → (Fin t → P) → (V → ℝ) → Prop
  | start : Replies u Good 0 Fin.elim0 (fun _ => 1)
  | step {t : ℕ} {p : Fin t → P} {w : V → ℝ} {q : P}
      (past : Replies u Good t p w) (answer : Good w q) :
      Replies u Good (t+1) (Fin.cons q p) (fun x => w x * (1 + u q x))

omit [Fintype V] [Nonempty V] in
theorem run_replies (u : P → V → ℝ) (Good : (V → ℝ) → P → Prop)
    (hu : ∀ p x, 0 ≤ u p x)
    (choose : ∀ w : V → ℝ, (∀ x, 0 < w x) → ∃ p : P, Good w p) (t : ℕ) :
    ∃ p w, Replies u Good t p w ∧ ∀ x, 0 < w x := by
  induction t with
  | zero => exact ⟨_,_,.start,fun _ => zero_lt_one⟩
  | succ t ih =>
    obtain ⟨p,w,run,hw⟩ := ih
    obtain ⟨q,hq⟩ := choose w hw
    exact ⟨_,_,run.step hq,fun x => mul_pos (hw x) (add_pos_of_pos_of_nonneg zero_lt_one (hu q x))⟩

/-- Track the logarithms of the total weight and each row weight. -/
private lemma weights_invariant (u : P → V → ℝ) {B : ℝ} (hB : 0 ≤ B)
    (hu : ∀ p x, 0 ≤ u p x ∧ u p x ≤ 1) {Good : (V → ℝ) → P → Prop}
    (choose : ∀ w : V → ℝ, (∀ x, 0 < w x) → ∀ p, Good w p →
      ∑ x, w x * u p x ≤ B * ∑ x, w x) {t : ℕ} {p : Fin t → P} {w : V → ℝ}
    (run : Replies u Good t p w) :
    (∀ x, 0 < w x) ∧
      Real.log (∑ x, w x) ≤ Real.log (Fintype.card V) + t * B ∧
      ∀ x, ∑ j, u (p j) x ≤ 2 * Real.log (w x) := by
  induction run with
  | start => simp
  | @step t p w q _ answer ih =>
    obtain ⟨hw, htotal, hrow⟩ := ih
    have hq := choose w hw q answer
    have hf (x) : 0 < 1 + u q x := add_pos_of_pos_of_nonneg zero_lt_one (hu q x).1
    have hw' (x) : 0 < w x * (1 + u q x) := mul_pos (hw x) (hf x)
    refine ⟨hw', ?_, ?_⟩
    · have hs : 0 < ∑ x, w x := sum_pos (fun x _ => hw x) univ_nonempty
      have hs' : 0 < ∑ x, w x * (1 + u q x) :=
        sum_pos (fun x _ => hw' x) univ_nonempty
      have hfac : 0 < 1 + B := add_pos_of_pos_of_nonneg zero_lt_one hB
      calc
        Real.log (∑ x, w x * (1 + u q x))
            ≤ Real.log ((1 + B) * ∑ x, w x) := by
              apply Real.log_le_log hs'
              simp only [mul_add, mul_one, sum_add_distrib, add_mul, one_mul]
              exact add_le_add_right hq _
        _ = Real.log (1 + B) + Real.log (∑ x, w x) :=
              Real.log_mul hfac.ne' hs.ne'
        _ ≤ Real.log (Fintype.card V) + ↑(t + 1) * B := by
              rw [Nat.cast_succ]
              linarith [Real.log_le_sub_one_of_pos hfac]
    · intro x
      rw [Fin.sum_univ_succ, Real.log_mul (hw x).ne' (hf x).ne']
      simp only [Fin.cons_zero, Fin.cons_succ]
      linarith [hrow x, cost_le_log_update (hu q x).1 (hu q x).2]

/-- Every successful transcript obeys the simultaneous row bound.
Neither the optimum nor the approximation factor is used in the update. -/
theorem reply_bound (a : P → V → ℝ)
    {N : ℕ} (hN : Fintype.card V ≤ N)
    {α D C : ℝ} (hα : 1 ≤ α) (hD : 0 < D) (hC : 0 < C)
    (hCn : C ≤ (N : ℝ) * D) (ha : ∀ p x, 0 ≤ a p x ∧ a p x ≤ C)
    {Good : (V → ℝ) → P → Prop}
    (choose : ∀ w : V → ℝ, (∀ x, 0 < w x) → ∀ p, Good w p →
      ∑ x, w x * a p x ≤ α * D * ∑ x, w x)
    {p : Fin (N*N) → P} {w : V → ℝ}
    (run : Replies (fun q x => a q x / C) Good (N*N) p w) :
    ∀ x, ∑ j, a (p j) x ≤ (N : ℝ)^2 * (2 * (α + 1) * D) := by
  have hB : 0 ≤ α * D / C :=
    div_nonneg (mul_nonneg (zero_le_one.trans hα) hD.le) hC.le
  have hu (p : P) (x : V) : 0 ≤ a p x / C ∧ a p x / C ≤ 1 :=
    ⟨div_nonneg (ha p x).1 hC.le, (div_le_one hC).2 (ha p x).2⟩
  have hchoose (z : V → ℝ) (hz : ∀ x, 0 < z x) (q : P) (ok : Good z q) :
      ∑ x, z x * (a q x / C) ≤ α * D / C * ∑ x, z x := by
    simp only [← mul_div_assoc, ← sum_div, div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (choose z hz q ok) hC.le
  obtain ⟨hw, htotal, hrow⟩ :=
    weights_invariant (fun q x => a q x / C) hB hu hchoose run
  intro x
  have hsingle : w x ≤ ∑ y, w y := single_le_sum (fun y _ => (hw y).le) (mem_univ x)
  have hlog : Real.log (Fintype.card V) ≤ (N : ℝ) :=
    (Real.log_le_self (Nat.cast_nonneg _)).trans (Nat.cast_le.mpr hN)
  rw [Nat.cast_mul] at htotal
  have hsum : (∑ j, a (p j) x) / C ≤
      2 * ((N : ℝ) + (N : ℝ) * N * (α * D / C)) := by
    rw [sum_div]
    exact (hrow x).trans (mul_le_mul_of_nonneg_left
      (((Real.log_le_log (hw x) hsingle).trans htotal).trans (add_le_add_left hlog _))
      (by norm_num))
  calc
    ∑ j, a (p j) x ≤ 2 * ((N : ℝ) + (N : ℝ) * N * (α * D / C)) * C :=
      (div_le_iff₀ hC).mp hsum
    _ = 2 * ((N : ℝ) * C + (N : ℝ) * N * (α * D)) := by
      rw [mul_assoc, add_mul, mul_assoc _ (α * D / C), div_mul_cancel₀ _ hC.ne']
    _ ≤ 2 * ((N : ℝ) * (N * D) + (N : ℝ) * N * (α * D)) := by
      exact mul_le_mul_of_nonneg_left
        (add_le_add_left (mul_le_mul_of_nonneg_left hCn (Nat.cast_nonneg _)) _) (by norm_num)
    _ = (N : ℝ)^2 * (2 * (α + 1) * D) := by ring

end HubLabels
