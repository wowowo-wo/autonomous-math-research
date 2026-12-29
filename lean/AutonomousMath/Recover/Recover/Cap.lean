import Recover.Game

/-! # Capping an adaptive trial

Allow at most `K` queries of a trial plan. A successful leaf may lead to
another plan of cost `C`. If the trial runs out of queries, a plan costing
`C + E` is available on the original domain. We charge the extra cost
separately for each input.
-/

namespace Recover.Plan

open Finset
variable {X : Type} {P : Goal X} {S T : Domain X} {b C E : Bill X}

theorem nonneg (h : Plan P S b) : ∀ d ∈ S, 0 ≤ b d := by
  induction h with
  | empty h => exact fun d hd => (h ⟨d, hd⟩).elim
  | done _ cost => exact cost
  | query _ _ _ ih =>
    intro d hd
    exact (ih d hd d (mem_ask hd)).trans (sub_le_self _ zero_le_one)
  | coin _ pos le _ _ avg l r =>
    intro d hd
    exact (add_nonneg (mul_nonneg pos (l d hd))
      (mul_nonneg (sub_nonneg.mpr le) (r d hd))).trans (avg d hd)
  | @uniform S b I s ne a _ avg ih =>
    intro d hd
    have hp : (0:ℝ) < s.card := Nat.cast_pos.mpr (card_pos.mpr ne)
    exact nonneg_of_mul_nonneg_right
      ((sum_nonneg (fun i hi => ih i hi d hd)).trans (avg d hd)) hp
  | mono _ le ih => exact fun d hd => (ih d hd).trans (le d hd)

/-- An exact plan can ignore any additional information on the input. -/
theorem restrict (h : Plan (fun T => T.Subsingleton) S b) (sub : T ⊆ S) :
    Plan (fun T => T.Subsingleton) T b := by
  induction h generalizing T with
  | empty h => exact .empty (fun ht => h (ht.mono sub))
  | done h cost =>
    exact .done (fun _ a _ c => h (sub a) (sub c)) (fun d hd => cost d (sub hd))
  | query x y _ ih =>
    exact .query x y (fun d hd => ih d (sub hd) (fun _ he => ⟨sub he.1, he.2⟩))
  | coin p pos le _ _ avg l r =>
    exact .coin p pos le (l sub) (r sub) (fun d hd => avg d (sub hd))
  | uniform s ne a _ avg ih =>
    exact .uniform s ne a (fun i hi => ih i hi sub) (fun d hd => avg d (sub hd))
  | mono _ le ih => exact .mono (ih sub) (fun d hd => le d (sub hd))

/-- With `r` queries left, at most `K - r` trial queries have already
been paid. Both affine upper bounds must hold after each random choice. -/
private noncomputable def charge (K r : ℕ) (C E b : ℝ) : ℝ :=
  min (r + C + E) (r + C + ((K:ℝ) - r + b) * (E / K))

private theorem charge_coin {K r : ℕ} {C E p a c b : ℝ}
    (hE : 0 ≤ E) (pos : 0 ≤ p) (le : p ≤ 1) (avg : p * a + (1-p) * c ≤ b) :
    p * charge K r C E a + (1-p) * charge K r C E c ≤ charge K r C E b := by
  have other := sub_nonneg.mpr le
  unfold charge
  apply le_min
  · apply (add_le_add (mul_le_mul_of_nonneg_left (min_le_left _ _) pos)
      (mul_le_mul_of_nonneg_left (min_le_left _ _) other)).trans
    exact le_of_eq (by ring)
  · apply (add_le_add (mul_le_mul_of_nonneg_left (min_le_right _ _) pos)
      (mul_le_mul_of_nonneg_left (min_le_right _ _) other)).trans
    linarith only [mul_le_mul_of_nonneg_right avg (show 0 ≤ E / K by positivity)]

private theorem charge_uniform {I : Type} {K r : ℕ} {C E b : ℝ}
    (s : Finset I) (a : I → ℝ) (hE : 0 ≤ E) (avg : ∑ i ∈ s, a i ≤ s.card * b) :
    ∑ i ∈ s, charge K r C E (a i) ≤ s.card * charge K r C E b := by
  unfold charge
  rw [mul_min_of_nonneg _ _ (Nat.cast_nonneg _)]
  apply le_min
  · calc
      _ ≤ ∑ _i ∈ s, (r + C + E) := sum_le_sum fun _ _ => min_le_left _ _
      _ = _ := by rw [sum_const, nsmul_eq_mul]
  · calc
      _ ≤ ∑ i ∈ s, (r + C + ((K:ℝ) - r + a i) * (E / K)) :=
        sum_le_sum fun _ _ => min_le_right _ _
      _ ≤ _ := by
        simp only [sum_add_distrib, ← sum_mul, sum_const, nsmul_eq_mul]
        linarith only [mul_le_mul_of_nonneg_right avg (show 0 ≤ E / K by positivity)]

private theorem cap_aux {K r : ℕ} (h : Plan P T b) (sub : T ⊆ S)
    (hK : 0 < K) (hr : r ≤ K) (hE : ∀ d ∈ S, 0 ≤ E d)
    (leaf : ∀ T, T ⊆ S → P T → Plan (fun T => T.Subsingleton) T C)
    (overrun : Plan (fun T => T.Subsingleton) S (fun d => C d + E d)) :
    Plan (fun T => T.Subsingleton) T (fun d => charge K r (C d) (E d) (b d)) := by
  induction h generalizing r with
  | empty h => exact .empty h
  | done h cost =>
    refine (leaf _ sub h).mono ?_
    intro d hd
    have he := hE d (sub hd)
    have hk : (r:ℝ) ≤ K := by exact_mod_cast hr
    have hs := add_nonneg (sub_nonneg.mpr hk) (cost d hd)
    apply le_min
    · linarith [Nat.cast_nonneg (α := ℝ) r]
    · linarith [Nat.cast_nonneg (α := ℝ) r,
        mul_nonneg hs (div_nonneg he (Nat.cast_nonneg (α := ℝ) K))]
  | @query T b x y go ih =>
    cases r with
    | zero =>
      refine (overrun.restrict sub).mono ?_
      intro d hd
      have hb : 0 ≤ b d := (Plan.query x y go).nonneg d hd
      have hp : (0:ℝ) < K := Nat.cast_pos.mpr hK
      have hs := mul_nonneg hb (div_nonneg (hE d (sub hd)) hp.le)
      simp only [charge, Nat.cast_zero, zero_add, sub_zero, add_mul,
        mul_div_cancel₀ _ hp.ne', le_min_iff]
      constructor
      · exact le_rfl
      · linarith only [hs]
    | succ t =>
      refine .query x y (fun d hd => .mono (ih d hd (ask_sub.trans sub)
        (r := t) (by omega)) ?_)
      intro e _
      simp only [charge, Nat.cast_succ, ← min_sub_sub_right]
      apply le_of_eq
      congr 1 <;> ring
  | coin p pos le _ _ avg l u =>
    refine .coin p pos le (l sub hr) (u sub hr) ?_
    exact fun d hd => charge_coin (hE d (sub hd)) pos le (avg d hd)
  | uniform s ne a _ avg ih =>
    refine .uniform s ne (fun i d => charge K r (C d) (E d) (a i d))
      (fun i hi => ih i hi sub hr) ?_
    exact fun d hd => charge_uniform s (fun i => a i d) (hE d (sub hd)) (avg d hd)
  | mono _ le ih =>
    refine (ih sub hr).mono ?_
    intro d hd
    apply min_le_min_left
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (add_le_add le_rfl (le d hd))
      (div_nonneg (hE d (sub hd)) (Nat.cast_nonneg _)))

/-- Run the trial for up to `K` queries. The expected surcharge on input
`d` is at most `E d` times the smaller of one and `b d / K`. -/
theorem cap {K : ℕ} (h : Plan P S b) (hK : 0 < K)
    (_hC : ∀ d ∈ S, 0 ≤ C d) (hE : ∀ d ∈ S, 0 ≤ E d)
    (leaf : ∀ T, T ⊆ S → P T → Plan (fun T => T.Subsingleton) T C)
    (overrun : Plan (fun T => T.Subsingleton) S (fun d => C d + E d)) :
    Plan (fun T => T.Subsingleton) S
      (fun d => (K:ℝ) + C d + min (E d) (b d * E d / K)) := by
  simpa only [charge, sub_self, zero_add, mul_div_assoc, min_add_add_left]
    using cap_aux h (Set.Subset.refl S) hK le_rfl hE leaf overrun

end Recover.Plan
