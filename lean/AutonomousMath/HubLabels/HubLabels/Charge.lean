import HubLabels.Potential
import HubLabels.Forest
import HubLabels.Search

/-! A recursive separator certificate implies an oracle reply at the
actual query weights. Thus the transfer can use these certificates. -/
namespace HubLabels
open Finset
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  {c w : V → ℝ} {r : Rank V} {N : Finset V} {f : ℝ}

theorem Dissection.pay (h : Dissection G c w f r N) (hc : ∀ x, 0 < c x)
    (hw : ∀ x, 0 < w x) (hf : 0 ≤ f) (s : Rank V) :
    totalCost G c w r N ≤ f * potential c w (demand G w s) N := by
  induction h with
  | empty => simp [totalCost,potential]
  | @split N A B S split big ratio _ _ ia ib =>
    by_cases he : N = ∅
    · simp [he,totalCost,potential]
    have hm : 0 < price w N := sum_pos (fun x _ => hw x) (nonempty_iff_ne_empty.mpr he)
    let d := demand G w s
    have hd : ∀ v, 0 ≤ d v := fun v => price_nonneg hw _
    let Y := heavy d w N
    have cheap : price w N * price c S ≤ f * (price w N - price w A) * price c Y := by
      have ha := price_mono hw (subset_union_left.trans (split.inside.2.trans sdiff_subset))
      have pos := mul_nonneg hf (sub_nonneg.mpr ha)
      apply le_of_mul_le_mul_left _ hm
      calc
        _ = price w N ^ 2 * price c S := by ring
        _ ≤ _ := ratio Y (filter_subset _ _) (demand_balance G w hw s N)
        _ ≤ f * (price w N - price w A) * price w N * price c Y :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (sub_le_self _ (price_nonneg hw B)) pos)
            (price_nonneg hc Y)
        _ = _ := by ring
    have save := mul_le_mul_of_nonneg_left (split.save hc hw hd big) hf
    unfold Y d at *
    linarith only [split.total hc hw,cheap,save,ia,ib]

theorem Dissection.answer (h : Dissection G c w f r univ) (hc : ∀ x, 0 < c x)
    (hw : ∀ x, 0 < w x) (hf : 0 ≤ f) : Answer G c (2*f) w r := by
  intro s
  have le : potential c w (demand G w s) univ ≤ 2 * ∑ x,w x * score G c s x := by
    rw [← total_demand, mul_sum]
    apply sum_le_sum
    intro v _
    exact (mul_le_mul_of_nonneg_left (min_le_right _ _) (hc v).le).trans_eq (by ring)
  exact (h.pay hc hw hf s).trans
    ((mul_le_mul_of_nonneg_left le hf).trans_eq (by ring))

/-- A transcript may carry actual recursive splits instead of an optimality
comparison at each step. The current weights determine the balance tests. -/
def SeparatorRun (G : SimpleGraph V) (c : V → ℝ) (f : ℝ)
    (p : Fin (Fintype.card V * Fintype.card V) → Rank V) (z : V → ℝ) : Prop :=
  Replies (fun a x => score G c a x / price c univ)
    (fun w a => Dissection G c w f a univ) _ p z

theorem replies_of_splits (G : SimpleGraph V) (c : V → ℝ) (f : ℝ)
    (hc : ∀ x, 0 < c x) (hf : 0 ≤ f) {t : ℕ} {p : Fin t → Rank V} {z : V → ℝ}
    (run : Replies (fun a x => score G c a x / price c univ)
      (fun w a => Dissection G c w f a univ) t p z) :
    Replies (fun a x => score G c a x / price c univ) (Answer G c (2*f)) t p z ∧
    ∀ x, 0 < z x := by
  induction run with
  | start => exact ⟨.start,fun _ => zero_lt_one⟩
  | @step t p w a _ split ih =>
    refine ⟨ih.1.step (split.answer hc ih.2 hf),fun x => mul_pos (ih.2 x) ?_⟩
    exact add_pos_of_pos_of_nonneg zero_lt_one
      (div_nonneg ((hc x).le.trans (price_le_score G c hc a x)) (price_nonneg hc _))

theorem separator_transfer [Nonempty V] (G : SimpleGraph V) (c : V → ℝ) (f D : ℝ)
    (hc : ∀ x, 0 < c x) (hf : 1 ≤ f) (hopt : IsOptimum G c D)
    {p : Fin (Fintype.card V * Fintype.card V) → Rank V} {z : V → ℝ}
    (run : SeparatorRun G c f p z) :
    ∃ r : Rank V, (∀ x, score G c r x ≤
      200 * ∑ i, ((Fintype.card V : ℝ)^2)⁻¹ * score G c (p i) x) ∧
      ∀ x, score G c r x ≤ 400 * (2*f + 1) * D :=
  round_transcript G c (2*f) D hc (by linarith) hopt
    (replies_of_splits G c f hc (zero_le_one.trans hf) run).1

end HubLabels
