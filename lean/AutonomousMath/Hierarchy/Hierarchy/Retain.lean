import Hierarchy.Price
import Mathlib.Data.Fintype.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

/-!
# Loss bounds for a change of scale

A row containing a prefix pays for the part of the prefix outside its set.
For two disjoint sets, the expected amounts inside the sets sum to at most
the total prefix price. The first scale uses a prefix supported at one vertex.
-/

namespace Hierarchy

open Finset

variable {V ι : Type*} [DecidableEq V] [Fintype ι]

/-- Expected price of the part of the row of `x` outside `U`. -/
noncomputable def loss (c : V → ℝ) (w : ι → ℝ) (H : ι → V → Finset V) (x : V)
    (U : Finset V) : ℝ := ∑ i, w i * price c (H i x \ U)

private theorem prefix_loss (W A : Finset V) (c : V → ℝ) (q r t : ℝ) (w : ι → ℝ)
    (H : ι → V → Finset V) (p : ι → V → ℝ) (F : ι → Finset V)
    (hc : ∀ x, 0 < c x) (hq : 0 < q) (hw : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1)
    (hA : A ⊆ W) (hp : ∀ i x, 0 ≤ p i x ∧ p i x ≤ c x) (hW : ∀ i, price (p i) W = q)
    (hpre : ∀ i, ∀ x ∈ F i, ∀ y ∈ W, 0 < p i y → y ∈ H i x)
    (hretain : ∀ x ∈ A, r ≤ ∑ i, if x ∈ F i then w i else 0)
    (ht : 2 * t + q ≤ 2 * (r * q)) :
    (∀ x ∈ A, r * q ≤ loss c w H x ∅) ∧
    ∀ U ⊆ A, ∀ T ⊆ A, Disjoint U T → ∀ x ∈ U, ∀ y ∈ T,
      t ≤ loss c w H x U ∨ t ≤ loss c w H y T := by
  let inside (U : Finset V) := ∑ i, w i * price (p i) U
  have hpay (U : Finset V) (hU : U ⊆ W) (x : V) (hx : x ∈ A) :
      r * q ≤ loss c w H x U + inside U := by
    have hmul := mul_le_mul_of_nonneg_right (hretain x hx) hq.le
    rw [sum_mul] at hmul
    unfold loss inside
    rw [← sum_add_distrib]
    apply hmul.trans
    apply sum_le_sum
    intro i _
    rw [← mul_add]
    by_cases h : x ∈ F i
    · rw [ite_eq_left h]
      apply mul_le_mul_of_nonneg_left _ (hw i)
      -- On a retained row, all positive prefix entries outside U occur in H i x.
      have hsupport : price (p i) (W \ U) = price (p i) ((W \ U) ∩ (H i x \ U)) := by
        symm
        apply sum_subset inter_subset_left
        intro y hy hnot
        refine le_antisymm (le_of_not_gt fun hpos => hnot ?_) (hp i y).1
        obtain ⟨hyW, hyU⟩ := mem_sdiff.mp hy
        exact mem_inter.mpr ⟨hy, mem_sdiff.mpr ⟨hpre i x h y hyW hpos, hyU⟩⟩
      have hout : price (p i) (W \ U) ≤ price c (H i x \ U) := by
        rw [hsupport]
        calc
          _ ≤ price (p i) (H i x \ U) :=
            sum_le_sum_of_subset_of_nonneg inter_subset_right fun y _ _ => (hp i y).1
          _ ≤ _ := sum_le_sum fun y _ => (hp i y).2
      have hsplit : price (p i) (W \ U) + price (p i) U = price (p i) W := sum_sdiff hU
      exact (hsplit.trans (hW i)).symm.le.trans (add_le_add_left hout _)
    · rw [ite_eq_right h, zero_mul]
      exact mul_nonneg (hw i) (add_nonneg (sum_nonneg fun y _ => (hc y).le)
        (sum_nonneg fun y _ => (hp i y).1))
  constructor
  · intro x hx
    simpa [inside, price] using hpay ∅ (empty_subset _) x hx
  · intro U hU T hT hd x hx y hy
    have htotal : inside U + inside T ≤ q := by
      unfold inside
      rw [← sum_add_distrib]
      calc
        _ ≤ ∑ i, w i * q := by
          apply sum_le_sum
          intro i _
          rw [← mul_add]
          apply mul_le_mul_of_nonneg_left _ (hw i)
          have hu : price (p i) (U ∪ T) = price (p i) U + price (p i) T := sum_union hd
          rw [← hu, ← hW i]
          exact sum_le_sum_of_subset_of_nonneg ((union_subset hU hT).trans hA)
            fun z _ _ => (hp i z).1
        _ = q := by rw [← sum_mul, hw1, one_mul]
    have hu := hpay U (hU.trans hA) x (hU hx)
    have hv := hpay T (hT.trans hA) y (hT hy)
    by_cases h : t ≤ loss c w H x U
    · exact Or.inl h
    · exact Or.inr (by linarith only [hu, hv, htotal, ht, h])

/-- After rounding, every retained row has expected price at least three
quarters of the prefix price. Two disjoint sets cannot both be critical at
the doubled scale. -/
theorem retainedLoss (W A : Finset V) (c : V → ℝ) (q : ℝ) (w : ι → ℝ)
    (H : ι → V → Finset V) (p : ι → V → ℝ) (F : ι → Finset V)
    (hc : ∀ x, 0 < c x) (hq : 0 < q) (hw : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1)
    (hA : A ⊆ W) (hp : ∀ i x, 0 ≤ p i x ∧ p i x ≤ c x) (hW : ∀ i, price (p i) W = q)
    (hpre : ∀ i, ∀ x ∈ F i, ∀ y ∈ W, 0 < p i y → y ∈ H i x)
    (hretain : ∀ x ∈ A, 3 / 4 ≤ ∑ i, if x ∈ F i then w i else 0) :
    (∀ x ∈ A, 3 * q / 4 ≤ loss c w H x ∅) ∧
    ∀ U ⊆ A, ∀ T ⊆ A, Disjoint U T → ∀ x ∈ U, ∀ y ∈ T,
      2 * q / 8 ≤ loss c w H x U ∨ 2 * q / 8 ≤ loss c w H y T := by
  obtain ⟨h, h'⟩ := prefix_loss W A c q (3 / 4) (2 * q / 8) w H p F hc hq hw hw1 hA hp hW
    hpre hretain (by linarith)
  exact ⟨fun x hx => by linarith only [h x hx], h'⟩

/-- At the first scale a vertex common to all rows supplies the whole prefix
for each order. -/
theorem initialLoss (W : Finset V) (c : V → ℝ) (q : ℝ) (w : ι → ℝ)
    (H : ι → V → Finset V) (hc : ∀ x, 0 < c x) (hq : 0 < q)
    (hw : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1)
    (hrow : ∀ i, ∃ v ∈ W, ∀ x ∈ W, v ∈ H i x) (hmin : ∀ v ∈ W, q ≤ c v) :
    (∀ x ∈ W, q ≤ loss c w H x ∅) ∧
    ∀ U ⊆ W, ∀ T ⊆ W, Disjoint U T → ∀ x ∈ U, ∀ y ∈ T,
      q / 8 ≤ loss c w H x U ∨ q / 8 ≤ loss c w H y T := by
  let v (i : ι) := Classical.choose (hrow i)
  have hv (i : ι) : v i ∈ W ∧ ∀ x ∈ W, v i ∈ H i x := Classical.choose_spec (hrow i)
  let p (i : ι) (y : V) := if y = v i then q else 0
  have hp (i : ι) (y : V) : 0 ≤ p i y ∧ p i y ≤ c y := by
    by_cases hy : y = v i
    · subst y
      simpa [p] using And.intro hq.le (hmin (v i) (hv i).1)
    · simpa [p, hy] using (hc y).le
  have hW (i : ι) : price (p i) W = q := by
    simp [price, p, (hv i).1]
  have hpre (i : ι) (x : V) (hx : x ∈ W) (y : V) (_ : y ∈ W) (hy : 0 < p i y) :
      y ∈ H i x := by
    by_cases h : y = v i
    · exact h.symm ▸ (hv i).2 x hx
    · simp [p, h] at hy
  have hretain (x : V) (hx : x ∈ W) : 1 ≤ ∑ i, if x ∈ W then w i else 0 := by
    simp [hx, hw1]
  simpa only [one_mul] using prefix_loss W W c q 1 (q / 8) w H p (fun _ => W) hc hq hw hw1
    (Subset.refl _) hp hW hpre hretain (by linarith only [hq])

end Hierarchy
