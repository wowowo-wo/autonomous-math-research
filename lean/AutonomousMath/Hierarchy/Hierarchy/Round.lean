import Hierarchy.Price
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

/-!
# Replacing a distribution of cuts by one cut

We use a monotone submodular function giving the price of separating a fixed
set of sources from a variable set of sinks. Averaging its marginal increases
replaces the use of a flow decomposition.
-/

namespace Hierarchy

open Finset

variable {V ι : Type*} [DecidableEq V] [Fintype ι]

private theorem outside_mass (w : ι → ℝ) (D : ι → Finset V) (hw1 : ∑ i, w i = 1)
    (x : V) (hx : (∑ i, if x ∈ D i then w i else 0) < 3 / 4) :
    1 / 4 ≤ ∑ i, if x ∈ D i then 0 else w i := by
  have hadd : (∑ i, if x ∈ D i then w i else 0) + (∑ i, if x ∈ D i then 0 else w i) = 1 := by
    rw [← sum_add_distrib, ← hw1]
    apply sum_congr rfl
    intro i _
    by_cases h : x ∈ D i <;> simp [h]
  linarith only [hx, hadd]

/-- If each element of `B` is omitted with probability at least one quarter,
the expected rank of the omitted set is at least one quarter of its full rank.
Submodularity makes an element's marginal increase at least as large when
only the earlier omitted elements are present. -/
theorem submodular_average (k : Finset V → ℝ) (w : ι → ℝ) (D : ι → Finset V)
    (hzero : k ∅ = 0) (hmono : Monotone k)
    (hsub : ∀ A B, k (A ∪ B) + k (A ∩ B) ≤ k A + k B)
    (hw : ∀ i, 0 ≤ w i) (B : Finset V)
    (hmiss : ∀ x ∈ B, 1 / 4 ≤ ∑ i, if x ∈ D i then 0 else w i) :
    k B / 4 ≤ ∑ i, w i * k (B \ D i) := by
  induction B using Finset.induction_on with
  | empty => simp [hzero]
  | @insert x B hx ih =>
    have hprev := ih fun y hy => hmiss y (mem_insert_of_mem hy)
    have hinc := mul_le_mul_of_nonneg_right (hmiss x (mem_insert_self x B))
      (sub_nonneg.mpr (hmono (show B ⊆ insert x B from subset_insert x B)))
    rw [sum_mul] at hinc
    have hstep : (∑ i, (w i * k (B \ D i) +
        (if x ∈ D i then 0 else w i) * (k (insert x B) - k B))) ≤
        ∑ i, w i * k (insert x B \ D i) := by
      apply sum_le_sum
      intro i _
      by_cases h : x ∈ D i
      · rw [ite_eq_left h, zero_mul, add_zero]
        exact mul_le_mul_of_nonneg_left
          (hmono (show B \ D i ⊆ insert x B \ D i from
            sdiff_subset_sdiff (subset_insert x B) (Subset.refl _))) (hw i)
      · rw [ite_eq_right h, ← mul_add]
        apply mul_le_mul_of_nonneg_left _ (hw i)
        have ht : insert x (B \ D i) ⊆ insert x B \ D i :=
          insert_subset (mem_sdiff.mpr ⟨mem_insert_self x B, h⟩)
            (sdiff_subset_sdiff (subset_insert x B) (Subset.refl _))
        have hs := hsub B (insert x (B \ D i))
        rw [union_insert, union_eq_left.mpr sdiff_subset, inter_insert_of_notMem hx,
          inter_eq_right.mpr sdiff_subset] at hs
        linarith only [hs, hmono ht]
    rw [sum_add_distrib] at hstep
    linarith only [hprev, hinc, hstep]

private theorem union_price_le {c : V → ℝ} (hc : ∀ x, 0 ≤ c x) (S T : Finset V) :
    price c (S ∪ T) ≤ price c S + price c T := by
  have h : price c (S ∪ T) + price c (S ∩ T) = price c S + price c T := sum_union_inter
  have hn : 0 ≤ price c (S ∩ T) := sum_nonneg fun x _ => hc x
  exact (le_add_of_nonneg_right hn).trans_eq h

private theorem split_price (c : V → ℝ) (R D : Finset V) :
    price c (R \ D) + price c (R ∩ D) = price c R := by
  have hd : Disjoint (R \ D) (R ∩ D) :=
    disjoint_of_subset_right inter_subset_right disjoint_sdiff.symm
  unfold price
  rw [← sum_union hd, sdiff_union_inter]

/-- Given critical components for all tests of cost at most `13 * q`, choose a
cut of cost at most `12 * q` whose component retains only vertices present
with probability at least three quarters.

Here `κ R B` is the minimum cost of a vertex separator between `R` and `B`.
The hypotheses `hsep` and `hcut` specify how these separators interact with
the critical components. -/
theorem roundCuts (W : Finset V) (c : V → ℝ) (q : ℝ) (F : Finset V → Finset V)
    (κ : Finset V → Finset V → ℝ) (w : ι → ℝ) (Q : ι → Finset V)
    (hc : ∀ x, 0 ≤ c x) (hq : 0 < q) (hw : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1)
    (hQ : ∀ i, Q i ⊆ W ∧ price c (Q i) ≤ q)
    (hF : ∀ S, S ⊆ W → price c S ≤ 13 * q → F S ⊆ W ∧ Disjoint (F S) S)
    (hnest : ∀ Y R, Y ⊆ W → R ⊆ W → price c Y ≤ 13 * q → price c R ≤ 13 * q →
      Disjoint (F Y) R → F Y ⊆ F R)
    (hzero : ∀ R, R ⊆ W → κ R ∅ = 0) (hmono : ∀ R, Monotone (κ R))
    (hsub : ∀ R A B, κ R (A ∪ B) + κ R (A ∩ B) ≤ κ R A + κ R B)
    (hsep : ∀ R B, R ⊆ W → B ⊆ W → price c R ≤ 13 * q → Disjoint (F R) B →
      κ R B ≤ 13 * q → ∃ Y ⊆ W, price c Y ≤ κ R B ∧ Disjoint (F Y) B)
    (hcut : ∀ R B S, R ⊆ W → B ⊆ W → S ⊆ W → price c S ≤ 13 * q →
      κ R (B \ F S) ≤ price c S + price c (R \ F S)) :
    ∃ R ⊆ W, price c R ≤ 12 * q ∧ ∀ x ∈ F R, 3 / 4 ≤ ∑ i, if x ∈ F (Q i) then w i else 0 := by
  classical
  let bad (x : V) := (∑ i, if x ∈ F (Q i) then w i else 0) < 3 / 4
  have hcheap (i : ι) : price c (Q i) ≤ 13 * q := by linarith only [hq, (hQ i).2]
  -- Reduce a feasible cut to the required cost after adding a new exclusion.
  have reduce (B : Finset V) (hB : B ⊆ W) (hbad : ∀ x ∈ B, bad x)
      (S : Finset V) (hS : S ⊆ W) (hpS : price c S ≤ 13 * q) (hdS : Disjoint (F S) B) :
      ∃ Y ⊆ W, price c Y ≤ 12 * q ∧ Disjoint (F Y) B := by
    -- Minimize over all cuts giving the requested exclusions. The witness S
    -- ensures that every minimizer falls within the range of valid tests.
    let feasible := W.powerset.filter fun T => Disjoint (F T) B
    have hmem (T : Finset V) : T ∈ feasible ↔ T ⊆ W ∧ Disjoint (F T) B := by
      simp [feasible]
    have hstart := (hmem S).mpr ⟨hS, hdS⟩
    obtain ⟨R, hRmem, hmin⟩ := exists_min_image feasible (price c) ⟨S, hstart⟩
    obtain ⟨hR, hdR⟩ := (hmem R).mp hRmem
    have hpR := (hmin S hstart).trans hpS
    -- Replacing the part of R outside F(Q) by Q preserves all exclusions.
    -- Therefore that part cannot cost more than Q.
    have hout (i : ι) : price c (R \ F (Q i)) ≤ price c (Q i) := by
      by_contra! hlt
      let Y := Q i ∪ (R ∩ F (Q i))
      have hY : Y ⊆ W := union_subset (hQ i).1 (inter_subset_left.trans hR)
      have hbetter : price c Y < price c R := by
        unfold Y
        linarith only [union_price_le hc (Q i) (R ∩ F (Q i)), split_price c R (F (Q i)), hlt]
      have hpY := hbetter.le.trans hpR
      have hdY := (hF Y hY hpY).2
      have hYQ := hnest Y (Q i) hY (hQ i).1 hpY (hcheap i)
        (disjoint_of_subset_right subset_union_left hdY)
      have hYR : Disjoint (F Y) R := by
        refine disjoint_left.mpr fun x hx hxR => disjoint_left.mp hdY hx ?_
        exact mem_union_right _ (mem_inter.mpr ⟨hxR, hYQ hx⟩)
      have hYB := disjoint_of_subset_left (hnest Y R hY hR hpY hpR hYR) hdR
      exact hbetter.not_ge (hmin Y ((hmem Y).mpr ⟨hY, hYB⟩))
    have havg := submodular_average (κ R) w (fun i => F (Q i))
      (hzero R hR) (hmono R) (hsub R) hw B
      (fun x hx => outside_mass w (fun i => F (Q i)) hw1 x (hbad x hx))
    have hbound : (∑ i, w i * κ R (B \ F (Q i))) ≤ 2 * q := by
      calc
        _ ≤ ∑ i, w i * (2 * q) := by
          apply sum_le_sum
          intro i _
          apply mul_le_mul_of_nonneg_left _ (hw i)
          linarith only [hcut R B (Q i) hR hB (hQ i).1 (hcheap i), hout i, (hQ i).2]
        _ = 2 * q := by rw [← sum_mul, hw1, one_mul]
    have hk : κ R B ≤ 8 * q := by linarith only [havg, hbound]
    obtain ⟨Y, hY, hpY, hdY⟩ := hsep R B hR hB hpR hdR (by linarith only [hq, hk])
    exact ⟨Y, hY, by linarith only [hq, hpY, hk], hdY⟩
  -- Process the vertices for which the retention bound fails.
  have process (B : Finset V) (hB : B ⊆ W) (hbad : ∀ x ∈ B, bad x) :
      ∃ R ⊆ W, price c R ≤ 12 * q ∧ Disjoint (F R) B := by
    induction B using Finset.induction_on with
    | empty =>
      exact ⟨∅, empty_subset _, by simpa [price] using (show 0 ≤ 12 * q by linarith only [hq]),
        disjoint_empty_right _⟩
    | @insert x B _ ih =>
      obtain ⟨R, hR, hpR, hdR⟩ := ih (insert_subset_iff.mp hB).2
        (fun y hy => hbad y (mem_insert_of_mem hy))
      have hmiss := outside_mass w (fun i => F (Q i)) hw1 x (hbad x (mem_insert_self x B))
      have hex : ∃ i, x ∉ F (Q i) := by
        by_contra! h
        simp [h] at hmiss
        linarith only [hmiss]
      obtain ⟨i, hi⟩ := hex
      have hS : R ∪ Q i ⊆ W := union_subset hR (hQ i).1
      have hpS : price c (R ∪ Q i) ≤ 13 * q := by
        linarith only [union_price_le hc R (Q i), hpR, (hQ i).2]
      apply reduce _ hB hbad _ hS hpS
      have hdS := (hF _ hS hpS).2
      have hSQ := hnest _ _ hS (hQ i).1 hpS (hcheap i)
        (disjoint_of_subset_right subset_union_right hdS)
      have hSR := hnest _ _ hS hR hpS (by linarith only [hq, hpR])
        (disjoint_of_subset_right subset_union_left hdS)
      exact disjoint_insert_right.mpr ⟨fun hx => hi (hSQ hx), disjoint_of_subset_left hSR hdR⟩
  obtain ⟨R, hR, hpR, hdR⟩ := process (W.filter bad) (filter_subset _ _)
    (fun _ hx => (mem_filter.mp hx).2)
  refine ⟨R, hR, hpR, fun x hx => le_of_not_gt fun hlt => disjoint_left.mp hdR hx ?_⟩
  exact mem_filter.mpr ⟨(hF R hR (by linarith only [hq, hpR])).1 hx, hlt⟩

end Hierarchy
