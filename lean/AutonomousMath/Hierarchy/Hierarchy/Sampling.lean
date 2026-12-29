import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Choosing four rows by finite weighted sums

Each of the six unordered pairs must be good, and its two complementary
rows must be inside. We sum the six failure indicators over all ordered
samples, with repetitions allowed. All sums use the original weights.
-/

namespace Hierarchy

open Finset
open scoped Classical

variable {V : Type*} [Fintype V]

private noncomputable def total (w f : V → ℝ) : ℝ := ∑ x, w x * f x

private lemma total_mono {w f g : V → ℝ} (hw : ∀ x, 0 ≤ w x)
    (h : ∀ x, 0 < w x → f x ≤ g x) : total w f ≤ total w g := by
  apply sum_le_sum
  intro x _
  rcases (hw x).eq_or_lt with he | hp
  · simp [← he]
  · exact mul_le_mul_of_nonneg_left (h x hp) hp.le

private lemma total_const (w : V → ℝ) (a : ℝ) :
    total w (fun _ => a) = (∑ x, w x) * a := (sum_mul _ _ _).symm

private lemma total_add (w f g : V → ℝ) :
    total w (fun x => f x + g x) = total w f + total w g := by
  simp only [total, mul_add, sum_add_distrib]

private lemma total_mul (w f : V → ℝ) (a : ℝ) :
    total w (fun x => f x * a) = total w f * a := by
  simp only [total, sum_mul, mul_assoc]

/-- A conflict or an excessive fee makes a pair bad. If the expected fee
vanishes, every pair with positive weight has fee zero. -/
theorem pair_failure_bound (w : V → ℝ) (conflict : V → V → Prop)
    (fee : V → V → ℝ) (good : V → V → Prop) {D : ℝ}
    (hw : ∀ x, 0 ≤ w x) (hm : 0 < ∑ x, w x) (hD : 0 ≤ D)
    (hfee : ∀ x y, 0 ≤ fee x y)
    (hgood : ∀ x y, good x y ↔ ¬ conflict x y ∧ (∑ z, w z) * fee x y ≤ 64 * D)
    (hconflict : (∑ x, w x * ∑ y, w y * (if conflict x y then 1 else 0)) ≤
      (∑ x, w x)^2 / 24)
    (hcost : (∑ x, w x * ∑ y, w y * fee x y) ≤ 4 * (∑ x, w x) * D) :
    (∑ x, w x * ∑ y, w y * (if good x y then 0 else 1)) ≤
      (1 / 24 + 4 / 64) * (∑ x, w x) * (∑ x, w x) := by
  let m := ∑ x, w x
  let a := m / (64 * D)
  have ha : 0 ≤ a := div_nonneg hm.le (mul_nonneg (by norm_num) hD)
  have expensive (x y : V) (hx : 0 < w x) (hy : 0 < w y)
      (ht : 64 * D < m * fee x y) : 1 ≤ fee x y * a := by
    rcases hD.eq_or_lt with hz | hp
    · have hpos : 0 < fee x y := pos_of_mul_pos_right (by simpa [← hz] using ht) hm.le
      have ha' (z : V) : 0 ≤ ∑ t, w t * fee z t :=
        sum_nonneg fun t _ => mul_nonneg (hw t) (hfee z t)
      have hsingle : w x * (w y * fee x y) ≤ ∑ z, w z * ∑ t, w t * fee z t := by
        refine le_trans (mul_le_mul_of_nonneg_left
          (single_le_sum (f := fun t => w t * fee x t)
            (fun t _ => mul_nonneg (hw t) (hfee x t)) (mem_univ y)) hx.le) ?_
        exact single_le_sum (fun z _ => mul_nonneg (hw z) (ha' z)) (mem_univ x)
      have hle := hsingle.trans hcost
      rw [← hz, mul_zero] at hle
      exact ((mul_pos hx (mul_pos hy hpos)).not_ge hle).elim
    · unfold a
      rw [← mul_div_assoc, le_div_iff₀ (by positivity : 0 < 64 * D), one_mul, mul_comm (fee x y) m]
      exact ht.le
  have hmark : 4 * m * D * a ≤ 4 / 64 * m * m := by
    unfold a
    rcases hD.eq_or_lt with hz | hp
    · rw [← hz, mul_zero, zero_mul]
      exact mul_nonneg (mul_nonneg (by norm_num) hm.le) hm.le
    · apply le_of_eq
      field_simp
  let hit (x y : V) : ℝ := if conflict x y then 1 else 0
  let bad (x y : V) : ℝ := if good x y then 0 else 1
  change total w (fun x => total w (bad x)) ≤ _
  calc
    _ ≤ total w (fun x => total w (fun y => hit x y + fee x y * a)) := by
      refine total_mono hw fun x hx => total_mono hw fun y hy => ?_
      have hnonneg := mul_nonneg (hfee x y) ha
      unfold bad hit
      by_cases hxy : conflict x y
      · rw [ite_eq_left hxy]
        split <;> linarith only [hnonneg]
      · rw [ite_eq_right hxy, zero_add]
        by_cases hg : good x y
        · rwa [ite_eq_left hg]
        · rw [ite_eq_right hg]
          exact expensive x y hx hy (lt_of_not_ge fun h => hg ((hgood x y).mpr ⟨hxy, h⟩))
    _ = total w (fun x => total w (hit x)) + total w (fun x => total w (fee x)) * a := by
      simp only [total_add, total_mul]
    _ ≤ m^2 / 24 + 4 / 64 * m * m :=
      add_le_add hconflict ((mul_le_mul_of_nonneg_right hcost ha).trans hmark)
    _ = _ := by unfold m; ring

/-- The test for one pair, with the two other sample positions listed last. -/
private def passes (good : V → V → Prop) (inside : V → V → V → Prop) (x y z t : V) :=
  good x y ∧ inside x y z ∧ inside x y t

private noncomputable def failure (good : V → V → Prop) (inside : V → V → V → Prop)
    (x y z t : V) : ℝ :=
  if passes good inside x y z t then 0 else 1

private lemma last_two (w : V → ℝ) (good : V → V → Prop) (inside : V → V → V → Prop)
    (hw : ∀ x, 0 ≤ w x) (hm : 0 < ∑ x, w x) (x y : V)
    (hmiss : good x y → (∑ z, w z * (if inside x y z then 0 else 1)) ≤ (∑ z, w z) / 100) :
    total w (fun z => total w (failure good inside x y z)) ≤
      (if good x y then 0 else 1) * (∑ z, w z)^2 + (∑ z, w z)^2 * (2 / 100) := by
  let m := ∑ z, w z
  by_cases hg : good x y
  · let miss (z : V) : ℝ := if inside x y z then 0 else 1
    calc
      _ ≤ total w (fun z => total w (fun t => miss z + miss t)) := by
        refine total_mono hw fun z _ => total_mono hw fun t _ => ?_
        by_cases hz : inside x y z <;> by_cases ht : inside x y t <;>
          norm_num [miss, failure, passes, hg, hz, ht]
      _ = total w miss * m + m * total w miss := by
        simp only [total_add, total_const]
        simp only [mul_comm (∑ z, w z) (miss _), total_mul, m]
      _ ≤ m / 100 * m + m * (m / 100) :=
        add_le_add (mul_le_mul_of_nonneg_right (hmiss hg) hm.le)
          (mul_le_mul_of_nonneg_left (hmiss hg) hm.le)
      _ = _ := by rw [ite_eq_left hg]; unfold m; ring
  · have hbad (z : V) : failure good inside x y z = fun _ => 1 := by
      funext t
      simp [failure, passes, hg]
    simp only [hbad, total_const, ite_eq_right hg, one_mul, mul_one, ← sq]
    exact le_add_of_nonneg_right (by positivity)

private noncomputable def sampleWeight (w : V → ℝ) (r : Fin 4 → V) : ℝ :=
  ∏ i, w (r i)

/-- Reindexing the samples by an arbitrary permutation of the positions
preserves their product weights. -/
private lemma sample_sum (w : V → ℝ) (f : V → V → V → V → ℝ)
    (σ : Equiv.Perm (Fin 4)) :
    (∑ r : Fin 4 → V, sampleWeight w r *
      f (r (σ 0)) (r (σ 1)) (r (σ 2)) (r (σ 3))) =
      total w (fun x => total w (fun y => total w (fun z => total w (f x y z)))) := by
  let e : (Fin 4 → V) ≃ V × V × V × V :=
    { toFun := fun r => (r 0, r 1, r 2, r 3)
      invFun := fun v => ![v.1, v.2.1, v.2.2.1, v.2.2.2]
      left_inv := by intro r; funext i; fin_cases i <;> rfl
      right_inv := by intro v; rfl }
  calc
    _ = ∑ r : Fin 4 → V, sampleWeight w r * f (r 0) (r 1) (r 2) (r 3) := by
      refine Fintype.sum_equiv (σ.symm.arrowCongr (Equiv.refl V)) _ _ fun r => ?_
      change (∏ i, w (r i)) * _ = (∏ i, w (r (σ i))) *
        f (r (σ 0)) (r (σ 1)) (r (σ 2)) (r (σ 3))
      rw [Equiv.prod_comp σ (fun i => w (r i))]
    _ = ∑ v : V × V × V × V, w v.1 * (w v.2.1 * (w v.2.2.1 *
          (w v.2.2.2 * f v.1 v.2.1 v.2.2.1 v.2.2.2))) := by
      refine Fintype.sum_equiv e _ _ fun r => ?_
      simp only [sampleWeight, Fin.prod_univ_four, mul_assoc]
      rfl
    _ = _ := by simp only [Fintype.sum_prod_type, total, mul_sum]

/-- One pair contributes its own failure probability plus the two
conditional failure probabilities for the other rows. -/
private lemma pair_total (w : V → ℝ) (good : V → V → Prop) (inside : V → V → V → Prop)
    (hw : ∀ x, 0 ≤ w x) (hm : 0 < ∑ x, w x)
    (hpairs : (∑ x, w x * ∑ y, w y * (if good x y then 0 else 1)) ≤
      (1 / 24 + 4 / 64) * (∑ x, w x) * (∑ x, w x))
    (htriples : ∀ x y, good x y → 0 < w x → 0 < w y →
      (∑ z, w z * (if inside x y z then 0 else 1)) ≤ (∑ z, w z) / 100)
    (σ : Equiv.Perm (Fin 4)) :
    (∑ r : Fin 4 → V, sampleWeight w r * failure good inside
      (r (σ 0)) (r (σ 1)) (r (σ 2)) (r (σ 3))) ≤
      (1 / 24 + 4 / 64 + 2 / 100) * (∑ x, w x)^4 := by
  let m := ∑ x, w x
  let bad (x y : V) : ℝ := if good x y then 0 else 1
  rw [sample_sum]
  calc
    _ ≤ total w (fun x => total w (fun y => bad x y * m^2 + m^2 * (2 / 100))) := by
      refine total_mono hw fun x hx => total_mono hw fun y hy => ?_
      exact last_two w good inside hw hm x y (fun hg => htriples x y hg hx hy)
    _ = total w (fun x => total w (bad x)) * m^2 + m * (m * (m^2 * (2 / 100))) := by
      simp only [total_add, total_mul, total_const, m, mul_assoc]
    _ ≤ (1 / 24 + 4 / 64) * m * m * m^2 + m * (m * (m^2 * (2 / 100))) :=
      add_le_add_left (mul_le_mul_of_nonneg_right hpairs (sq_nonneg _)) _
    _ = _ := by unfold m; ring

private def pairs : Finset (Fin 4 × Fin 4) := univ.filter fun p => p.1 < p.2

/-- Put the chosen pair in the first two positions. -/
private def positions (p : Fin 4 × Fin 4) : Equiv.Perm (Fin 4) :=
  let a := Equiv.swap 0 p.1
  (Equiv.swap 1 (a.symm p.2)).trans a

private lemma positions_first {i j : Fin 4} (hij : i < j) :
    positions (i, j) 0 = i ∧ positions (i, j) 1 = j := by
  let a := Equiv.swap 0 i
  have h : 0 ≠ a.symm j := by
    intro h0
    have hji := a.symm_apply_eq.mp h0.symm
    exact hij.ne' (hji.trans (Equiv.swap_apply_left _ _))
  change a (Equiv.swap 1 (a.symm j) 0) = i ∧ a (Equiv.swap 1 (a.symm j) 1) = j
  rw [Equiv.swap_apply_of_ne_of_ne (by decide : (0 : Fin 4) ≠ 1) h,
    Equiv.swap_apply_left 1 (a.symm j), a.apply_symm_apply]
  exact ⟨Equiv.swap_apply_left _ _, rfl⟩

private lemma positions_last (σ : Equiv.Perm (Fin 4)) (k : Fin 4)
    (h0 : σ 0 ≠ k) (h1 : σ 1 ≠ k) : σ 2 = k ∨ σ 3 = k := by
  obtain ⟨l, hl⟩ := σ.surjective k
  fin_cases l
  · exact (h0 hl).elim
  · exact (h1 hl).elim
  · exact .inl hl
  · exact .inr hl

/-- A union bound over the six pairs gives a sample of positive weight
for which all six tests pass. -/
private lemma all_pass (w : V → ℝ) (good : V → V → Prop) (inside : V → V → V → Prop)
    (hw : ∀ x, 0 ≤ w x) (hm : 0 < ∑ x, w x)
    (hpairs : (∑ x, w x * ∑ y, w y * (if good x y then 0 else 1)) ≤
      (1 / 24 + 4 / 64) * (∑ x, w x) * (∑ x, w x))
    (htriples : ∀ x y, good x y → 0 < w x → 0 < w y →
      (∑ z, w z * (if inside x y z then 0 else 1)) ≤ (∑ z, w z) / 100) :
    ∃ r : Fin 4 → V, (∀ i, 0 < w (r i)) ∧ ∀ i j : Fin 4, i < j →
      good (r i) (r j) ∧ ∀ k, i ≠ k → j ≠ k → inside (r i) (r j) (r k) := by
  let m := ∑ x, w x
  let fail (r : Fin 4 → V) (p : Fin 4 × Fin 4) :=
    failure good inside (r (positions p 0)) (r (positions p 1))
      (r (positions p 2)) (r (positions p 3))
  have hmass : ∑ r, sampleWeight w r = m^4 := by
    unfold sampleWeight
    rw [← Fintype.prod_sum (fun (_ : Fin 4) x => w x), prod_const, card_univ, Fintype.card_fin]
  have hsum : (∑ r, sampleWeight w r * ∑ p ∈ pairs, fail r p) < ∑ r, sampleWeight w r := by
    simp only [mul_sum]
    rw [sum_comm, hmass]
    calc
      _ ≤ ∑ _p ∈ pairs, (1 / 24 + 4 / 64 + 2 / 100) * m^4 :=
        sum_le_sum fun p _ => pair_total w good inside hw hm hpairs htriples (positions p)
      _ < m^4 := by
        rw [sum_const, show pairs.card = 6 by decide, nsmul_eq_mul, ← mul_assoc]
        simpa only [one_mul] using mul_lt_mul_of_pos_right
          (show (↑(6 : ℕ) : ℝ) * (1 / 24 + 4 / 64 + 2 / 100) < 1 by norm_num)
          (pow_pos (show 0 < m from hm) 4)
  obtain ⟨r, _, hr⟩ := exists_lt_of_sum_lt hsum
  have hrpos : 0 < sampleWeight w r := by
    have hn : 0 ≤ sampleWeight w r := prod_nonneg fun i _ => hw (r i)
    exact hn.lt_of_ne fun he => by rw [← he, zero_mul] at hr; exact lt_irrefl _ hr
  have hpos (i : Fin 4) : 0 < w (r i) :=
    (hw (r i)).lt_of_ne fun he => hrpos.ne'
      (prod_eq_zero (f := fun j => w (r j)) (mem_univ i) he.symm)
  have hlt : (∑ p ∈ pairs, fail r p) < 1 :=
    (mul_lt_mul_iff_right₀ hrpos).mp (by simpa only [mul_one] using hr)
  have hnonneg (p : Fin 4 × Fin 4) : 0 ≤ fail r p := by
    unfold fail failure
    split <;> norm_num
  refine ⟨r, hpos, fun i j hij => ?_⟩
  have hp : (i, j) ∈ pairs := mem_filter.mpr ⟨mem_univ _, hij⟩
  have hl := (single_le_sum (fun p _ => hnonneg p) hp).trans_lt hlt
  obtain ⟨h0, h1⟩ := positions_first hij
  unfold fail failure at hl
  rw [h0, h1] at hl
  split at hl
  next h =>
    refine ⟨h.1, fun k hik hjk => ?_⟩
    rcases positions_last (positions (i, j)) k (by rw [h0]; exact hik) (by rw [h1]; exact hjk) with hk | hk
    · rw [← hk]
      exact h.2.1
    · rw [← hk]
      exact h.2.2
  next => exact (lt_irrefl _ hl).elim

/-- Extract four positive-weight rows. For each pair of distinct positions
the selected rows are good, and every other position is inside the pair. -/
theorem four_samples (w : V → ℝ) (good : V → V → Prop) (inside : V → V → V → Prop)
    (hw : ∀ x, 0 ≤ w x) (hm : 0 < ∑ x, w x)
    (hsymm : ∀ {x y}, good x y → good y x)
    (hsymmIn : ∀ {x y z}, good x y → inside x y z → inside y x z)
    (hpairs : (∑ x, w x * ∑ y, w y * (if good x y then 0 else 1)) ≤
      (1 / 24 + 4 / 64) * (∑ x, w x) * (∑ x, w x))
    (htriples : ∀ x y, good x y → 0 < w x → 0 < w y →
      (∑ z, w z * (if inside x y z then 0 else 1)) ≤ (∑ z, w z) / 100) :
    ∃ r : Fin 4 → V, (∀ i, 0 < w (r i)) ∧
      (∀ i j, i ≠ j → good (r i) (r j)) ∧
      ∀ i j k, i ≠ j → i ≠ k → j ≠ k → inside (r i) (r j) (r k) := by
  obtain ⟨r, hr, hp⟩ := all_pass w good inside hw hm hpairs htriples
  refine ⟨r, hr, ?_, ?_⟩
  · intro i j hij
    rcases lt_or_gt_of_ne hij with h | h
    · exact (hp i j h).1
    · exact hsymm (hp j i h).1
  · intro i j k hij hik hjk
    rcases lt_or_gt_of_ne hij with h | h
    · exact (hp i j h).2 k hik hjk
    · exact hsymmIn (hp j i h).1 ((hp j i h).2 k hjk hik)

/-- Orient two disjoint edges, then inspect the edge joining their tails.
One of the tails has two outgoing edges. -/
theorem two_outgoing (R : Fin 4 → Fin 4 → Prop) (hR : ∀ i j, i ≠ j → R i j ∨ R j i) :
    ∃ i j k, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ R i j ∧ R i k := by
  have join {i j k l : Fin 4} (hij : R i j) (hkl : R k l) (a : i ≠ j)
      (b : i ≠ k) (c : j ≠ k) (d : k ≠ l) (e : l ≠ i) :
      ∃ x y z, x ≠ y ∧ x ≠ z ∧ y ≠ z ∧ R x y ∧ R x z := by
    rcases hR i k b with h | h
    · exact ⟨i, j, k, a, b, c, hij, h⟩
    · exact ⟨k, l, i, d, b.symm, e, hkl, h⟩
  rcases hR 0 1 (by decide) with h | h <;> rcases hR 2 3 (by decide) with g | g <;>
    exact join h g (by decide) (by decide) (by decide) (by decide) (by decide)

end Hierarchy
