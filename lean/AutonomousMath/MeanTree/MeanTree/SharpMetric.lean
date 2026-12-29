import MeanTree.SharpFit
import MeanTree.SharpQuartet

/-! # Exact triangle and quartet defects and optimal metric fits -/

namespace MeanTree.Examples

open Finset
open scoped Classical
noncomputable section

variable {m : ℕ} {b : ℝ}

private theorem face_sum (b : ℝ) (x y z : Cycles m) :
    ∑ r, face b x y z r = (4*(m:ℝ)-3)*wedge b x y z := by
  by_cases h : y = opposite x ∧ Adj x z
  · have xy : x ≠ y := h.1.symm ▸ Ne.symm (opp_ne x)
    have xz := h.2.ne
    have a : Adj y z := h.1.symm ▸ (opp_adj x z).mpr h.2
    have yz := a.ne
    let S : Finset (Cycles m) := {x,y,z}
    have size : S.card = 3 := by simp [S, xy, yz, xz]
    have eq (r : Cycles m) : face b x y z r = if r ∈ univ \ S then b else 0 := by
      have p : (Distinct x y z r ∧ Adj x z ∧ Adj y z) ↔ r ∈ univ \ S := by
        simp only [Distinct, mem_sdiff, mem_univ, S, mem_insert, mem_singleton]
        grind
      simp only [face, p]
    have c := card_le_univ S
    rw [card_cycles, size] at c
    rw [wedge, ite_eq_left h]
    simp only [eq, ← sum_filter, filter_mem_eq_inter, univ_inter, sum_const,
      nsmul_eq_mul, card_sdiff_of_subset (subset_univ S), card_univ, card_cycles, size,
      Nat.cast_sub c, Nat.cast_mul, Nat.cast_ofNat]
  have e (r : Cycles m) : ¬(Distinct x y z r ∧ Adj x z ∧ Adj y z) :=
    fun a => h ⟨a.2.1.opp a.2.2 a.1.1,a.2.1⟩
  simp [face, wedge, h, e]

private theorem whole_sum (b : ℝ) (x y z : Cycles m) :
    ∑ r, whole b x y z r = wedge b x y z := by
  have e (r : Cycles m) : whole b x y z r = if r = opposite z then wedge b x y z else 0 := by
    by_cases h : y = opposite x ∧ Adj x z
    · have p : (Distinct x y z r ∧ Adj x z ∧ Adj y z ∧ Adj x r ∧ Adj y r) ↔
          r = opposite z := by
        refine ⟨fun a => a.2.1.symm.opp a.2.2.2.1.symm a.1.2.2.2.2.2, ?_⟩
        rintro rfl
        obtain ⟨rfl,a⟩ := h
        have c := (opp_adj x z).mpr a
        have e := ((opp_adj z x).mpr a.symm).symm
        have f := (opp_adj x _).mpr e
        exact ⟨⟨Ne.symm (opp_ne _),a.ne,e.ne,c.ne,f.ne,Ne.symm (opp_ne _)⟩,a,c,e,f⟩
      rw [whole, wedge, ite_eq_left h]
      simp only [p]
    have n : ¬(Distinct x y z r ∧ Adj x z ∧ Adj y z ∧ Adj x r ∧ Adj y r) :=
      fun a => h ⟨a.2.1.opp a.2.2.1 a.1.1,a.2.1⟩
    simp [whole, wedge, n, h]
  simp [e]

private theorem switch4 {X : Type} [Fintype X] (f : X → X → X → X → ℝ) :
    (∑ x, ∑ y, ∑ z, ∑ r, f z r x y) = ∑ x, ∑ y, ∑ z, ∑ r, f x y z r := by
  have h : (∑ a : X × X, ∑ c : X × X, f c.1 c.2 a.1 a.2) =
      ∑ c : X × X, ∑ a : X × X, f c.1 c.2 a.1 a.2 := sum_comm
  simpa only [Fintype.sum_prod_type] using h

private theorem quartet_total (hb : 0 < b) :
    (∑ r : Cycles m, ∑ x, ∑ y, ∑ z, defect (productAt (cycle b) r) x y z) =
      8*(m:ℝ)*(8*m-7)*b := by
  have one : (∑ x : Cycles m, ∑ y, ∑ z, ∑ r, face b x y z r) = (4*(m:ℝ)-3)*(4*m)*(2*b) := by
    simp only [face_sum, ← mul_sum, wedge_sum, sum_const, card_univ, card_cycles, nsmul_eq_mul,
      Nat.cast_mul, Nat.cast_ofNat]
    ring
  have two : (∑ x : Cycles m, ∑ y, ∑ z, ∑ r, face b x y r z) = (4*(m:ℝ)-3)*(4*m)*(2*b) :=
    (sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_comm).trans one
  have three := (switch4 (face (m := m) b)).trans one
  have four := (switch4 (fun x y z r : Cycles m => face b x y r z)).trans two
  have all : (∑ x : Cycles m, ∑ y, ∑ z, ∑ r, whole b x y z r) = 4*(m:ℝ)*(2*b) := by
    simp only [whole_sum, wedge_sum, sum_const, card_univ, card_cycles, nsmul_eq_mul,
      Nat.cast_mul, Nat.cast_ofNat]
  have turn : (∑ r : Cycles m, ∑ x, ∑ y, ∑ z, defect (productAt (cycle b) r) x y z) =
      ∑ x, ∑ y, ∑ z, ∑ r : Cycles m, defect (productAt (cycle b) r) x y z := by
    rw [sum_comm]
    refine sum_congr rfl fun _ _ => ?_
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_comm
  rw [turn]
  have h := sum_congr (s₁ := univ) rfl fun x _ =>
    sum_congr (s₁ := univ) rfl fun y _ =>
      sum_congr (s₁ := univ) rfl fun z _ =>
        sum_congr (s₁ := univ) rfl fun r _ => quartet_count (m := m) hb x y z r
  simp only [sum_sub_distrib, sum_add_distrib, ← mul_sum, one, two, three, four, all] at h
  linarith only [h]

theorem cycle_A (hm : 0 < m) (hb : 0 < b) :
    A (uniform (Cycles m)) (cycle b) = 3*b*(8*m-7)/(32*(m:ℝ)^3) := by
  rw [quartet_average (cycle_metric hb).symm]
  simp only [Hyp, uniform, ← mul_sum, quartet_total hb, card_cycles, Nat.cast_mul, Nat.cast_ofNat]
  field_simp
  ring

/-- Simultaneous sharpness. The same ultrametric attains both infima. -/
theorem cycle_sharp (m : ℕ) (hm : 0 < m) (hb : 0 < b) :
    Prob (uniform (Cycles m)) ∧ BoundedMetric (cycle (m := m) b) (2*b) ∧
    (∃ x y : Cycles m, cycle b x y = 2*b) ∧
    U (uniform (Cycles m)) (cycle b) = 3*b/(8*(m:ℝ)^2) ∧
    A (uniform (Cycles m)) (cycle b) = 3*b*(8*m-7)/(32*(m:ℝ)^3) ∧
    (∃ e : Kernel (Cycles m), BoundedMetric e (2*b) ∧ IsUltrametric e ∧ FourPoint e ∧
      loss (uniform _) (cycle b) e = b/(4*m)) ∧
    ∀ e : Kernel (Cycles m), (∀ x y, e x y = e y x) →
      FourPoint e → b/(4*m) ≤ loss (uniform _) (cycle b) e := by
  have h := twin_metric (m := m) hb
  have u := twin_ultra (m := m) hb
  refine ⟨uniform_prob (by rw [card_cycles]; omega), cycle_metric hb, ?_,
    cycle_U hm hb, cycle_A hm hb, ⟨twin b,h,u,u.four h.symm,twin_loss hm hb⟩,
    fun _ => cycle_lower hm hb⟩
  let x : Cycles m := (⟨0,hm⟩,true,true)
  exact ⟨x, opposite x, by rw [cycle, ite_eq_right (Ne.symm (opp_ne x)),
    ite_eq_right (opp_not_adj x)]⟩

end
end MeanTree.Examples
