import MeanTree.Metric
import MeanTree.Sharp

/-! # Disjoint four-cycles

Opposite vertices differ in the last bit. Adjacent vertices differ in
the next-to-last bit. Every distance between different cycles is maximal.
-/

namespace MeanTree.Examples

open Finset
open scoped Classical
noncomputable section

abbrev Cycles (m : ℕ) := Fin m × Bool × Bool

variable {m : ℕ} {b : ℝ}

theorem card_cycles (m : ℕ) : Fintype.card (Cycles m) = 4*m := by
  simp [Cycles, Nat.mul_comm]

def opposite (x : Cycles m) : Cycles m := (x.1,x.2.1,!x.2.2)

def Adj (x y : Cycles m) : Prop := x.1 = y.1 ∧ x.2.1 ≠ y.2.1

theorem Adj.symm {x y : Cycles m} (h : Adj x y) : Adj y x := ⟨h.1.symm, Ne.symm h.2⟩

theorem Adj.ne {x y : Cycles m} (h : Adj x y) : x ≠ y := fun e => h.2 (e ▸ rfl)

theorem opp_ne (x : Cycles m) : opposite x ≠ x := by
  rcases x with ⟨i,j,k⟩
  cases k <;> simp [opposite]

theorem opp_not_adj (x : Cycles m) : ¬ Adj x (opposite x) := fun h => h.2 rfl

theorem opp_adj (x z : Cycles m) : Adj (opposite x) z ↔ Adj x z := Iff.rfl

theorem Adj.opp {x y z : Cycles m} (p : Adj x z) (q : Adj y z) (h : x ≠ y) :
    y = opposite x := by
  have a := p.1.trans q.1.symm
  have c : x.2.1 = y.2.1 := by
    have r := p.2
    have s := q.2
    cases hx : x.2.1 <;> cases hy : y.2.1 <;> cases hz : z.2.1 <;> simp_all
  have d : x.2.2 ≠ y.2.2 := fun e => h (Prod.ext a (Prod.ext c e))
  exact Prod.ext a.symm (Prod.ext c.symm (by
    change y.2.2 = !x.2.2
    cases hx : x.2.2 <;> cases hy : y.2.2 <;> simp_all))

def cycle (b : ℝ) : Kernel (Cycles m) := fun x y =>
  if x = y then 0 else if Adj x y then b else 2*b

def twin (b : ℝ) : Kernel (Cycles m) := fun x y =>
  if x = y then 0 else if x.1 = y.1 ∧ x.2.2 = y.2.2 then b else 2*b

private theorem metric_aux {d : Kernel (Cycles m)} (hb : 0 < b)
    (symm : ∀ x y, d x y = d y x) (diag : ∀ x, d x x = 0)
    (sep : ∀ x y, x ≠ y → d x y = b ∨ d x y = 2*b) : BoundedMetric d (2*b) := by
  have low (x y) (h : x ≠ y) : b ≤ d x y := by rcases sep x y h with p|p <;> linarith
  have top (x y) : d x y ≤ 2*b := by
    by_cases h : x = y
    · rw [h, diag]
      positivity
    rcases sep x y h with p|p <;> linarith
  refine ⟨⟨symm, ?_, top⟩, diag, fun h => hb.trans_le (low _ _ h), ?_⟩
  · intro x y
    by_cases h : x = y
    · rw [h, diag]
    exact hb.le.trans (low _ _ h)
  intro x y z
  by_cases hx : x = z
  · rw [hx, diag, zero_add, symm]
  by_cases hy : y = z
  · rw [hy, diag, add_zero]
  linarith only [top x y, low x z hx, low y z hy]

theorem cycle_metric (hb : 0 < b) : BoundedMetric (cycle (m := m) b) (2*b) := by
  apply metric_aux hb
  · intro x y
    simp only [cycle, eq_comm (a := x), show Adj x y ↔ Adj y x from ⟨Adj.symm, Adj.symm⟩]
  · intro x
    simp [cycle]
  intro x y h
  rw [cycle, ite_eq_right h]
  split <;> simp

theorem twin_metric (hb : 0 < b) : BoundedMetric (twin (m := m) b) (2*b) := by
  apply metric_aux hb
  · intro x y
    simp only [twin, eq_comm (a := x), eq_comm (a := x.1), eq_comm (a := x.2.2)]
  · intro x
    simp [twin]
  intro x y h
  rw [twin, ite_eq_right h]
  split <;> simp

theorem twin_ultra (hb : 0 < b) : IsUltrametric (twin (m := m) b) := by
  intro x y z
  have h := twin_metric (m := m) hb
  by_cases hx : x = z
  · rw [hx, h.symm y z]
    exact le_max_right _ _
  by_cases hy : y = z
  · rw [hy]
    exact le_max_left _ _
  conv_rhs => simp only [twin, ite_eq_right hx, ite_eq_right hy]
  split
  next a =>
    split
    next c =>
      have p : x.1 = y.1 ∧ x.2.2 = y.2.2 := ⟨a.1.trans c.1.symm, a.2.trans c.2.symm⟩
      rw [max_self, twin, ite_eq_left p]
      split <;> linarith
    exact le_max_of_le_right (h.le _ _)
  exact le_max_of_le_left (h.le _ _)

def wedge (b : ℝ) (x y z : Cycles m) : ℝ :=
  if y = opposite x ∧ Adj x z then b else 0

theorem wedge_sum (b : ℝ) (x : Cycles m) : ∑ y, ∑ z, wedge b x y z = 2*b := by
  have row (y : Cycles m) : ∑ z, wedge b x y z = if y = opposite x then 2*b else 0 := by
    by_cases h : y = opposite x
    · cases p : x.2.1 <;>
        simp [wedge, h, Fintype.sum_prod_type, Adj, p,
          ite_add_ite, two_mul]
    simp [wedge, h]
  simp [row]

private theorem cycle_defect (hb : 0 < b) (x y z : Cycles m) :
    defect (fun u v => 2*b - cycle b u v) x y z = wedge b x y z := by
  have h := cycle_metric (m := m) hb
  have sim := h.complement_similar
  unfold defect wedge
  split
  next p =>
    obtain ⟨rfl, p⟩ := p
    have py := (opp_adj x z).mpr p
    simp only [cycle, ite_eq_right p.ne, ite_eq_right py.ne,
      ite_eq_right (Ne.symm (opp_ne x)), ite_eq_left p, ite_eq_left py, ite_eq_right (opp_not_adj x), min_self]
    rw [max_eq_left (by linarith)]
    ring
  next no =>
    apply max_eq_right
    apply sub_nonpos.mpr
    by_cases eq : x = y
    · subst y
      rw [min_self]
      exact (sim.le x z).trans_eq (by simp only [h.diag, sub_zero])
    by_cases xz : x = z
    · subst z
      exact (min_le_right _ _).trans_eq (sim.symm _ _)
    by_cases yz : y = z
    · subst z
      exact min_le_left _ _
    by_cases a : Adj x z
    · have n : ¬Adj y z := fun p => no ⟨a.opp p eq, a⟩
      exact (min_le_right _ _).trans (le_trans (by simp [cycle, yz, n]) (sim.nn x y))
    exact (min_le_left _ _).trans (le_trans (by simp [cycle, xz, a]) (sim.nn x y))

theorem cycle_U (hm : 0 < m) (hb : 0 < b) :
    U (uniform (Cycles m)) (cycle b) = 3*b/(8*(m:ℝ)^2) := by
  rw [triangle_average (cycle_metric hb).symm _ (2*b), uniform_hyp]
  simp only [cycle_defect hb, wedge_sum, sum_const, nsmul_eq_mul, card_univ,
    card_cycles, Nat.cast_mul, Nat.cast_ofNat]
  field_simp
  ring

end
end MeanTree.Examples
