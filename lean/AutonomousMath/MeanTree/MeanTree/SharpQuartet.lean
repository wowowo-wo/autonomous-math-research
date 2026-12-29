import MeanTree.SharpCycle

/-! # A quartet counting identity for the example

For a specified pairing, count its four possible three-vertex wedges,
discarding all repetitions, then subtract two for a full cycle.
-/

namespace MeanTree.Examples

open Finset
open scoped Classical
noncomputable section

variable {m : ℕ} {b : ℝ} {x y z r : Cycles m}

def Distinct (x y z r : Cycles m) : Prop :=
  x ≠ y ∧ x ≠ z ∧ x ≠ r ∧ y ≠ z ∧ y ≠ r ∧ z ≠ r

def face (b : ℝ) (x y z r : Cycles m) : ℝ :=
  if Distinct x y z r ∧ Adj x z ∧ Adj y z then b else 0

def whole (b : ℝ) (x y z r : Cycles m) : ℝ :=
  if Distinct x y z r ∧ Adj x z ∧ Adj y z ∧ Adj x r ∧ Adj y r then b else 0

private def count (b : ℝ) (x y z r : Cycles m) : ℝ :=
  face b x y z r + face b x y r z + face b z r x y + face b z r y x -
    2 * whole b x y z r

private def excess (d : Kernel (Cycles m)) (x y z r : Cycles m) : ℝ :=
  max (d x y + d z r - max (d x z + d y r) (d x r + d y z)) 0

private theorem swap_tail : Distinct x y z r ↔ Distinct x y r z := by
  unfold Distinct
  grind

private theorem swap_pairs : Distinct x y z r ↔ Distinct z r x y := by
  unfold Distinct
  grind

private theorem face_swap (b : ℝ) (x y z r : Cycles m) : face b x y z r = face b y x z r := by
  have e : Distinct x y z r ↔ Distinct y x z r :=
    swap_pairs.trans (swap_tail.trans swap_pairs)
  simp only [face, e, and_comm (a := Adj x z)]

private theorem adj_rev : Adj x y ↔ Adj y x := ⟨Adj.symm,Adj.symm⟩

private theorem exchange (b : ℝ) (x y z r : Cycles m) : count b x y z r = count b z r x y := by
  have e : whole b x y z r = whole b z r x y := by
    have p : (Distinct x y z r ∧ Adj x z ∧ Adj y z ∧ Adj x r ∧ Adj y r) ↔
        (Distinct z r x y ∧ Adj z x ∧ Adj r x ∧ Adj z y ∧ Adj r y) := by
      rw [swap_pairs, adj_rev (x := x) (y := z), adj_rev (x := y) (y := z),
        adj_rev (x := x) (y := r), adj_rev (x := y) (y := r)]
      grind
    simp only [whole, p]
  unfold count
  rw [e]
  ring

private theorem reverse_tail (b : ℝ) (x y z r : Cycles m) : count b x y z r = count b x y r z := by
  have e : whole b x y z r = whole b x y r z := by
    have p : (Distinct x y z r ∧ Adj x z ∧ Adj y z ∧ Adj x r ∧ Adj y r) ↔
        (Distinct x y r z ∧ Adj x r ∧ Adj y r ∧ Adj x z ∧ Adj y z) := by
      rw [swap_tail]
      grind
    simp only [whole, p]
  unfold count
  rw [e, face_swap b z r, face_swap b z r]
  ring

private theorem excess_swap {d : Kernel (Cycles m)} (sym : ∀ u v, d u v = d v u)
    (x y z r : Cycles m) : excess d x y z r = excess d x y r z := by
  unfold excess
  rw [sym z r, max_comm (d x z + d y r)]

private theorem excess_exchange {d : Kernel (Cycles m)} (sym : ∀ u v, d u v = d v u)
    (x y z r : Cycles m) : excess d x y z r = excess d z r x y := by
  unfold excess
  rw [sym z x, sym r y, sym z y, sym r x, add_comm (d z r), add_comm (d y z)]

private theorem no_repeats (d : Kernel (Cycles m)) {D : ℝ} (hd : BoundedMetric d D)
    (bad : ¬Distinct x y z r) : excess d x y z r = 0 := by
  apply max_eq_right
  apply sub_nonpos.mpr
  unfold Distinct at bad
  push Not at bad
  by_cases a : x = y
  · subst y
    rw [hd.diag, zero_add, hd.symm x z, hd.symm x r]
    exact le_max_of_le_left (hd.tri z r x)
  by_cases c : x = z
  · subst z
    rw [hd.symm y x, add_comm]
    exact le_max_right _ _
  by_cases e : x = r
  · subst r
    rw [hd.symm y x, hd.symm z x, add_comm]
    exact le_max_left _ _
  by_cases f : y = z
  · subst z
    exact le_max_left _ _
  by_cases g : y = r
  · subst r
    rw [hd.symm z y]
    exact le_max_right _ _
  have zr := bad a c e f g
  subst r
  rw [hd.diag, add_zero]
  exact le_max_of_le_left (hd.tri x y z)

private theorem wedge_excess (hb : 0 < b) (h : Distinct x y z r) (p : Adj x z)
    (q : Adj y z) : excess (cycle b) x y z r = count b x y z r := by
  have yy := p.opp q h.1
  have n : ¬Adj x y := by rw [yy]; exact opp_not_adj _
  have k : ¬Adj z r := by
    intro a
    have e := p.opp a.symm h.2.2.1
    exact h.2.2.2.2.1 (yy.trans e.symm)
  have h' := swap_tail.mp h
  have h'' := swap_pairs.mp h
  have h''' := swap_tail.mp h''
  have u : Adj y r ↔ Adj x r := by rw [yy]; exact opp_adj _ _
  unfold excess count face whole
  simp only [h, h', h'', h''', true_and, p, q, p.symm, q.symm,
    adj_rev (x := r) (y := x), adj_rev (x := r) (y := y), u, cycle, h.1, h.2.1, h.2.2.1,
    h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2, n, k, ite_true, ite_false]
  by_cases v : Adj x r <;> simp [v, add_comm (2*b) b] <;>
    rw [max_eq_left (by linarith)] <;> ring

private theorem excess_count (hb : 0 < b) (x y z r : Cycles m) :
    excess (cycle b) x y z r = count b x y z r := by
  have h := cycle_metric (m := m) hb
  have xr : Distinct x y z r ↔ Distinct z r y x := swap_pairs.trans swap_tail
  by_cases d : Distinct x y z r
  · by_cases p : Adj x z ∧ Adj y z
    · exact wedge_excess hb d p.1 p.2
    by_cases q : Adj x r ∧ Adj y r
    · rw [reverse_tail, excess_swap h.symm]
      exact wedge_excess hb (swap_tail.mp d) q.1 q.2
    by_cases u : Adj z x ∧ Adj r x
    · rw [exchange, excess_exchange h.symm]
      exact wedge_excess hb (swap_pairs.mp d) u.1 u.2
    by_cases v : Adj z y ∧ Adj r y
    · rw [exchange, excess_exchange h.symm, reverse_tail, excess_swap h.symm]
      exact wedge_excess hb (xr.mp d) v.1 v.2
    have eq : count b x y z r = 0 := by simp [count, face, whole, p, q, u, v]
    rw [eq]
    apply max_eq_right
    apply sub_nonpos.mpr
    obtain ⟨_,c,d,e,f,_⟩ := d
    have hi := add_le_add (h.le x y) (h.le z r)
    by_cases a : ¬Adj x z ∧ ¬Adj y r
    · exact le_max_of_le_left (by simpa [cycle, c, f, a.1, a.2] using hi)
    have k : ¬Adj x r ∧ ¬Adj y z := by
      rw [adj_rev (x := z) (y := x), adj_rev (x := r) (y := x)] at u
      rw [adj_rev (x := z) (y := y), adj_rev (x := r) (y := y)] at v
      grind
    exact le_max_of_le_right (by simpa [cycle, d, e, k.1, k.2] using hi)
  have a := mt swap_tail.mpr d
  have c := mt swap_pairs.mpr d
  have e := mt xr.mpr d
  rw [no_repeats _ h d]
  simp [count, face, whole, d, a, c, e]

theorem quartet_count (hb : 0 < b) (x y z r : Cycles m) :
    2*defect (productAt (cycle b) r) x y z =
    face b x y z r + face b x y r z + face b z r x y + face b z r y x -
    2 * whole b x y z r := by
  rw [prod_defect _ (cycle_metric hb).symm, (cycle_metric hb).symm z x, add_comm (cycle b y z),
    max_comm (cycle b x r + cycle b y z), mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
  exact excess_count hb x y z r

end
end MeanTree.Examples
