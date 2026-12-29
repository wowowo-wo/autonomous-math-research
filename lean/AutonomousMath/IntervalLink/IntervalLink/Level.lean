import IntervalLink.Scale

/-! # A displacement increasing the tail sum is one forward move -/
namespace IntervalLink.Word
open Finset

variable {L d M : ℕ} {x y u v : Word L d M} {a : Fin (2*d) → ℕ}
  {l : Fin L} {s : Fin (2*d)} {z : Coeff L d}

def tail (x : Word L d M) (s : Fin (2*d)) : ℤ := ∑ j ∈ univ.filter (s ≤ ·), (x.bit j : ℤ)

theorem short_level (h : bill price z l ≤ 2 * price l s) :
    (∑ j, (z l j).natAbs * (base d + extra j)) ≤ 2 * (base d + extra s) := by
  apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (a := 4) (n := l.val) (by decide))
  rw [mul_sum, mul_left_comm (4^l.val) 2]
  simpa only [bill,price,mul_left_comm (4^l.val)] using h

theorem short_norm (h : bill price z l ≤ 2 * price l s) :
    (∑ j, |z l j|) ≤ 2 := by
  have e : (∑ j, (z l j).natAbs) * base d < 3 * base d := by
    rw [sum_mul]
    refine lt_of_le_of_lt (le_trans ?_ (short_level h)) ?_
    · exact sum_le_sum fun j _ => Nat.mul_le_mul_left _ (Nat.le_add_right _ _)
    · have := extra_lt s
      omega
  have t : (∑ j, (z l j).natAbs) ≤ 2 := by
    have := Nat.lt_of_mul_lt_mul_right e
    omega
  simpa using Int.ofNat_le.mpr t

theorem exclude_low (h : bill price z l ≤ 2 * price l s)
    {j : Fin (2*d)} (hj : s ≤ j) (e : 0 < z l j) {i : Fin (2*d)} (hi : i < s) :
    z l i = 0 := by
  by_contra b
  have m : (z l i).natAbs * (base d + extra i) + (z l j).natAbs * (base d + extra j) ≤
      2 * (base d + extra s) := by
    apply le_trans _ (short_level h)
    have := sum_le_sum_of_subset (f := fun k => (z l k).natAbs * (base d + extra k))
      (subset_univ ({i,j} : Finset (Fin (2*d))))
    simpa only [sum_pair (hi.trans_le hj).ne] using this
  have f := (Nat.add_le_add (Nat.le_mul_of_pos_left _ (Int.natAbs_pos.mpr b))
    (Nat.le_mul_of_pos_left _ (Int.natAbs_pos.mpr e.ne'))).trans m
  have := extra_gap hi
  omega

theorem one_forward (g : Diff a u v z) (h : bill price z l ≤ 2 * price l s)
    (inc : 0 < ∑ j ∈ univ.filter (s ≤ ·), z l j) :
    ∃ j, s ≤ j ∧ ∀ i, z l i = if i = j then 1 else 0 := by
  obtain ⟨j,hj,e⟩ : ∃ j ∈ univ.filter (s ≤ ·), 0 < z l j := by
    by_contra! h
    exact (not_le.mpr inc) (sum_nonpos h)
  have hj := (mem_filter.mp hj).2
  have t : (∑ i, z l i) = 1 := by
    have eq : (∑ i ∈ univ.filter (s ≤ ·), z l i) = (∑ i, z l i) := by
      apply sum_subset (subset_univ _)
      intro i _ hi
      exact exclude_low h hj e (lt_of_not_ge fun hi' => hi (mem_filter.mpr ⟨mem_univ _,hi'⟩))
    rw [eq] at inc
    have := g.sign l
    unfold side at this
    split_ifs at this <;> omega
  have pos (i) : 0 ≤ z l i := by
    have g' := single_le_sum (f := fun k => |z l k| - z l k)
      (fun k _ => sub_nonneg.mpr (le_abs_self _)) (mem_univ i)
    rw [sum_sub_distrib,t] at g'
    have := short_norm h
    have := neg_le_abs (z l i)
    omega
  have ez : z l j = 1 := by
    have := (single_le_sum (f := z l) (fun i _ => pos i) (mem_univ j)).trans_eq t
    omega
  refine ⟨j,hj,fun i => ?_⟩
  split
  · next eq => exact eq.symm ▸ ez
  · next ne =>
      have f := sum_le_sum_of_subset_of_nonneg (f := z l)
        (subset_univ ({i,j} : Finset (Fin (2*d)))) (fun k _ _ => pos k)
      rw [sum_pair ne,t] at f
      have := pos i
      omega

end IntervalLink.Word
