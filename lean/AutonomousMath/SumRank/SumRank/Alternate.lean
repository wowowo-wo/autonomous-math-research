import SumRank.Best

/-! # Alternation in a best nonidentity assignment -/


namespace SumRank
noncomputable section
open Finset Equiv

variable {n : ℕ} {A : Fin n → Fin n → ℝ} {B : ℝ}

def turn (A : Fin n → Fin n → ℝ) (i j k : Fin n) := A i j + A j k - A j j - A i k

theorem skip {p : Perm (Fin n)} (maxp : ∀ q : Perm (Fin n), q ≠ 1 → score A q ≤ score A p)
    (i : Fin n) (moved : i ≠ p i) (k : p (p i) ≠ i) : 0 ≤ turn A i (p i) (p (p i)) := by
  have ne : p * swap i (p i) ≠ 1 := by
    intro h
    have t := Equiv.congr_fun h i
    rw [Perm.mul_apply, swap_apply_left, Perm.one_apply] at t
    exact k t
  have ex := exchange A p moved
  have upper := maxp _ ne
  unfold turn
  linarith

theorem pair_score (A : Fin n → Fin n → ℝ) (p : Perm (Fin n))
    (up : ∀ i, i < p i → p (p i) < p i)
    (down : ∀ i, p i < i → p i < p (p i)) :
    score A 1 - score A p =
    ∑ i, if p i < i then (A i i - A i (p i)) + (A (p i) (p i) - A (p i) (p (p i))) else 0 := by
  let u (i : Fin n) := if i < p i then A i i - A i (p i) else 0
  have e (i : Fin n) :
      (if p i < i then (A i i - A i (p i)) + (A (p i) (p i) - A (p i) (p (p i))) else 0) =
        (A i i - A i (p i)) - u i + u (p i) := by
    rcases lt_trichotomy i (p i) with lt|eq|gt
    · simp [u,lt,lt.not_gt,(up i lt).not_gt]
    · simp [u,←eq]
    · simp [u,gt,gt.not_gt,down i gt]
  simp_rw [e]
  rw [sum_add_distrib, sum_sub_distrib, Equiv.sum_comp p u, sub_add_cancel, sum_sub_distrib]
  rfl

theorem alternating (nn : 0 ≤ B)
    (inc : ∀ i j k, i < j → j < k → turn A i j k < 0)
    (dec : ∀ i j k, k < j → j < i → turn A i j k < 0)
    (price : ∀ i j k, j < i → j < k → B < A i i - A i j + (A j j - A j k)) :
    Gap A B := by
  intro p hp
  change B < score A 1 - score A p
  obtain ⟨q,hq,hpq,m⟩ := best A p hp
  have up (i : Fin n) (h : i < q i) : q (q i) < q i := by
    by_contra bad
    have s := lt_of_le_of_ne (le_of_not_gt bad) (q.injective.ne h.ne)
    exact (inc i _ _ h s).not_ge (skip m i h.ne (h.trans s).ne')
  have down (i : Fin n) (h : q i < i) : q i < q (q i) := by
    by_contra bad
    have s := lt_of_le_of_ne (le_of_not_gt bad) (q.injective.ne h.ne)
    exact (dec i _ _ s h).not_ge (skip m i h.ne' (s.trans h).ne)
  refine lt_of_lt_of_le ?_ (sub_le_sub_left hpq _)
  rw [pair_score A q up down]
  obtain ⟨i,lt⟩ := descent q hq
  refine lt_of_lt_of_le ?_ (single_le_sum (fun j _ => ?_) (mem_univ i))
  · simp only [ite_eq_left lt]
    exact price _ _ _ lt (down _ lt)
  · split
    · next s => exact nn.trans (price _ _ _ s (down _ s)).le
    exact le_rfl

end
end SumRank
