import Exactness.Median

namespace Exactness
open Classical
variable {X : Type}

def Flat (p : Row X) (c : ℝ) :=
  p.Finite ∧ 0 < c ∧ ∀ i, p.weight i = 0 ∨ p.weight i = c

theorem Flat.compare {p q : Row X} {c d δ : ℝ} (hp : Flat p c) (hq : Flat q d)
    (b : Close p q δ) (_b' : Close q p δ) (hd : δ ≤ 1/2) : c ≤ 2*d := by
  obtain ⟨I, hi⟩ := hp.1
  let J := I.filter fun i => p.weight i ≠ 0
  have mass : ∑ i ∈ J, p.weight i = 1 := by
    apply p.sum_eq
    intro i h
    by_contra ne
    exact h (Finset.mem_filter.mpr ⟨Classical.byContradiction fun hn => ne (hi i hn), ne⟩)
  have low : 1/2 ≤ ∑ i ∈ J, q.weight i := by
    linarith [b J]
  have le : c * (∑ i ∈ J, q.weight i) ≤ d * (∑ i ∈ J, p.weight i) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i h
    rw [(hp.2.2 i).resolve_left (Finset.mem_filter.mp h).2, mul_comm d]
    apply mul_le_mul_of_nonneg_left _ hp.2.1.le
    rcases hq.2.2 i with hz | he
    · exact hz.le.trans hq.2.1.le
    · exact he.le
  rw [mass, mul_one] at le
  linarith [(mul_le_mul_of_nonneg_left low hp.2.1.le).trans le]

theorem Flat.round {p q : Row X} {c d : ℝ} (hp : Flat p c) (hq : Flat q d)
    (h : c ≤ 2*d) (i : X) :
    |(if q.weight i = 0 then 0 else c) - p.weight i| ≤ 2*|q.weight i - p.weight i| := by
  split
  next hz =>
    rw [hz]
    linarith [abs_nonneg (0 - p.weight i)]
  next hn =>
    rw [(hq.2.2 i).resolve_left hn]
    rcases hp.2.2 i with hz | he
    · rw [hz, sub_zero, sub_zero, abs_of_pos hp.2.1, abs_of_pos hq.2.1]
      exact h
    · rw [he, sub_self, abs_zero]
      exact mul_nonneg (by norm_num) (abs_nonneg _)

end Exactness
