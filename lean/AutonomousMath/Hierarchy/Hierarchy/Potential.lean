import Hierarchy.Region

/-!
# A potential for weighted label costs

`M N` is the retained label mass. For each threshold `t`, `p N t` bounds
the stable mass attainable with component weights at most `t`. The potential
sums these bounds over 317 consecutive scales. A balanced deletion shifts the
scales by one, so its price can be paid from the difference of the two end terms.
-/

namespace Hierarchy

open Finset

variable {V : Type*}

/-- Budget at a component weight bound `m`. -/
noncomputable def budget (M : Finset V → ℝ) (p : Finset V → ℝ → ℝ)
    (N : Finset V) (m : ℝ) : ℝ :=
  M N + 64 * ∑ j ∈ range 317, p N (m * (99 / 100 : ℝ)^j)

variable {M : Finset V → ℝ} {p : Finset V → ℝ → ℝ}
  {N A B U : Finset V} {m a b x : ℝ}

theorem budget_le (hp : ∀ t, p N t ≤ M N) :
    budget M p N m ≤ 20289 * M N := by
  have h := sum_le_card_nsmul (range 317) (fun j => p N (m * (99 / 100 : ℝ)^j))
    (M N) (fun _ _ => hp _)
  rw [card_range, nsmul_eq_mul] at h
  norm_num only [Nat.cast_ofNat] at h
  unfold budget
  linarith only [h]

theorem budget_nonneg (hm : 0 ≤ M N) (hp : ∀ t, 0 ≤ p N t) :
    0 ≤ budget M p N m :=
  add_nonneg hm (mul_nonneg (by norm_num) (sum_nonneg fun _ _ => hp _))

/-- Add the budgets of two separate subproblems at their own scales. -/
theorem budget_split (ha : a ≤ m) (hb : b ≤ m) (hm : M A + M B ≤ M N)
    (hp : ∀ t u v, u ≤ t → v ≤ t → p A u + p B v ≤ p N t) :
    budget M p A a + budget M p B b ≤ budget M p N m := by
  have h : (∑ j ∈ range 317, p A (a * (99 / 100 : ℝ)^j)) +
      (∑ j ∈ range 317, p B (b * (99 / 100 : ℝ)^j)) ≤
      ∑ j ∈ range 317, p N (m * (99 / 100 : ℝ)^j) := by
    rw [← sum_add_distrib]
    apply sum_le_sum
    intro j _
    have hn : 0 ≤ (99 / 100 : ℝ)^j := pow_nonneg (by norm_num) _
    exact hp _ _ _ (mul_le_mul_of_nonneg_right ha hn) (mul_le_mul_of_nonneg_right hb hn)
  unfold budget
  linarith only [hm, h]

/-- A deletion paid from the immediate loss need not change the scale. -/
theorem budget_paid (hx : x + M U ≤ M N) (hp : ∀ t, p U t ≤ p N t) :
    x + budget M p U m ≤ budget M p N m := by
  unfold budget
  rw [← add_assoc]
  exact add_le_add hx (mul_le_mul_of_nonneg_left (sum_le_sum fun _ _ => hp _) (by norm_num))

/-- Moving down one scale replaces the initial term by the term at depth 317. -/
theorem budget_balanced (h : M U ≤ M N) (hp : ∀ t, p U t ≤ p N t)
    (h0 : p N m = M N) (hcut : x ≤ 64 * (M N - p N (m * (99 / 100 : ℝ)^317))) :
    x + budget M p U (m * (99 / 100 : ℝ)) ≤ budget M p N m := by
  let f (j : ℕ) := p N (m * (99 / 100 : ℝ)^j)
  have hshift : (∑ j ∈ range 317, f (j + 1)) + M N =
      (∑ j ∈ range 317, f j) + p N (m * (99 / 100 : ℝ)^317) := by
    have hf : f 0 = M N := by simp [f, h0]
    have he := (sum_range_succ' f 317).symm.trans (sum_range_succ f 317)
    rw [hf] at he
    exact he
  have hsum : (∑ j ∈ range 317, p U (m * (99 / 100 : ℝ) * (99 / 100 : ℝ)^j)) ≤
      ∑ j ∈ range 317, f (j + 1) := by
    apply sum_le_sum
    intro j _
    unfold f
    rw [pow_succ', ← mul_assoc]
    exact hp _
  unfold budget
  unfold f at hshift hsum
  linarith only [h, hshift, hsum, hcut]

set_option exponentiation.threshold 317 in
/-- After 317 balanced deletions the remaining weight is at most a twenty-fourth. -/
theorem shrink_317 (hm : 0 ≤ m) : m * (99 / 100 : ℝ)^317 ≤ m / 24 := by
  have h : (99 / 100 : ℝ)^317 ≤ 1 / 24 := by norm_num
  exact (mul_le_mul_of_nonneg_left h hm).trans_eq (by rw [← mul_div_assoc, mul_one])

end Hierarchy
