import Exactness.Atomize

namespace Exactness
open Classical Finset
noncomputable section

variable {X : Type}

def Row.charge (p : Row X) : Charge X where
  mass A := ∑' i, A.indicator p.weight i
  pos A := tsum_nonneg (Set.indicator_nonneg fun i _ => p.pos i)
  all := by rw [Set.indicator_univ,p.total.tsum_eq]
  add A B h := by
    rw [Set.indicator_union_of_disjoint h]
    exact (p.total.summable.indicator A).tsum_add (p.total.summable.indicator B)

theorem Row.full (p : Row X) (A : Set X) (h : ∀ x, x ∉ A → p.weight x = 0) :
    p.charge.mass A = 1 := by
  have e : A.indicator p.weight = p.weight := by
    funext x
    by_cases hx : x ∈ A
    · exact Set.indicator_of_mem hx _
    · exact (Set.indicator_of_notMem hx _).trans (h x hx).symm
  change ∑' i, A.indicator p.weight i = 1
  rw [e,p.total.tsum_eq]

theorem Row.finite_mass (p : Row X) (J : Finset X) :
    p.charge.mass J = ∑ i ∈ J, p.weight i := by
  change ∑' i, (J : Set X).indicator p.weight i = _
  rw [tsum_eq_sum (s := J) (fun x hx => Set.indicator_of_notMem (by exact hx) _)]
  exact sum_indicator_subset _ (Subset.refl _)

variable {p q : Row X} {δ : ℝ}

theorem Close.all (h : Close p q δ) (A : Set X) :
    p.charge.mass A ≤ q.charge.mass A + δ := by
  apply Real.tsum_le_of_sum_le (Set.indicator_nonneg fun i _ => p.pos i)
  intro J
  have e (r : Row X) : ∑ i ∈ J, A.indicator r.weight i =
      ∑ i ∈ J with i ∈ A, r.weight i := by
    rw [sum_filter]
    exact sum_congr rfl fun i _ => by by_cases hi : i ∈ A <;> simp [hi]
  rw [e]
  apply (h _).trans
  rw [← e q]
  exact add_le_add_left ((q.total.summable.indicator A).sum_le_tsum J
    (fun i _ => Set.indicator_nonneg (fun j _ => q.pos j) i)) _

private theorem diff_mass (p q : Row X) (A : Set X) :
    (∑' i, A.indicator (p.weight - q.weight) i) = p.charge.mass A - q.charge.mass A := by
  change (∑' i, A.indicator (fun x => p.weight x - q.weight x) i) = _
  rw [Set.indicator_sub]
  exact (p.total.summable.indicator A).tsum_sub (q.total.summable.indicator A)

private theorem l1_eq (p q : Row X) :
    (∑' i, |p.weight i - q.weight i|) =
      2 * (p.charge.mass {i | q.weight i ≤ p.weight i} -
        q.charge.mass {i | q.weight i ≤ p.weight i}) := by
  let A := {i | q.weight i ≤ p.weight i}
  let f := p.weight - q.weight
  have sm : Summable f := p.total.summable.sub q.total.summable
  have zero : ∑' i, f i = 0 := by
    exact (p.total.sub q.total).tsum_eq.trans (sub_self _)
  have eq (i : X) : |p.weight i - q.weight i| = 2 * A.indicator f i - f i := by
    by_cases h : i ∈ A
    · rw [Set.indicator_of_mem h,abs_of_nonneg (sub_nonneg.mpr h),two_mul,add_sub_cancel_right]
      rfl
    · rw [Set.indicator_of_notMem h,abs_of_neg (sub_neg.mpr (lt_of_not_ge h)),mul_zero,zero_sub]
      rfl
  simp_rw [eq]
  rw [((sm.indicator A).mul_left 2).tsum_sub sm,(sm.indicator A).tsum_mul_left,
    zero,sub_zero,← diff_mass]

theorem Close.l1 (h : Close p q δ) : ∑' i, |p.weight i - q.weight i| ≤ 2*δ := by
  rw [l1_eq]
  exact mul_le_mul_of_nonneg_left (sub_le_iff_le_add'.mpr (h.all _)) (by norm_num)

theorem Close.of_l1 (h : ∑' i, |p.weight i - q.weight i| ≤ 2*δ) : Close p q δ := by
  rw [l1_eq] at h
  intro J
  rw [← p.finite_mass,← q.finite_mass,← sub_le_iff_le_add',← diff_mass]
  let A := {i | q.weight i ≤ p.weight i}
  have bound : p.charge.mass A - q.charge.mass A ≤ δ := by linarith
  rw [← diff_mass] at bound
  have sm : Summable (p.weight - q.weight) := p.total.summable.sub q.total.summable
  apply le_trans _ bound
  apply (sm.indicator (J : Set X)).tsum_le_tsum _ (sm.indicator A)
  intro i
  by_cases a : i ∈ A
  · rw [Set.indicator_of_mem a]
    by_cases b : i ∈ (J : Set X)
    · rw [Set.indicator_of_mem b]
    · rw [Set.indicator_of_notMem b]
      exact sub_nonneg.mpr a
  · rw [Set.indicator_of_notMem a]
    by_cases b : i ∈ (J : Set X)
    · rw [Set.indicator_of_mem b]
      exact sub_nonpos.mpr (le_of_not_ge a)
    · rw [Set.indicator_of_notMem b]

end
end Exactness
