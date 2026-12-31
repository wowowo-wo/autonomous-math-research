import Exactness.Median

namespace Exactness
open Classical Finset
noncomputable section

variable {X : Type} {p q : Row X}

theorem deviation (J : Finset X) (hj : ∀ z, z ∉ J → p.weight z = 0)
    (b : Close q p (1/8)) (f : X → ℝ) (c m : ℝ)
    (lo : 1/2 ≤ q.charge.mass {z | f z ≤ m}) (hi : 1/2 ≤ q.charge.mass {z | m ≤ f z}) :
    |m-c| ≤ 8/3 * ∑ z ∈ J, p.weight z * |f z-c| := by
  let A := {z | |m-c| ≤ |f z-c|}
  have h : 1/2 ≤ q.charge.mass A := by
    rcases le_total c m with l|l
    · apply hi.trans
      apply q.charge.mono
      intro z hz
      change m ≤ f z at hz
      change |m-c| ≤ |f z-c|
      rw [abs_of_nonneg (sub_nonneg.mpr l)]
      exact (by linarith : m-c ≤ f z-c).trans (le_abs_self _)
    apply lo.trans
    apply q.charge.mono
    intro z hz
    change f z ≤ m at hz
    change |m-c| ≤ |f z-c|
    rw [abs_of_nonpos (sub_nonpos.mpr l)]
    exact le_trans (by linarith : -(m-c) ≤ -(f z-c)) (neg_le_abs _)
  have h' : 3/8 ≤ p.charge.mass A := by linarith [b.all A]
  have e : p.charge.mass A = ∑ z ∈ J, A.indicator p.weight z := by
    change ∑' z, A.indicator p.weight z = _
    apply tsum_eq_sum
    intro z hz
    by_cases hz' : z ∈ A <;> simp [hz',hj z hz]
  have aux := mul_le_mul_of_nonneg_right h' (abs_nonneg (m-c))
  rw [e,sum_mul] at aux
  have fin : 3/8 * |m-c| ≤ ∑ z ∈ J, p.weight z * |f z-c| := by
    apply aux.trans
    apply sum_le_sum
    intro z _
    by_cases hz : z ∈ A
    · rw [Set.indicator_of_mem hz]
      exact mul_le_mul_of_nonneg_left hz (p.pos _)
    rw [Set.indicator_of_notMem hz,zero_mul]
    exact mul_nonneg (p.pos _) (abs_nonneg _)
  linarith

end
end Exactness
