import Exactness.Deviation

namespace Exactness
open Classical Finset
variable {X : Type}

theorem Close.partial {p q : Row X} {δ : ℝ} (h : Close p q δ) (J : Finset X) :
    ∑ i ∈ J, |p.weight i - q.weight i| ≤ 2*δ := by
  have sm : Summable (fun i => |p.weight i - q.weight i|) :=
    (p.total.summable.sub q.total.summable).abs
  exact (sm.sum_le_tsum J (fun _ _ => abs_nonneg _)).trans h.l1

theorem envelope {Y : Type} (u : X → Row Y) (p : Row X) (v : Row Y) (fp : p.Finite) (a : ℝ)
    (hu : ∀ z, p.weight z ≠ 0 → Close (u z) v (3*a/16)) :
    ∃ e : Y → ℝ, (∀ i, 0 ≤ e i) ∧ (∀ I : Finset Y, ∑ i ∈ I, e i ≤ a) ∧
      ∀ q : Row X, Close q p (1/8) → ∀ i m,
        1/2 ≤ q.charge.mass {z | (u z).weight i ≤ m} →
        1/2 ≤ q.charge.mass {z | m ≤ (u z).weight i} →
        |m - v.weight i| ≤ e i := by
  obtain ⟨J,hj⟩ := fp
  refine ⟨fun i => 8/3 * ∑ z ∈ J, p.weight z * |(u z).weight i - v.weight i|,?_,?_,?_⟩
  · exact fun _ => mul_nonneg (by norm_num)
      (sum_nonneg fun z _ => mul_nonneg (p.pos z) (abs_nonneg _))
  · intro I
    rw [← mul_sum,sum_comm]
    have aux : (∑ z ∈ J, ∑ i ∈ I, p.weight z * |(u z).weight i - v.weight i|) ≤
        ∑ z ∈ J, p.weight z * (2 * (3*a/16)) := by
      apply sum_le_sum
      intro z _
      rw [← mul_sum]
      by_cases hz : p.weight z = 0
      · simp [hz]
      exact mul_le_mul_of_nonneg_left ((hu z hz).partial I) (p.pos z)
    rw [← sum_mul,p.sum_eq J hj] at aux
    linarith
  exact fun q b i m => deviation J hj b (fun z => (u z).weight i) (v.weight i) m

end Exactness
