import Light.TwinPatches
import Light.TwinApprox

namespace Light.Twin
open Set Metric Filter
variable {D Y Z : Type*} [MetricSpace D] [MetricSpace Y] [MetricSpace Z]
  {f : D → Y} {L : ℝ} {z : Y} {o : Z}

/-- Carry samples at a prescribed precision, choosing the common
modeling index after both the scale sequence and the model are given. -/
theorem carry_row {r : ℕ → ℝ} (hr : ∀ i, 0 < r i) {a : ℕ → Y}
    (ha : ∀ i, dist (a i) z < r i / ((i:ℝ)+1))
    (hw : ∀ i : ℕ, Samples f L (1/((i:ℝ)+1)) (r i) (a i))
    (good : ∀ e : ℝ, 0 < e → ∃ᶠ i in atTop, Models z o L (r i) e)
    {e : ℝ} (ep : 0 < e) (es : e ≤ 1) :
    ∃ t : ℝ, ∃ q : Interval → D, ∃ B : Z, ∃ v : Interval → Z, 0 < t ∧
      (dist o B ≤ L+2 ∧ ∀ s, dist o (v s) ≤ dist o B/2 + 4*e ∧
        dist (v s) B ≤ dist o B/2 + 4*e) ∧
      (∀ s u, |dist (v s) (v u) - dist (f (q s)) (f (q u))/t| < e) ∧
      ∀ s u, |dist (q s) (q u)/t - dist s u| ≤ 2*e := by
  obtain ⟨i,m,hi⟩ := ((good e ep).and_eventually
    (tendsto_one_div_add_atTop_nhds_zero_nat.eventually_lt_const ep)).exists
  obtain ⟨K,hk,kl,b,q,lo,up,cap,ds⟩ := hw i
  have ne : dist (a i) z < e*r i := by
    have step := mul_le_mul_of_nonneg_right hi.le (hr i).le
    rw [one_div,inv_mul_eq_div] at step
    exact (ha i).trans_le step
  have low : (K-e)*r i < dist (a i) b :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_right (sub_le_sub_left hi.le K) (hr i).le) lo
  obtain ⟨B,v,bv,g⟩ := model_curve q hk kl ep es (hr i) ne low up cap m
  exact ⟨_,q,B,v,hr i,bv,g,fun s u =>
    (ds s u).trans (mul_le_mul_of_nonneg_left hi.le (by norm_num))⟩

end Light.Twin
