import Exactness.Median

namespace Exactness
open Classical Finset
variable {X : Type}

theorem scale (m : X → ℝ) (hm : ∀ i, 0 ≤ m i)
    (fm : ∃ J : Finset X, ∀ i, i ∉ J → m i = 0)
    {a c : ℝ} (ha : 0 ≤ a) (hb : a < 1) (hc : 0 < c) (u : Row X) (fu : u.Finite)
    (err : X → ℝ) (he : ∀ J : Finset X, ∑ i ∈ J, err i ≤ a)
    (close : ∀ i, |c*m i - u.weight i| ≤ err i) :
    ∃ (q : Row X) (r : ℝ), q.Finite ∧ 0 < r ∧ (∀ i, q.weight i = r*m i) ∧
      ∀ (v : Row X) (_fv : v.Finite) (d : ℝ), 0 < d → ∀ e : X → ℝ,
        (∀ J : Finset X, ∑ i ∈ J, e i ≤ a) →
        (∀ i, |d*m i - v.weight i| ≤ e i) →
        ∀ i, |q.weight i - v.weight i| ≤ (e i + a*v.weight i)/(1-a) := by
  obtain ⟨I,hi⟩ := fm
  let t := ∑' i, m i
  have bound (v : Row X) (fv : v.Finite) (d : ℝ) (e : X → ℝ)
      (budget : ∀ J : Finset X, ∑ i ∈ J, e i ≤ a)
      (near : ∀ i, |d*m i - v.weight i| ≤ e i) : |d*t - 1| ≤ a := by
    obtain ⟨K,hk⟩ := fv
    let J := I ∪ K
    have zero : ∀ i, i ∉ J → m i = 0 := fun i h =>
      hi i fun h' => h (mem_union_left _ h')
    have mass := v.sum_eq J fun i h => hk i fun h' => h (mem_union_right _ h')
    unfold t
    rw [tsum_eq_sum zero, mul_sum, ← mass, ← sum_sub_distrib]
    exact (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun i _ => near i).trans (budget J))
  have ht : 0 < t := by
    have pos : 0 < c*t := by linarith [(abs_le.mp (bound u fu c err he close)).1]
    exact pos_of_mul_pos_right pos hc.le
  have total : HasSum (fun i => m i / t) 1 := by
    have sm : HasSum m t := by
      unfold t
      rw [tsum_eq_sum hi]
      exact hasSum_sum_of_ne_finset_zero hi
    simpa only [div_self ht.ne'] using sm.div_const t
  let q : Row X := ⟨fun i => m i / t, fun i => div_nonneg (hm i) ht.le, total⟩
  refine ⟨q,t⁻¹,⟨I,?_⟩,inv_pos.mpr ht,?_,?_⟩
  · intro i h
    change m i / t = 0
    rw [hi i h,zero_div]
  · intro i
    exact (div_eq_mul_inv _ _).trans (mul_comm _ _)
  intro v fv d hd e budget near i
  have b := bound v fv d e budget near
  have low : 1-a ≤ d*t := by linarith [(abs_le.mp b).1]
  have pos := mul_pos hd ht
  change |m i / t - v.weight i| ≤ _
  calc
    _ = |(d*m i - v.weight i) - (d*t-1)*v.weight i| / (d*t) := by
      rw [show m i / t - v.weight i =
        ((d*m i - v.weight i) - (d*t-1)*v.weight i) / (d*t) by field_simp; ring,
        abs_div, abs_of_pos pos]
    _ ≤ (e i + a*v.weight i) / (d*t) := by
      apply div_le_div_of_nonneg_right _ pos.le
      refine (abs_sub _ _).trans (add_le_add (near i) ?_)
      rw [abs_mul, abs_of_nonneg (v.pos i)]
      exact mul_le_mul_of_nonneg_right b (v.pos i)
    _ ≤ _ := div_le_div_of_nonneg_left
      (add_nonneg ((abs_nonneg _).trans (near i)) (mul_nonneg ha (v.pos i)))
      (sub_pos.mpr hb) low

end Exactness
