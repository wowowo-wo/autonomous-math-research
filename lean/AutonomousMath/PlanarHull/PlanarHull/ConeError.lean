import PlanarHull.ConeSpace

/-! # Sublinear metric distortion disappears under rescaling -/

namespace PlanarHull
open Filter Topology
variable {ω : ℕ → ℝ} {w : ℤ → ℕ}

/-- The integer arguments need not go to infinity. Absorb the exceptional
initial segment of the error estimate into one additive constant. -/
private theorem affine (sub : Tendsto (fun k : ℕ => ω k / (k:ℝ)) atTop (𝓝 0))
    {ε : ℝ} (he : 0 < ε) : ∃ C : ℝ, ∀ k : ℕ, 1 + ω k ≤ C + ε*k := by
  obtain ⟨K,hK⟩ := eventually_atTop.1 (sub.eventually (eventually_lt_nhds he))
  have bounded (j : ℕ) : ∃ C : ℝ, 1 ≤ C ∧ ∀ k ≤ j, 1 + ω k ≤ C := by
    induction j with
    | zero =>
      exact ⟨max 1 (1 + ω 0), le_max_left _ _, fun k hk =>
        Nat.eq_zero_of_le_zero hk ▸ le_max_right _ _⟩
    | succ i ih =>
      obtain ⟨C,one,ok⟩ := ih
      refine ⟨max C (1 + ω (i+1)),one.trans (le_max_left _ _),?_⟩
      intro k hk
      rcases Nat.eq_or_lt_of_le hk with rfl | lt
      · exact le_max_right _ _
      exact (ok k (by omega)).trans (le_max_left _ _)
  obtain ⟨C,one,ok⟩ := bounded K
  refine ⟨C,fun k => ?_⟩
  rcases le_or_gt k K with small | large
  · exact (ok k small).trans (le_add_of_nonneg_right (mul_nonneg he.le (Nat.cast_nonneg _)))
  have pk : (0:ℝ) < k := Nat.cast_pos.mpr (by omega)
  exact add_le_add one ((div_lt_iff₀ pk).mp (hK k large.le)).le

/-- A converging rescaled Manhattan distance has the same limit for the
subdivided grid, even when the unscaled pair distances stay bounded. -/
theorem rescaled_distance
    (sub : Tendsto (fun k : ℕ => ω k / (k:ℝ)) atTop (𝓝 0))
    (upper : ∀ p q : Pt, dist w p q ≤ (man p q : ℝ) + 1 + ω (man p q))
    (D : ConeData Pt) {p q : ℕ → Pt} {a : ℝ}
    (lim : Tendsto (fun n => (man (p n) (q n) : ℝ) / D.scale n) (D.ultra : Filter ℕ) (𝓝 a)) :
    Tendsto (fun n => dist w (p n) (q n) / D.scale n) (D.ultra : Filter ℕ) (𝓝 a) := by
  refine tendsto_order.2 ⟨?_,?_⟩
  · intro b hb
    filter_upwards [lim.eventually (eventually_gt_nhds hb)] with n hn
    exact hn.trans_le (div_le_div_of_nonneg_right (dist_ge ..) (D.pos n).le)
  intro b hb
  let ε := (b-a)/(|a|+1)
  have den : 0 < |a|+1 := by positivity
  have he : 0 < ε := div_pos (sub_pos.mpr hb) den
  have small : a + 0 + ε*a < b := by
    have one : ε*(|a|+1) = b-a := div_mul_cancel₀ _ den.ne'
    linarith [mul_le_mul_of_nonneg_left (le_abs_self a) he.le]
  obtain ⟨C,hc⟩ := affine sub he
  have t := (tendsto_const_nhds (x := C)).div_atTop (D.grows.mono_left D.free)
  filter_upwards [((lim.add t).add (lim.const_mul ε)).eventually
    (eventually_lt_nhds small)] with n hn
  refine lt_of_le_of_lt ?_ hn
  rw [← mul_div_assoc, ← add_div, ← add_div]
  refine div_le_div_of_nonneg_right ?_ (D.pos n).le
  linarith only [upper (p n) (q n), hc (man (p n) (q n))]

end PlanarHull
