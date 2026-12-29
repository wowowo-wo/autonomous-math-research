import IntervalLink.MassGrid

/-!
# The small-stretch bound for interval single linkage

At grid level `j`, the count is bounded by differences of log ball sizes
between levels `j` and `j + K`. Summing leaves only `K` terminal terms at
each vertex, independently of the number of scales in the metric.
-/

open Finset Real
namespace IntervalLink
namespace Mass

private theorem telescope (f : ℕ → ℝ) (b : ℝ) (lo : ∀ i, 0 ≤ f i)
    (hi : ∀ i, f i ≤ b) (J K : ℕ) :
    (∑ i ∈ range J, (f (i + K) - f i)) ≤ K * b := by
  have eq := (sum_range_add f J K).symm.trans
    ((congrArg (fun m => ∑ i ∈ range m, f i) (Nat.add_comm J K)).trans (sum_range_add f K J))
  have start : 0 ≤ ∑ i ∈ range K, f i := sum_nonneg (fun i _ => lo i)
  have last : (∑ i ∈ range K, f (J + i)) ≤ K * b := by
    simpa only [sum_const, card_range, nsmul_eq_mul] using
      (sum_le_sum (s := range K) (fun i _ => hi (J + i)))
  rw [sum_sub_distrib]
  simp_rw [Nat.add_comm _ K]
  linarith only [eq, start, last]

variable {V : Type*} [Fintype V] [LinearOrder V] {d : V → V → ℝ} {s q : ℝ}

theorem grid_bound (hd : Metric d) (hq : 1 < q) (h2 : q ≤ 2) (hs : 0 < s)
    (J K : ℕ) (hk : 10 * log (100 * Fintype.card V) ≤ q^K) :
    ((grid d s q J).card : ℝ) ≤ 10 * (Fintype.card V : ℝ) * log (Fintype.card V) * K := by
  have q0 := zero_lt_one.trans hq
  let f := fun x j => log (size d x (s * q^(j : ℕ) / 10))
  have level (j : ℕ) :
      ((retained d q (s * q^j)).card : ℝ) ≤ 10 * ∑ x : V, (f x (j + K) - f x j) := by
    have t := mul_pos hs (pow_pos q0 j)
    have hr : s * q^j / 10 ≤ s * q^(j + K) / 10 :=
      div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hq.le (Nat.le_add_right j K)) hs.le)
        (by norm_num)
    have far : log (100 * Fintype.card V) * (s * q^j) ≤ s * q^(j + K) / 10 := by
      rw [pow_add]
      linarith only [mul_le_mul_of_nonneg_left hk t.le]
    exact (Nat.cast_le.mpr (card_le_card (retained_sub hd h2 t))).trans (layer_bound hd t hr far)
  have vertex (x : V) :
      (∑ j ∈ range J, (f x (j + K) - f x j)) ≤ K * log (Fintype.card V) := by
    apply telescope
    · intro i
      exact Real.log_nonneg (size_one hd (by positivity) x)
    · intro i
      have one := size_one hd (by positivity : 0 ≤ s * q^i / 10) x
      exact Real.log_le_log (zero_lt_one.trans_le one) (size_top _ _ _)
  calc
    _ ≤ ((∑ j ∈ range J, (retained d q (s * q^j)).card : ℕ) : ℝ) :=
      Nat.cast_le.mpr card_biUnion_le
    _ ≤ ∑ j ∈ range J, 10 * ∑ x : V, (f x (j + K) - f x j) := by
      rw [Nat.cast_sum]
      exact sum_le_sum (fun j _ => level j)
    _ ≤ 10 * ∑ _x : V, (K : ℝ) * log (Fintype.card V) := by
      rw [← mul_sum, sum_comm]
      exact mul_le_mul_of_nonneg_left (sum_le_sum fun x _ => vertex x) (by norm_num)
    _ = _ := by
      rw [sum_const, card_univ, nsmul_eq_mul]
      ring

theorem ceiling (n : ℕ) (hq : 1 < q) :
    10 * log (100 * n) ≤ q^⌈log (10 * log (100 * n)) / log q⌉₊ := by
  have pos := zero_lt_one.trans hq
  rcases le_or_gt (10 * log (100 * n)) 0 with h | h
  · exact h.trans (pow_pos pos _).le
  apply (Real.log_le_log_iff h (pow_pos pos _)).mp
  rw [Real.log_pow]
  exact (div_le_iff₀ (Real.log_pos hq)).mp (Nat.le_ceil _)

end Mass

/-- The edge count for all intervals when the stretch lies in `(1,2]`.
The leading constant and the logarithmic scale window are explicit. -/
theorem small_stretch (V : Type*) [Fintype V] [LinearOrder V]
    (d : V → V → ℝ) (hd : Metric d) (q : ℝ) (hq : 1 < q) (h2 : q ≤ 2)
    (hn : 2 ≤ Fintype.card V) :
    ∃ E : Finset (V × V), Serves d E q ∧
      (E.card : ℝ) ≤ 10 * (Fintype.card V : ℝ) * log (Fintype.card V) *
        ⌈log (10 * log (100 * Fintype.card V)) / log q⌉₊ := by
  obtain ⟨s, hs, J, cover⟩ := Mass.grid_range hd hq hn
  exact ⟨Mass.grid d s q (J + 1), Mass.grid_serves hd hq hs cover,
    Mass.grid_bound hd hq h2 hs _ _ (Mass.ceiling _ hq)⟩

end IntervalLink
