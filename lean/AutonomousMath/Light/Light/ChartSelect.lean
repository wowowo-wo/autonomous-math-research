import Light.ChartComparison

namespace Light.Charts
open Filter Topology Set

/-- The chosen j brackets T*r, rather than just r. -/
theorem select_scale {b r : ℕ → ℝ} (hp : ∀ j, 0 < b j)
    (hmono : Antitone b) (hb : Tendsto b atTop (𝓝 0))
    (hr : ∀ n, 0 < r n) (hz : Tendsto r atTop (𝓝 0))
    {T : ℝ} (ht : 0 < T) :
    ∃ j : ℕ → ℕ, Tendsto j atTop atTop ∧
      ∀ᶠ n in atTop, b (j n+1) ≤ T*r n ∧ T*r n ≤ b (j n) := by
  have hex (n : ℕ) : ∃ k, b k < T*r n :=
    (hb.eventually_lt_const (mul_pos ht (hr n))).exists
  let k (n : ℕ) := Nat.find (hex n)
  have hlim : Tendsto (fun n => T*r n) atTop (𝓝 0) := by
    simpa using hz.const_mul T
  have hlarge (m : ℕ) : ∀ᶠ n in atTop, m < k n := by
    filter_upwards [hlim.eventually_lt_const (hp m)] with n hn
    by_contra! h
    have hh : b (k n) < T*r n := Nat.find_spec (hex n)
    exact hn.not_ge ((hmono h).trans hh.le)
  refine ⟨fun n => k n-1,tendsto_atTop.mpr (fun m => ?_),?_⟩
  · filter_upwards [hlarge m] with n hn
    exact Nat.le_sub_one_of_lt hn
  filter_upwards [hlarge 0] with n hn
  rw [Nat.sub_add_cancel hn]
  exact ⟨(Nat.find_spec (hex n)).le,
    le_of_not_gt (Nat.find_min (hex n) (Nat.sub_lt hn Nat.one_pos))⟩

/-- Select improving charts while allowing the center to move. -/
theorem select_chart {X : Type*} [MetricSpace X] {x : ℕ → X} {o : X}
    (hx : Tendsto x atTop (𝓝 o)) {U : ℕ → Set X} (hu : ∀ i, 1 ≤ i → U i ∈ 𝓝 o)
    {j : ℕ → ℕ} (hj : Tendsto j atTop atTop) :
    ∃ m : ℕ → ℕ, Tendsto m atTop atTop ∧
      ∀ᶠ n in atTop, 1 ≤ m n ∧ m n ≤ j n ∧ x n ∈ U (m n) := by
  classical
  let m := fun n => Nat.findGreatest (fun i => x n ∈ U i) (j n)
  have h (i : ℕ) (hi : 1 ≤ i) : ∀ᶠ n in atTop, i ≤ j n ∧ x n ∈ U i :=
    (hj.eventually (eventually_ge_atTop i)).and (hx.eventually (hu i hi))
  refine ⟨m,tendsto_atTop.mpr (fun i => ?_),?_⟩
  · filter_upwards [h (max 1 i) (le_max_left _ _)] with n hn
    exact (le_max_right _ _).trans (Nat.le_findGreatest hn.1 hn.2)
  filter_upwards [h 1 le_rfl] with n hn
  exact ⟨Nat.le_findGreatest hn.1 hn.2,Nat.findGreatest_le _,Nat.findGreatest_spec (P := fun i => x n ∈ U i) hn.1 hn.2⟩
end Light.Charts
