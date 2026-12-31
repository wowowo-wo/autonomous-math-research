import Light.NetPaths

namespace Light
open UniformSpace Set
variable {X : Type*} [MetricSpace X]

namespace Nets
/-- Clipping the discrete time at the last vertex never increases the
distortion. At the final time there may still be a short piece to walk. -/
theorem paths_of_walk (x y : X) (ε : ℝ)
    (n : ℕ) (f : ℕ → X) (r : ℝ) (hr : 0 < r) (hr' : r ≤ ε/8)
    (hx : dist x (f 0) ≤ ε/8) (hy : dist (f n) y ≤ ε/8)
    (step : ∀ i < n, dist (f i) (f (i+1)) ≤ r)
    (len : (n:ℝ)*r ≤ dist (f 0) (f n) + ε/8) :
    (paths x y ε).Nonempty := by
  let k := fun t : ℝ => min ⌊t / r⌋₊ n
  have kn (t : ℝ) : k t ≤ n := min_le_right _ _
  have ky (t : ℝ) : k t = n ∨ t ≤ (k t : ℝ)*r + r := by
    by_cases h : n ≤ ⌊t/r⌋₊
    · exact Or.inl (min_eq_right h)
    right
    unfold k
    rw [min_eq_left (le_of_not_ge h)]
    linarith [(div_lt_iff₀ hr).mp (Nat.lt_floor_add_one (t/r))]
  refine ⟨fun t => f (k t),⟨?_,?_⟩,?_⟩
  · change dist x (f (k 0)) ≤ ε
    have hk : k 0 = 0 := by simp [k]
    rw [hk]
    linarith
  · let D := dist x y
    change dist (f (k D)) y ≤ ε
    rcases ky D with e|e
    · rw [e]; linarith
    have bd : dist (f 0) (f n) ≤ ε/8 + D + ε/8 := by
      apply (dist_triangle4 (f 0) x y (f n)).trans
      rw [dist_comm (f 0),dist_comm y]
      exact add_le_add (add_le_add hx le_rfl) hy
    linarith [sum_bound f n r step (kn D) le_rfl, dist_triangle (f (k D)) (f n) y]
  intro a ha b hb
  have ab := hb.1
  have hmono : k a ≤ k b := min_le_min (Nat.floor_mono (div_le_div_of_nonneg_right ab hr.le)) le_rfl
  change dist (f (k a)) (f (k b)) ≤ b - a + ε
  rcases ky a with eq|hl
  · have eq' := le_antisymm (kn b) (eq ▸ hmono)
    rw [eq,eq',dist_self]; linarith
  have hu : (k b : ℝ)*r ≤ b := by
    apply (le_div_iff₀ hr).mp
    exact le_trans (Nat.cast_le.mpr (min_le_left _ _)) (Nat.floor_le
      (div_nonneg (ha.1.trans ab) hr.le))
  linarith [sum_bound f n r step hmono (kn b)]

theorem exact_paths (x y : X) {f : ℝ → X} (h : f ∈ paths x y 0) :
    f 0 = x ∧ f (dist x y) = y ∧
    ∀ a ∈ Icc 0 (dist x y), ∀ b ∈ Icc 0 (dist x y), dist (f a) (f b) = dist a b := by
  have h0 := (dist_eq_zero.mp (le_antisymm h.1.1 dist_nonneg)).symm
  have hD := dist_eq_zero.mp (le_antisymm h.1.2 dist_nonneg)
  refine ⟨h0,hD,?_⟩
  intro a ha b hb
  wlog hab : a ≤ b generalizing a b
  · rw [dist_comm,dist_comm a]
    exact this b hb a ha (le_of_not_ge hab)
  have h1 := h.2 0 ⟨le_rfl,dist_nonneg⟩ a ha
  have h2 := h.2 b hb (dist x y) ⟨hb.2,le_rfl⟩
  rw [h0] at h1
  rw [hD] at h2
  rw [Real.dist_eq,abs_of_nonpos (sub_nonpos.mpr hab)]
  exact le_antisymm (by linarith [h.2 a ha b ⟨hab,hb.2⟩])
    (by linarith [dist_triangle4 x (f a) (f b) y])
end Nets

/-- A compact completion is geodesic if every pair of original points
admits arbitrarily fine chains at asymptotically optimal total cost. -/
theorem net_geodesic
    (h : ∀ ε : ℝ, 0 < ε → ∀ x y : X, ∃ n : ℕ, ∃ f : ℕ → X, ∃ r : ℝ,
      0 < r ∧ r ≤ ε ∧ f 0 = x ∧ f n = y ∧
      (∀ i < n, dist (f i) (f (i+1)) ≤ r) ∧ (n:ℝ)*r ≤ dist x y + ε)
    [CompactSpace (Completion X)] : Geodesic (Completion X) := by
  intro x y
  suffices hn : ∀ ε : ℝ, 0 < ε → (Nets.paths x y ε).Nonempty by
    obtain ⟨f,hf⟩ := Nets.paths_limit x y hn
    exact ⟨f,Nets.exact_paths x y hf⟩
  intro ε he
  have hp : 0 < ε / 8 := by positivity
  obtain ⟨a,ha⟩ := Completion.denseRange_coe.exists_dist_lt x hp
  obtain ⟨b,hb⟩ := Completion.denseRange_coe.exists_dist_lt y hp
  obtain ⟨n,f,r,hr,hr',rfl,rfl,step,len⟩ := h (ε/8) hp a b
  refine Nets.paths_of_walk x y ε n (fun i => (f i : Completion X)) r hr hr'
    ha.le ?_ ?_ ?_
  · rw [dist_comm]; exact hb.le
  · intro i hi
    rw [Completion.dist_eq]
    exact step i hi
  rw [Completion.dist_eq]
  exact len
end Light
