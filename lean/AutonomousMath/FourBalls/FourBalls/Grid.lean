import FourBalls.GridLayers
import FourBalls.GridMetric

/-! # Approximate cubic grids from the four even corners -/

namespace FourBalls
variable {X : Type*} [PseudoMetricSpace X] {a b c d : X} {s h : ℝ}

/-- Grid indices run from zero to q in each coordinate. The four terminals
are ordered by the corners (0,0,0), (0,s,s), (s,0,s), (s,s,0). -/
theorem grid (tri : Triple X h) (hh : 0 ≤ h) (hs : 0 ≤ s)
    (corners : Compatible a b c d (s + 2*h) (s + 2*h) (s + 2*h) (s + 2*h))
    (lower : ∀ y, 6 * s - 16 * h ≤ sumDist a b c d y)
    (q : ℕ) (hq : 0 < q) :
    ∃ f : ℕ → ℕ → ℕ → X,
      (∀ i j k : ℕ, i ≤ q → j ≤ q → k ≤ q →
        Grid.Labels a b c d s (i*(s/q)) (j*(s/q)) (k*(s/q)) (f i j k) (100*(q:ℝ)^2*h)) ∧
      ∀ i j k u v w : ℕ, i ≤ q → j ≤ q → k ≤ q → u ≤ q → v ≤ q → w ≤ q →
        |dist (f i j k) (f u v w) - Grid.length (s/q) i j k u v w| ≤ 200*(q:ℝ)^2*h := by
  have qp : (0:ℝ) < q := Nat.cast_pos.mpr hq
  obtain ⟨f,layer⟩ := Grid.build tri hh corners (div_nonneg hs qp.le)
    (mul_div_cancel₀ s qp.ne') (3*q)
  have q1 : (1:ℝ) ≤ q := by exact_mod_cast hq
  have sq : (1:ℝ) ≤ (q:ℝ)^2 := by nlinarith
  have bound := mul_le_mul_of_nonneg_right sq hh
  have approx (i j k : ℕ) (hi : i ≤ q) (hj : j ≤ q) (hk : k ≤ q) :
      Grid.Labels a b c d s (i*(s/q)) (j*(s/q)) (k*(s/q)) (f i j k) (100*(q:ℝ)^2*h) := by
    refine Grid.labels (lower _) (layer i j k hi hj hk (by omega)).label ?_ ?_
    · push_cast
      linarith only [hh, bound]
    · push_cast
      linarith only [hh, bound]
  refine ⟨f, approx, ?_⟩
  intro i j k u v w hi hj hk hu hv hw
  have upper := layer.upper (mul_nonneg (Nat.cast_nonneg _) hh) hi hj hk hu hv hw
  have low := (approx i j k hi hj hk).lower (approx u v w hu hv hw)
  push_cast at upper
  unfold Grid.length at upper ⊢
  rw [abs_sub_le_iff]
  constructor
  · linarith only [upper, hh, bound]
  · linarith only [low]

end FourBalls
