import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Projection onto a long measured baseline

Write coordinates in an orthonormal frame parallel and perpendicular to
the true baseline. Subtracting two projection formulas cancels the squared
baseline term. Only the four endpoint measurements and the denominator
contribute to the error of a projected difference.
-/

namespace PlaneFit

variable {V : Type*}

/-- Euclidean distance between two labeled points. -/
noncomputable def cdist (X Y : V → ℝ) (i j : V) : ℝ :=
  Real.sqrt ((X i - X j)^2 + (Y i - Y j)^2)

theorem cdist_nonneg (X Y : V → ℝ) (i j : V) : 0 ≤ cdist X Y i j :=
  Real.sqrt_nonneg _

theorem sq_cdist (X Y : V → ℝ) (i j : V) :
    cdist X Y i j ^ 2 = (X i - X j)^2 + (Y i - Y j)^2 :=
  Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _))

/-- Horizontal coordinate reconstructed from the two measured rows. -/
noncomputable def proj (D : V → V → ℝ) (u v i : V) : ℝ :=
  (D u i ^ 2 + D u v ^ 2 - D v i ^ 2) / (2 * D u v)

/-- Dot and cross products with the unit baseline give coordinates that
preserve all squared distances. The origin is arbitrary. -/
private theorem baseline_frame (x y : V → ℝ) (u v : V) (hd : 0 < cdist x y u v) :
    ∃ s h : V → ℝ, ∀ i j,
      cdist x y i j ^ 2 = (s i - s j)^2 + (h i - h j)^2 ∧
      2 * cdist x y u v * (s i - s j) =
        (cdist x y u i ^ 2 - cdist x y v i ^ 2) -
        (cdist x y u j ^ 2 - cdist x y v j ^ 2) := by
  let a := (x v - x u) / cdist x y u v
  let b := (y v - y u) / cdist x y u v
  have hunit : a^2 + b^2 = 1 := by
    unfold a b
    rw [div_pow, div_pow, ← add_div, div_eq_iff (pow_ne_zero 2 hd.ne'), sq_cdist]
    ring
  refine ⟨fun i => a * x i + b * y i, fun i => a * y i - b * x i, fun i j => ?_⟩
  constructor
  · calc
      cdist x y i j ^ 2 = (a^2 + b^2) * ((x i - x j)^2 + (y i - y j)^2) := by
        rw [hunit, one_mul, sq_cdist]
      _ = _ := by ring
  · rw [sq_cdist x y u i, sq_cdist x y v i, sq_cdist x y u j, sq_cdist x y v j]
    unfold a b
    field_simp
    ring

private theorem square_error {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : |a - b| ≤ 1) :
    |a^2 - b^2| ≤ 2 * a + 1 := by
  rw [sq_sub_sq, abs_mul, abs_of_nonneg (add_nonneg ha hb)]
  refine (mul_le_mul_of_nonneg_left h (add_nonneg ha hb)).trans ?_
  linarith only [(abs_le.mp h).1]

private theorem difference_error {a b c d E : ℝ} (h₁ : |a - c| ≤ E) (h₂ : |b - d| ≤ E) :
    |(a - b) - (c - d)| ≤ 2 * E := by
  rw [sub_sub_sub_comm, two_mul]
  exact (abs_sub _ _).trans (add_le_add h₁ h₂)

/-- Error in a projected difference after replacing the true denominator. -/
private theorem horizontal_error {M d p t : ℝ} (hM : 10 < M) (hd : |M - d| ≤ 1)
    (ht : |t| ≤ M + 1) (herr : |2 * M * p - 2 * d * t| ≤ 2 * (2 * (2 * M + 1))) :
    |p - t| ≤ 6 := by
  have hp : 0 < 2 * M := by linarith only [hM]
  have hbase : |(M - d) * t| ≤ M + 1 := by
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_right hd (abs_nonneg t)).trans (by rwa [one_mul])
  apply (mul_le_mul_iff_right₀ hp).mp
  calc
    2 * M * |p - t| = |2 * M * p - 2 * d * t - 2 * ((M - d) * t)| := by
      rw [show 2 * M * p - 2 * d * t - 2 * ((M - d) * t) = 2 * M * (p - t) by ring,
        abs_mul, abs_of_pos hp]
    _ ≤ 2 * (2 * (2 * M + 1)) + 2 * (M + 1) := by
      refine (abs_sub _ _).trans (add_le_add herr ?_)
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      exact mul_le_mul_of_nonneg_left hbase (by norm_num)
    _ ≤ 2 * M * 6 := by linarith only [hM]

private theorem residual_error {D d p t h : ℝ} (hD : 0 ≤ D) (hd : 0 ≤ d)
    (herr : |D - d| ≤ 1) (hsq : d^2 = t^2 + h^2) (hp : |p - t| ≤ 6) :
    |D^2 - p^2 - h^2| ≤ 100 * (D + 3) := by
  have ht : |t| ≤ d := abs_le_of_sq_le_sq
    ((le_add_of_nonneg_right (sq_nonneg h)).trans_eq hsq.symm) hd
  have hsum : |p + t| ≤ 6 + 2 * (D + 1) := by
    rw [show p + t = p - t + 2 * t by ring]
    refine (abs_add_le _ _).trans (add_le_add hp ?_)
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith only [ht, (abs_le.mp herr).1]
  have hx : |p^2 - t^2| ≤ (6 + 2 * (D + 1)) * 6 := by
    rw [sq_sub_sq, abs_mul]
    exact mul_le_mul hsum hp (abs_nonneg _) (by linarith only [hD])
  rw [show D^2 - p^2 - h^2 = (D^2 - d^2) - (p^2 - t^2) by rw [hsq]; ring]
  refine ((abs_sub _ _).trans (add_le_add (square_error hD hd herr) hx)).trans ?_
  linarith only [hD]

/-- With unit additive error and a maximum reading above ten, a single
choice of signed heights controls every squared vertical residual. -/
theorem projection_bound (D : V → V → ℝ) (u v : V) (x y : V → ℝ)
    (hD : ∀ i j, 0 ≤ D i j) (hmax : ∀ i j, D i j ≤ D u v)
    (herr : ∀ i j, |D i j - cdist x y i j| ≤ 1) (hM : 10 < D u v) :
    ∃ h : V → ℝ, ∀ i j,
      |D i j ^ 2 - (proj D u v i - proj D u v j)^2 - (h i - h j)^2| ≤
        100 * (D i j + 3) := by
  have hpos : 0 < D u v := by linarith only [hM]
  have hd : 0 < cdist x y u v := by linarith only [hM, (abs_le.mp (herr u v)).2]
  obtain ⟨s, h, hframe⟩ := baseline_frame x y u v hd
  have hsq (i j : V) : |D i j ^ 2 - cdist x y i j ^ 2| ≤ 2 * D u v + 1 :=
    (square_error (hD i j) (cdist_nonneg x y i j) (herr i j)).trans
      (by linarith only [hmax i j])
  refine ⟨h, fun i j => ?_⟩
  obtain ⟨hij, hdot⟩ := hframe i j
  apply residual_error (hD i j) (cdist_nonneg x y i j) (herr i j) hij
  apply horizontal_error hM (herr u v)
  · have ht : |s i - s j| ≤ cdist x y i j := abs_le_of_sq_le_sq
      ((le_add_of_nonneg_right (sq_nonneg _)).trans_eq hij.symm) (cdist_nonneg _ _ _ _)
    linarith only [ht, hmax i j, (abs_le.mp (herr i j)).1]
  · have hp : 2 * D u v * (proj D u v i - proj D u v j) =
        (D u i ^ 2 - D v i ^ 2) - (D u j ^ 2 - D v j ^ 2) := by
      unfold proj
      field_simp
      ring
    rw [hp, hdot]
    exact difference_error (difference_error (hsq u i) (hsq v i))
      (difference_error (hsq u j) (hsq v j))

end PlaneFit
