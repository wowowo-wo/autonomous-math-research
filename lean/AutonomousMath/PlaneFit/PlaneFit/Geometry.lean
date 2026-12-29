import PlaneFit.Projection
import PlaneFit.Precision

/-!
# Geometry of a measured table

Adding three units to each reading absorbs the errors from the three
sides of a triangle. Scaling the table and the coordinates together
reduces every positive tolerance to one.
-/

namespace PlaneFit

variable {V : Type*}

/-- Measurements are symmetric and nonnegative, with zero diagonal. -/
structure Table (D : V → V → ℝ) : Prop where
  nn : ∀ i j, 0 ≤ D i j
  sym : ∀ i j, D i j = D j i
  diag : ∀ i, D i i = 0

/-- Every measurement is within the prescribed additive tolerance. -/
def Fits (D : V → V → ℝ) (ε : ℝ) (x y : V → ℝ) : Prop :=
  ∀ i j, |D i j - cdist x y i j| ≤ ε

noncomputable def scale (D : V → V → ℝ) (i j : V) : ℝ := D i j + 3

/-- The estimated squared vertical displacement after fixing the horizontal coordinates. -/
noncomputable def residual (D : V → V → ℝ) (X : V → ℝ) (i j : V) : ℝ :=
  D i j ^ 2 - (X i - X j)^2

variable {D : V → V → ℝ} {ε K : ℝ} {x y X Y : V → ℝ}

/-- Lagrange's identity bounds the dot product by the product of lengths. -/
theorem cdist_triangle (x y : V → ℝ) (i j k : V) :
    cdist x y i k ≤ cdist x y i j + cdist x y j k := by
  have hdot : (x i - x j) * (x j - x k) + (y i - y j) * (y j - y k) ≤
      cdist x y i j * cdist x y j k := by
    apply le_of_sq_le_sq _ (mul_nonneg (cdist_nonneg _ _ _ _) (cdist_nonneg _ _ _ _))
    rw [mul_pow, sq_cdist, sq_cdist]
    linarith only [sq_nonneg ((x i - x j) * (y j - y k) - (y i - y j) * (x j - x k))]
  apply le_of_sq_le_sq _ (add_nonneg (cdist_nonneg _ _ _ _) (cdist_nonneg _ _ _ _))
  rw [add_sq, sq_cdist, sq_cdist, sq_cdist]
  linarith only [hdot]

theorem Table.scale_ge (hD : Table D) (i j : V) : 3 ≤ scale D i j :=
  le_add_of_nonneg_left (hD.nn i j)

theorem Table.scale_pos (hD : Table D) (i j : V) : 0 < scale D i j :=
  lt_of_lt_of_le (by norm_num) (hD.scale_ge i j)

theorem Table.scale_symm (hD : Table D) (i j : V) : scale D i j = scale D j i := by
  unfold scale
  rw [hD.sym i j]

/-- The fitted distances imply the triangle inequality for the scales
even when the input readings violate it. -/
theorem scale_triangle (hf : Fits D 1 x y) (i j k : V) :
    scale D i k ≤ scale D i j + scale D j k := by
  unfold scale
  linarith only [cdist_triangle x y i j k, (abs_le.mp (hf i k)).2,
    (abs_le.mp (hf i j)).1, (abs_le.mp (hf j k)).1]

theorem Table.residual_symm (hD : Table D) (X : V → ℝ) (i j : V) :
    residual D X i j = residual D X j i := by
  unfold residual
  rw [hD.sym i j, sub_sq_comm]

theorem Table.residual_le (hD : Table D) (X : V → ℝ) (i j : V) :
    residual D X i j ≤ scale D i j ^ 2 :=
  precision_residual_le (hD.nn i j) _

/-- Convert the vertical residual guarantee into a bound for the fitted table. -/
theorem Table.fits_of_residual (hD : Table D)
    (h : ∀ i j, |(Y i - Y j)^2 - residual D X i j| ≤ (10 : ℝ)^26 * scale D i j) :
    Fits D ((10 : ℝ)^28) X Y := by
  intro i j
  rw [abs_sub_comm]
  apply precision_distance (hD.nn i j) (cdist_nonneg X Y i j)
  rw [sq_cdist, show (X i - X j)^2 + (Y i - Y j)^2 - D i j ^ 2 =
      (Y i - Y j)^2 - residual D X i j by unfold residual; ring]
  exact h i j

theorem Table.div (hD : Table D) (hε : 0 < ε) : Table (fun i j => D i j / ε) where
  nn i j := div_nonneg (hD.nn i j) hε.le
  sym i j := by rw [hD.sym i j]
  diag i := by rw [hD.diag i, zero_div]

theorem cdist_div (x y : V → ℝ) (hε : 0 < ε) (i j : V) :
    cdist (fun z => x z / ε) (fun z => y z / ε) i j = cdist x y i j / ε := by
  apply (sq_eq_sq₀ (cdist_nonneg _ _ _ _) (div_nonneg (cdist_nonneg _ _ _ _) hε.le)).mp
  rw [sq_cdist, ← sub_div, ← sub_div, div_pow, div_pow, div_pow, sq_cdist, add_div]

theorem fits_div_iff (hε : 0 < ε) :
    Fits (fun i j => D i j / ε) K (fun i => x i / ε) (fun i => y i / ε) ↔
      Fits D (K * ε) x y := by
  simp only [Fits, cdist_div x y hε, ← sub_div, abs_div, abs_of_pos hε, div_le_iff₀ hε]

theorem fits_unit_iff (hε : 0 < ε) :
    Fits D ε x y ↔ Fits (fun i j => D i j / ε) 1 (fun i => x i / ε) (fun i => y i / ε) := by
  rw [fits_div_iff hε, one_mul]

/-- Rescale a fit of the normalized table, preserving its approximation factor. -/
theorem Fits.rescale (hf : Fits (fun i j => D i j / ε) K X Y) (hε : 0 < ε) :
    Fits D (K * ε) (fun i => ε * X i) (fun i => ε * Y i) := by
  rw [← fits_div_iff hε]
  simpa only [mul_div_cancel_left₀ _ hε.ne'] using hf

end PlaneFit
