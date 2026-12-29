import PlaneFit.Geometry
import PlaneFit.LineTest

/-!
# Exact recognition and separation for integer measurements

Multiplication by the square of the common projection denominator
turns the residual into an integer table. A small enough planar fitting
error then forces an exact line fit for that table.
-/

namespace PlaneFit

variable {V : Type*}

/-- Squared vertical distances in units that clear the projection denominator. -/
noncomputable def cleared (D : V → V → ℝ) (u v i j : V) : ℝ :=
  (2 * D u v)^2 * residual D (proj D u v) i j

variable {D : V → V → ℝ} {u v o b : V} {ε : ℝ} {x y : V → ℝ}

/-- Polynomial formula using only entries of the original table. -/
theorem cleared_formula (hM : 0 < D u v) (i j : V) :
    cleared D u v i j =
      (2 * D u v)^2 * D i j ^ 2 -
      ((D u i ^ 2 - D v i ^ 2) - (D u j ^ 2 - D v j ^ 2))^2 := by
  have hp : 2 * D u v * (proj D u v i - proj D u v j) =
      (D u i ^ 2 - D v i ^ 2) - (D u j ^ 2 - D v j ^ 2) := by
    unfold proj
    field_simp
    ring
  unfold cleared residual
  rw [mul_sub, ← mul_pow (2 * D u v) (proj D u v i - proj D u v j), hp]

theorem cleared_integral (hint : ∀ i j, ∃ z : ℤ, D i j = (z : ℝ))
    (hM : 0 < D u v) (i j : V) : ∃ z : ℤ, cleared D u v i j = (z : ℝ) := by
  obtain ⟨m, hm⟩ := hint u v
  obtain ⟨d, hd⟩ := hint i j
  obtain ⟨p, hp⟩ := hint u i
  obtain ⟨q, hq⟩ := hint v i
  obtain ⟨s, hs⟩ := hint u j
  obtain ⟨t, ht⟩ := hint v j
  refine ⟨(2 * m)^2 * d^2 - ((p^2 - q^2) - (s^2 - t^2))^2, ?_⟩
  simp only [cleared_formula hM, hm, hd, hp, hq, hs, ht,
    Int.cast_sub, Int.cast_mul, Int.cast_pow, Int.cast_ofNat]

/-- Both nonnegative terms in the polynomial formula are at most four
times the fourth power of the maximum reading. -/
theorem cleared_bound (hD : Table D) (hM : 0 < D u v)
    (hmax : ∀ i j, D i j ≤ D u v) (i j : V) :
    |cleared D u v i j| ≤ 4 * D u v ^ 4 := by
  have hs (a b : V) : D a b ^ 2 ≤ D u v ^ 2 :=
    (sq_le_sq₀ (hD.nn a b) hM.le).mpr (hmax a b)
  have hd : |(D u i ^ 2 - D v i ^ 2) - (D u j ^ 2 - D v j ^ 2)| ≤ 2 * D u v ^ 2 := by
    rw [abs_le]
    constructor
    · linarith only [hs v i, hs u j, sq_nonneg (D u i), sq_nonneg (D v j)]
    · linarith only [hs u i, hs v j, sq_nonneg (D v i), sq_nonneg (D u j)]
  have hs' := (sq_le_sq₀ (abs_nonneg _) (by positivity)).mpr hd
  rw [sq_abs] at hs'
  rw [cleared_formula hM, abs_le]
  constructor
  · linarith only [hs', mul_nonneg (sq_nonneg (2 * D u v)) (sq_nonneg (D i j))]
  · exact (sub_le_self _ (sq_nonneg _)).trans
      ((mul_le_mul_of_nonneg_left (hs i j) (sq_nonneg _)).trans_eq (by ring))

private theorem proj_div (hM : 0 < D u v) (hε : 0 < ε) (i : V) :
    proj (fun a b => D a b / ε) u v i = proj D u v i / ε := by
  unfold proj
  field_simp

/-- Restore the original units after applying the unit-error projection lemma. -/
theorem projection_scaled (hD : Table D) (hmax : ∀ i j, D i j ≤ D u v)
    (hε : 0 < ε) (hlong : 10 * ε < D u v) (hf : Fits D ε x y) :
    ∃ h : V → ℝ, ∀ i j, |residual D (proj D u v) i j - (h i - h j)^2| ≤
      100 * ε * (D i j + 3 * ε) := by
  have hM : 0 < D u v := by linarith only [hε, hlong]
  obtain ⟨t, ht⟩ := projection_bound (fun i j => D i j / ε) u v
    (fun i => x i / ε) (fun i => y i / ε) (hD.div hε).nn
    (fun i j => div_le_div_of_nonneg_right (hmax i j) hε.le)
    ((fits_unit_iff hε).mp hf) ((lt_div_iff₀ hε).mpr hlong)
  refine ⟨fun i => ε * t i, fun i j => ?_⟩
  specialize ht i j
  rw [proj_div hM hε, proj_div hM hε, ← sub_div] at ht
  have he : residual D (proj D u v) i j - (ε * t i - ε * t j)^2 =
      ε^2 * ((D i j / ε)^2 - ((proj D u v i - proj D u v j) / ε)^2 - (t i - t j)^2) := by
    unfold residual
    field_simp
  rw [he, abs_mul, abs_of_nonneg (sq_nonneg ε)]
  refine (mul_le_mul_of_nonneg_left ht (sq_nonneg ε)).trans_eq ?_
  field_simp

theorem cleared_approx (hD : Table D) (hmax : ∀ i j, D i j ≤ D u v)
    (hε : 0 < ε) (hlong : 10 * ε < D u v) (hf : Fits D ε x y) :
    ∃ h : V → ℝ, ∀ i j, |cleared D u v i j - (h i - h j)^2| ≤
      1600 * D u v ^ 3 * ε := by
  obtain ⟨h, hh⟩ := projection_scaled hD hmax hε hlong hf
  refine ⟨fun i => 2 * D u v * h i, fun i j => ?_⟩
  unfold cleared
  rw [← mul_sub, mul_pow (2 * D u v), ← mul_sub, abs_mul, abs_of_nonneg (sq_nonneg _)]
  have he : D i j + 3 * ε ≤ 4 * D u v := by linarith only [hmax i j, hlong, hε]
  refine (mul_le_mul_of_nonneg_left ((hh i j).trans
    (mul_le_mul_of_nonneg_left he (by positivity))) (sq_nonneg _)).trans_eq ?_
  ring

/-- Divide the recovered heights by the baseline denominator to get
an exact planar fit with the prescribed horizontal coordinates. -/
theorem cleared_to_fit (hD : Table D) (hM : 0 < D u v)
    (ht : ∀ i j, cleared D u v i j = (y i - y j)^2) :
    Fits D 0 (proj D u v) (fun i => y i / (2 * D u v)) := by
  intro i j
  rw [abs_nonpos_iff, sub_eq_zero]
  apply (sq_eq_sq₀ (hD.nn i j) (cdist_nonneg _ _ _ _)).mp
  rw [sq_cdist, ← sub_div, div_pow, ← ht, cleared,
    mul_div_cancel_left₀ _ (by positivity), residual]
  ring

theorem line_test_exact (hD : Table D) (hM : 0 < D u v)
    (hrow : ∀ i, cleared D u v o i ≤ cleared D u v o b)
    (ht : LineTest (cleared D u v) o b) : ∃ Y, Fits D 0 (proj D u v) Y := by
  obtain ⟨z, hz⟩ := (line_test_iff _ _ _ hrow).mp ht
  exact ⟨_, cleared_to_fit hD hM hz⟩

/-- Below the separation threshold every fixed line test with a maximizing
second anchor must succeed. -/
theorem integer_gap_test (hD : Table D) (hint : ∀ i j, ∃ z : ℤ, D i j = (z : ℝ))
    (hM : 0 < D u v) (hmax : ∀ i j, D i j ≤ D u v)
    (hrow : ∀ i, cleared D u v o i ≤ cleared D u v o b)
    (hε : 0 < ε) (hgap : (10 : ℝ)^10 * D u v ^ 7 * ε < 1)
    (hf : Fits D ε x y) : LineTest (cleared D u v) o b := by
  have hM1 : 1 ≤ D u v := by
    obtain ⟨m, hm⟩ := hint u v
    rw [hm] at hM ⊢
    have h : 1 ≤ m := Int.add_one_le_of_lt (Int.cast_pos.mp hM)
    exact_mod_cast h
  have hlong : 10 * ε < D u v := by
    have hp : ε ≤ D u v ^ 7 * ε := le_mul_of_one_le_left hε.le (one_le_pow₀ hM1)
    linarith only [hM1, hp, hgap]
  have hB : 1 ≤ 4 * D u v ^ 4 :=
    le_trans (one_le_pow₀ hM1) (le_mul_of_one_le_left (by positivity) (by norm_num))
  have hsmall : 1000 * (4 * D u v ^ 4) * (1600 * D u v ^ 3 * ε) < 1 := by
    linarith only [hgap]
  exact integer_line_test _ o b hrow (cleared_integral hint hM) hB
    (cleared_bound hD hM hmax) (by positivity) hsmall (cleared_approx hD hmax hε hlong hf)

/-- An exact planar realization exists exactly when the polynomial line
test succeeds on the cleared table. -/
theorem integer_test_iff (hD : Table D) (hint : ∀ i j, ∃ z : ℤ, D i j = (z : ℝ))
    (hM : 0 < D u v) (hmax : ∀ i j, D i j ≤ D u v)
    (hrow : ∀ i, cleared D u v o i ≤ cleared D u v o b) :
    LineTest (cleared D u v) o b ↔ ∃ X Y, Fits D 0 X Y := by
  constructor
  · intro ht
    exact ⟨proj D u v, line_test_exact hD hM hrow ht⟩
  · rintro ⟨X, Y, hf⟩
    let t := (10 : ℝ)^10 * D u v ^ 7
    have ht : 0 < t := by unfold t; positivity
    have hε : 0 < (1 / 2) / t := by positivity
    have he : t * ((1 / 2) / t) < 1 := by rw [mul_div_cancel₀ _ ht.ne']; norm_num
    exact integer_gap_test hD hint hM hmax hrow hε he
      (x := X) (y := Y) (fun i j => (hf i j).trans hε.le)

/-- A failed line test gives a positive lower bound on every achievable error. -/
theorem failed_test_lower (hD : Table D) (hint : ∀ i j, ∃ z : ℤ, D i j = (z : ℝ))
    (hM : 0 < D u v) (hmax : ∀ i j, D i j ≤ D u v)
    (hrow : ∀ i, cleared D u v o i ≤ cleared D u v o b)
    (hfail : ¬ LineTest (cleared D u v) o b) (hf : Fits D ε x y) :
    1 / ((10 : ℝ)^10 * D u v ^ 7) ≤ ε := by
  have hε : 0 < ε := by
    by_contra! he
    exact hfail ((integer_test_iff hD hint hM hmax hrow).mpr
      ⟨x, y, fun i j => (hf i j).trans he⟩)
  rw [div_le_iff₀ (by positivity : 0 < (10 : ℝ)^10 * D u v ^ 7), mul_comm ε]
  exact le_of_not_gt fun h => hfail (integer_gap_test hD hint hM hmax hrow hε h hf)

/-- For a finite integer table a sufficiently accurate fit yields an
exact realization whose first coordinate is the measured projection. -/
theorem integer_gap [Fintype V] (hD : Table D) (hint : ∀ i j, ∃ z : ℤ, D i j = (z : ℝ))
    (hM : 0 < D u v) (hmax : ∀ i j, D i j ≤ D u v)
    (hε : 0 < ε) (hgap : (10 : ℝ)^10 * D u v ^ 7 * ε < 1)
    (hf : Fits D ε x y) : ∃ Y, Fits D 0 (proj D u v) Y := by
  obtain ⟨b, _, hb⟩ := Finset.exists_max_image Finset.univ (cleared D u v u)
    ⟨u, Finset.mem_univ u⟩
  have hrow (i : V) := hb i (Finset.mem_univ i)
  exact line_test_exact hD hM hrow (integer_gap_test hD hint hM hmax hrow hε hgap hf)

end PlaneFit
