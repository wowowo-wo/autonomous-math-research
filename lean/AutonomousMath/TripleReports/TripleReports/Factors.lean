import TripleReports.Basic
import Mathlib.Analysis.Real.Sqrt

/-!
# Scalar bounds for two radii

A feasible factor function supplies the two multiplicative error budgets
when the same report can arise at different noise levels. Setting the two
levels equal gives a pointwise lower bound.
-/

namespace TripleReports

/-- The pointwise optimum at radius `Q`. -/
noncomputable def optimum (F : ℝ → ℝ) (Q : ℝ) : ℝ := Real.sqrt (F (Q * Q))

/-- The product of the budgets covers the ambiguity between two inputs. -/
def Feasible (F g : ℝ → ℝ) : Prop :=
  ∀ A B : ℝ, 1 ≤ A → 1 ≤ B → F (A * B) ≤ g A * g B

variable {F g : ℝ → ℝ} {Q R A B : ℝ}

theorem one_le_fullFactor (hr : 1 ≤ R) : 1 ≤ fullFactor R :=
  hr.trans (le_add_of_nonneg_left (pow_nonneg (zero_le_one.trans hr) 3))

theorem one_le_clipFactor (hr : 1 ≤ R) : 1 ≤ clipFactor R :=
  le_min (one_le_pow₀ hr) (one_le_fullFactor hr)

theorem one_le_optimum (hF : ∀ ⦃r⦄, 1 ≤ r → 1 ≤ F r) (hq : 1 ≤ Q) : 1 ≤ optimum F Q :=
  Real.one_le_sqrt.mpr (hF (one_le_mul_of_one_le_of_one_le hq hq))

theorem one_le_optimum_full (hq : 1 ≤ Q) : 1 ≤ optimum fullFactor Q :=
  one_le_optimum (fun _ => one_le_fullFactor) hq

theorem one_le_optimum_clip (hq : 1 ≤ Q) : 1 ≤ optimum clipFactor Q :=
  one_le_optimum (fun _ => one_le_clipFactor) hq

theorem optimum_mul_self (hF : 1 ≤ F (Q * Q)) :
    optimum F Q * optimum F Q = F (Q * Q) :=
  Real.mul_self_sqrt (zero_le_one.trans hF)

theorem Feasible.optimum_le (h : Feasible F g) (hq : 1 ≤ Q) (hg : 0 ≤ g Q) :
    optimum F Q ≤ g Q :=
  Real.sqrt_le_iff.mpr ⟨hg, by rw [pow_two]; exact h Q Q hq hq⟩

/-- For the full metric the square of the desired inequality has a square
as its slack. -/
theorem feasible_optimum_full : Feasible fullFactor (optimum fullFactor) := by
  intro A B ha hb
  have left := zero_le_one.trans (one_le_fullFactor (one_le_mul_of_one_le_of_one_le ha ha))
  unfold optimum
  rw [← Real.sqrt_mul left]
  apply Real.le_sqrt_of_sq_le
  have eq : fullFactor (A * A) * fullFactor (B * B) =
      fullFactor (A * B) ^ 2 + (A * B * (A ^ 2 - B ^ 2)) ^ 2 := by
    unfold fullFactor
    ring
  rw [eq]
  exact le_add_of_nonneg_right (sq_nonneg _)

theorem fullFactor_mono (ha : 1 ≤ A) (ab : A ≤ B) : fullFactor A ≤ fullFactor B :=
  add_le_add (pow_le_pow_left₀ (zero_le_one.trans ha) ab 3) ab

theorem clipFactor_mono (ha : 1 ≤ A) (ab : A ≤ B) : clipFactor A ≤ clipFactor B :=
  min_le_min (pow_le_pow_left₀ (zero_le_one.trans ha) ab 5) (fullFactor_mono ha ab)

/-- The full factor grows by at most the cube of the dilation. -/
theorem fullFactor_mul (ha : 1 ≤ A) (hb : 1 ≤ B) :
    fullFactor (A * B) ≤ fullFactor A * B ^ 3 := by
  have bound : B ≤ B ^ 3 := by
    simpa only [pow_one] using pow_le_pow_right₀ hb (show 1 ≤ 3 by decide)
  unfold fullFactor
  rw [mul_pow, add_mul]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left bound (zero_le_one.trans ha))

/-- The clipped factor grows by at most the fifth power of the dilation. -/
theorem clipFactor_mul (ha : 1 ≤ A) (hb : 1 ≤ B) :
    clipFactor (A * B) ≤ clipFactor A * B ^ 5 := by
  unfold clipFactor
  rw [min_mul_of_nonneg _ _ (pow_nonneg (zero_le_one.trans hb) 5), mul_pow]
  exact min_le_min le_rfl ((fullFactor_mul ha hb).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hb (by decide))
      (zero_le_one.trans (one_le_fullFactor ha))))

/-- The clipped factor itself satisfies the two-radius condition. -/
theorem feasible_clip : Feasible clipFactor clipFactor := by
  intro A B ha hb
  have upper := min_le_right ((A * B) ^ 5) (fullFactor (A * B))
  have capA := zero_le_one.trans (one_le_clipFactor ha)
  have fullB := zero_le_one.trans (one_le_fullFactor hb)
  change clipFactor (A * B) ≤ clipFactor A * min (B ^ 5) (fullFactor B)
  rw [mul_min_of_nonneg _ _ capA]
  refine le_min (clipFactor_mul ha hb) ?_
  change clipFactor (A * B) ≤ min (A ^ 5) (fullFactor A) * fullFactor B
  rw [min_mul_of_nonneg _ _ fullB]
  refine le_min ?_ (upper.trans ((fullFactor_mul ha hb).trans ?_))
  · rw [mul_comm A B, mul_comm (A ^ 5)]
    exact upper_of_clip_mul hb ha
  · exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (zero_le_one.trans hb))
      (zero_le_one.trans (one_le_fullFactor ha))
where
  upper_of_clip_mul {a b : ℝ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
      clipFactor (a * b) ≤ fullFactor a * b ^ 5 :=
    (clipFactor_mul ha hb).trans (mul_le_mul_of_nonneg_right (min_le_right _ _)
      (pow_nonneg (zero_le_one.trans hb) 5))

/-- The optimum for each radius separately fails for the pair of radii 1 and 2. -/
theorem not_feasible_optimum_clip : ¬ Feasible clipFactor (optimum clipFactor) := by
  intro feasible
  have bound := feasible 1 2 le_rfl (by norm_num)
  have h₁ : clipFactor (1 * 1) = 1 := by norm_num [clipFactor, fullFactor]
  have h₂ : clipFactor (1 * 2) = 10 := by norm_num [clipFactor, fullFactor]
  have h₄ : clipFactor (2 * 2) = 68 := by norm_num [clipFactor, fullFactor]
  unfold optimum at bound
  rw [h₁, h₂, h₄, Real.sqrt_one, one_mul] at bound
  have sq := (Real.le_sqrt (by norm_num : (0 : ℝ) ≤ 10) (by norm_num : (0 : ℝ) ≤ 68)).mp bound
  norm_num at sq

end TripleReports
