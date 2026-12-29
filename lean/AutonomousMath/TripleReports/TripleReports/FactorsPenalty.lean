import TripleReports.Factors
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Penalties at a prescribed radius

A budget calibrated to radius `Q` can be kept constant up to `Q` and then
increased with a power of the radius. The least feasible real exponent is
three for the full metric. For the clipped metric it is five below the
crossover and three from the crossover onwards.
-/

namespace TripleReports

/-- A budget that attains the pointwise optimum at radius `Q`. -/
noncomputable def penalty (F : ℝ → ℝ) (Q L A : ℝ) : ℝ :=
  optimum F Q * (max 1 (A / Q)) ^ L

/-- The least feasible exponent for the clipped metric. -/
noncomputable def clipExponent (Q : ℝ) : ℝ :=
  if fullFactor (Q ^ 2) ≤ (Q ^ 2) ^ 5 then 3 else 5

variable {F : ℝ → ℝ} {Q L M : ℝ}

theorem penalty_at (F : ℝ → ℝ) (hq : 1 ≤ Q) (L : ℝ) :
    penalty F Q L Q = optimum F Q := by
  simp [penalty, div_self (zero_lt_one.trans_le hq).ne']

theorem one_le_penalty (hF : 1 ≤ F (Q * Q)) (hl : 0 ≤ L) (A : ℝ) :
    1 ≤ penalty F Q L A :=
  one_le_mul_of_one_le_of_one_le (Real.one_le_sqrt.mpr hF)
    (Real.one_le_rpow (le_max_left _ _) hl)

/-- Testing one radius equal to the calibration radius bounds the growth
of the factor at every larger argument. -/
theorem penalty_growth (hq : 1 ≤ Q) (hF : 1 ≤ F (Q * Q)) (feas : Feasible F (penalty F Q L))
    {t : ℝ} (ht : 1 ≤ t) : F (Q * Q * t) ≤ F (Q * Q) * t ^ L := by
  have h := feas Q (Q * t) hq (one_le_mul_of_one_le_of_one_le hq ht)
  have p : penalty F Q L (Q * t) = optimum F Q * t ^ L := by
    rw [penalty, mul_div_cancel_left₀ _ (zero_lt_one.trans_le hq).ne', max_eq_right ht]
  rw [penalty_at F hq L, p, ← mul_assoc, ← mul_assoc, optimum_mul_self hF] at h
  exact h

private theorem sufficient (hq : 1 ≤ Q) (hF : 1 ≤ F (Q * Q))
    (mono : ∀ a b, 1 ≤ a → a ≤ b → F a ≤ F b)
    (grow : ∀ t : ℝ, 1 ≤ t → F (Q * Q * t) ≤ F (Q * Q) * t ^ L) :
    Feasible F (penalty F Q L) := by
  intro A B ha hb
  let a := max 1 (A / Q)
  let b := max 1 (B / Q)
  have a1 : 1 ≤ a := le_max_left _ _
  have b1 : 1 ≤ b := le_max_left _ _
  have scale (u : ℝ) : u ≤ Q * max 1 (u / Q) :=
    (div_le_iff₀' (zero_lt_one.trans_le hq)).mp (le_max_right _ _)
  have bound : A * B ≤ Q * Q * (a * b) := by
    rw [mul_mul_mul_comm]
    exact mul_le_mul (scale A) (scale B) (zero_le_one.trans hb)
      (zero_le_one.trans (one_le_mul_of_one_le_of_one_le hq a1))
  refine (mono _ _ (one_le_mul_of_one_le_of_one_le ha hb) bound).trans ?_
  refine (grow _ (one_le_mul_of_one_le_of_one_le a1 b1)).trans_eq ?_
  rw [Real.mul_rpow (zero_le_one.trans a1) (zero_le_one.trans b1)]
  change _ = optimum F Q * a ^ L * (optimum F Q * b ^ L)
  rw [mul_mul_mul_comm (optimum F Q), optimum_mul_self hF]

private theorem raise_exponent (hq : 1 ≤ Q) (hF : 1 ≤ F (Q * Q))
    (mono : ∀ a b, 1 ≤ a → a ≤ b → F a ≤ F b) (feas : Feasible F (penalty F Q L))
    (le : L ≤ M) : Feasible F (penalty F Q M) :=
  sufficient hq hF mono fun _ ht => (penalty_growth hq hF feas ht).trans
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le ht le) (zero_le_one.trans hF))

theorem feasible_penalty_full (hq : 1 ≤ Q) : Feasible fullFactor (penalty fullFactor Q 3) := by
  have hq2 := one_le_mul_of_one_le_of_one_le hq hq
  apply sufficient hq (one_le_fullFactor hq2) (fun _ _ => fullFactor_mono)
  intro t ht
  rw [Real.rpow_ofNat]
  exact fullFactor_mul hq2 ht

theorem feasible_penalty_clip_five (hq : 1 ≤ Q) :
    Feasible clipFactor (penalty clipFactor Q 5) := by
  have hq2 := one_le_mul_of_one_le_of_one_le hq hq
  apply sufficient hq (one_le_clipFactor hq2) (fun _ _ => clipFactor_mono)
  intro t ht
  rw [Real.rpow_ofNat]
  exact clipFactor_mul hq2 ht

theorem feasible_penalty_clip_three (hq : 1 ≤ Q) (branch : fullFactor (Q ^ 2) ≤ (Q ^ 2) ^ 5) :
    Feasible clipFactor (penalty clipFactor Q 3) := by
  have hq2 := one_le_mul_of_one_le_of_one_le hq hq
  apply sufficient hq (one_le_clipFactor hq2) (fun _ _ => clipFactor_mono)
  intro t ht
  rw [pow_two] at branch
  have eq : clipFactor (Q * Q) = fullFactor (Q * Q) := min_eq_right branch
  rw [eq, Real.rpow_ofNat]
  exact (min_le_right _ _).trans (fullFactor_mul hq2 ht)

theorem feasible_penalty_clip (hq : 1 ≤ Q) :
    Feasible clipFactor (penalty clipFactor Q (clipExponent Q)) := by
  unfold clipExponent
  split
  · exact feasible_penalty_clip_three hq ‹_›
  · exact feasible_penalty_clip_five hq

/-- No power smaller than three can dominate a cubic lower bound at infinity.
The test point is explicit, with `t ^ (3 - L) = F (Q * Q) + 1`. -/
private theorem three_le_of_cubic (hq : 1 ≤ Q) (cubic : ∀ r : ℝ, 1 ≤ r → r ^ 3 ≤ F r)
    (feas : Feasible F (penalty F Q L)) : 3 ≤ L := by
  have hq2 := one_le_mul_of_one_le_of_one_le hq hq
  have hF := (one_le_pow₀ hq2).trans (cubic _ hq2)
  by_contra! small
  let r := F (Q * Q) + 1
  have r1 : 1 ≤ r := le_add_of_nonneg_left (zero_le_one.trans hF)
  let t := r ^ (3 - L)⁻¹
  have t1 : 1 ≤ t := Real.one_le_rpow r1 (inv_nonneg.mpr (sub_nonneg.mpr small.le))
  have tp := zero_lt_one.trans_le t1
  have eq : t ^ (3 - L) = r := by
    unfold t
    rw [← Real.rpow_mul (zero_le_one.trans r1), inv_mul_cancel₀ (sub_pos.mpr small).ne',
      Real.rpow_one]
  have bound : t ^ 3 ≤ F (Q * Q) * t ^ L := by
    have le := le_mul_of_one_le_left tp.le hq2
    exact (pow_le_pow_left₀ tp.le le 3).trans
      ((cubic _ (one_le_mul_of_one_le_of_one_le hq2 t1)).trans (penalty_growth hq hF feas t1))
  have larger : F (Q * Q) * t ^ L < r * t ^ L :=
    mul_lt_mul_of_pos_right (lt_add_one _) (Real.rpow_pos_of_pos tp L)
  rw [← eq, ← Real.rpow_add tp, sub_add_cancel, Real.rpow_ofNat] at larger
  exact larger.not_ge bound

private theorem full_cubic (r : ℝ) (hr : 1 ≤ r) : r ^ 3 ≤ fullFactor r :=
  le_add_of_nonneg_right (zero_le_one.trans hr)

private theorem clip_cubic (r : ℝ) (hr : 1 ≤ r) : r ^ 3 ≤ clipFactor r :=
  le_min (pow_le_pow_right₀ hr (by decide)) (full_cubic r hr)

/-- Strictly below the crossover we can dilate by a factor greater than one
while keeping both arguments in the fifth-power branch. -/
private theorem five_le_of_strict (hq : 1 ≤ Q) (branch : (Q ^ 2) ^ 5 < fullFactor (Q ^ 2))
    (feas : Feasible clipFactor (penalty clipFactor Q L)) : 5 ≤ L := by
  rw [pow_two] at branch
  have hq2 := one_le_mul_of_one_le_of_one_le hq hq
  have pos := pow_pos (zero_lt_one.trans_le hq2) 5
  let r := fullFactor (Q * Q) / (Q * Q) ^ 5
  have r1 : 1 < r := (one_lt_div pos).mpr branch
  let t := r ^ (5 : ℝ)⁻¹
  have t1 : 1 < t := Real.one_lt_rpow r1 (by norm_num)
  have eq : t ^ 5 = r := by
    unfold t
    rw [← Real.rpow_ofNat _ 5, ← Real.rpow_mul (zero_le_one.trans r1.le),
      inv_mul_cancel₀ (by norm_num : (5 : ℝ) ≠ 0), Real.rpow_one]
  have le : (Q * Q * t) ^ 5 ≤ fullFactor (Q * Q * t) := by
    rw [mul_pow, eq]
    unfold r
    rw [mul_div_cancel₀ _ pos.ne']
    exact fullFactor_mono hq2 (le_mul_of_one_le_right (zero_le_one.trans hq2) t1.le)
  have bound := penalty_growth hq (one_le_clipFactor hq2) feas t1.le
  unfold clipFactor at bound
  rw [min_eq_left branch.le, min_eq_left le, mul_pow] at bound
  have powers := (mul_le_mul_iff_right₀ pos).mp bound
  rw [← Real.rpow_ofNat _ 5] at powers
  exact le_of_not_gt fun lt => (Real.rpow_lt_rpow_of_exponent_lt t1 lt).not_ge powers

/-- The full metric admits exactly the exponents at least three. -/
theorem feasible_penalty_full_iff (hq : 1 ≤ Q) :
    Feasible fullFactor (penalty fullFactor Q L) ↔ 3 ≤ L := by
  have hF := one_le_fullFactor (one_le_mul_of_one_le_of_one_le hq hq)
  exact ⟨three_le_of_cubic hq full_cubic,
    raise_exponent hq hF (fun _ _ => fullFactor_mono) (feasible_penalty_full hq)⟩

/-- The least exponent for the clipped metric depends on the branch at `Q²`. -/
theorem feasible_penalty_clip_iff (hq : 1 ≤ Q) :
    Feasible clipFactor (penalty clipFactor Q L) ↔ clipExponent Q ≤ L := by
  have hF := one_le_clipFactor (one_le_mul_of_one_le_of_one_le hq hq)
  refine ⟨?_, raise_exponent hq hF (fun _ _ => clipFactor_mono) (feasible_penalty_clip hq)⟩
  unfold clipExponent
  split
  · exact three_le_of_cubic hq clip_cubic
  · exact five_le_of_strict hq (lt_of_not_ge ‹_›)

/-- The budget has Lipschitz constant at most `L` in logarithmic coordinates.
In fact, a one-sided comparison between the radii suffices. -/
theorem penalty_le_of_le_mul (F : ℝ → ℝ) (hq : 1 ≤ Q) (hl : 0 ≤ L)
    {A B t : ℝ} (ht : 1 ≤ t) (le : A ≤ B * t) :
    penalty F Q L A ≤ penalty F Q L B * t ^ L := by
  have base (u : ℝ) : 0 ≤ max 1 (u / Q) := zero_le_one.trans (le_max_left _ _)
  have bound : max 1 (A / Q) ≤ max 1 (B / Q) * t := by
    refine max_le (one_le_mul_of_one_le_of_one_le (le_max_left _ _) ht) ?_
    refine (div_le_div_of_nonneg_right le (zero_le_one.trans hq)).trans ?_
    rw [mul_div_right_comm]
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) (zero_le_one.trans ht)
  unfold penalty
  rw [mul_assoc, ← Real.mul_rpow (base B) (zero_le_one.trans ht)]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (base A) bound hl) (Real.sqrt_nonneg _)

variable {g : ℝ → ℝ}

/-- Any feasible budget attaining the optimum at `Q` and growing no faster
than power `L` above `Q` forces feasibility of the corresponding penalty. -/
theorem Feasible.penalty_of_growth (feas : Feasible F g) (hq : 1 ≤ Q) (hF : 1 ≤ F (Q * Q))
    (mono : ∀ a b, 1 ≤ a → a ≤ b → F a ≤ F b) (atQ : g Q = optimum F Q)
    (grow : ∀ t : ℝ, 1 ≤ t → g (Q * t) ≤ g Q * t ^ L) :
    Feasible F (penalty F Q L) := by
  apply sufficient hq hF mono
  intro t ht
  rw [mul_assoc Q Q t]
  refine (feas Q (Q * t) hq (one_le_mul_of_one_le_of_one_le hq ht)).trans ?_
  have pos : 0 ≤ g Q := atQ.ge.trans' (Real.sqrt_nonneg _)
  refine (mul_le_mul_of_nonneg_left (grow t ht) pos).trans_eq ?_
  rw [← mul_assoc, atQ, optimum_mul_self hF]

theorem Feasible.full_exponent_le (feas : Feasible fullFactor g) (hq : 1 ≤ Q)
    (atQ : g Q = optimum fullFactor Q) (grow : ∀ t : ℝ, 1 ≤ t → g (Q * t) ≤ g Q * t ^ L) :
    3 ≤ L :=
  (feasible_penalty_full_iff hq).mp (feas.penalty_of_growth hq
    (one_le_fullFactor (one_le_mul_of_one_le_of_one_le hq hq)) (fun _ _ => fullFactor_mono) atQ grow)

theorem Feasible.clip_exponent_le (feas : Feasible clipFactor g) (hq : 1 ≤ Q)
    (atQ : g Q = optimum clipFactor Q) (grow : ∀ t : ℝ, 1 ≤ t → g (Q * t) ≤ g Q * t ^ L) :
    clipExponent Q ≤ L :=
  (feasible_penalty_clip_iff hq).mp (feas.penalty_of_growth hq
    (one_le_clipFactor (one_le_mul_of_one_le_of_one_le hq hq)) (fun _ _ => clipFactor_mono) atQ grow)

end TripleReports
