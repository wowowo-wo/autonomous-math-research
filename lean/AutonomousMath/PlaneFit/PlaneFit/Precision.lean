import PlaneFit.Trail

/-!
# Precision of rounded vertical increments

For a measured distance `D`, the scale is `r = D + 3` and the residual
`Q` is obtained by subtracting a square from `D ^ 2`. In particular
`Q ≤ r ^ 2`, which ensures that a unit rounding error in its square root
costs at most a constant times `r` in the squared distance.
-/

namespace PlaneFit

variable {r Q h t u s τ v D d : ℝ}

/-- The upper bound needed for unit rounding follows from the form of the
residual, independently of any promise on measurement errors. -/
theorem precision_residual_le (hD : 0 ≤ D) (x : ℝ) :
    D ^ 2 - x ^ 2 ≤ (D + 3) ^ 2 := by
  linarith only [hD, sq_nonneg x]

/-- A unit upward rounding of the square root, allowing a negative residual. -/
private theorem rounded_square (hr : 3 ≤ r) (hQr : Q ≤ r ^ 2)
    (ht : Real.sqrt Q ≤ t) (ht' : t ≤ Real.sqrt Q + 1) :
    Q ≤ t ^ 2 ∧ t ^ 2 ≤ max Q 0 + 3 * r := by
  have hn := Real.sqrt_nonneg Q
  have hq : Real.sqrt Q ≤ r := Real.sqrt_le_iff.mpr ⟨by linarith only [hr], hQr⟩
  have he : (Real.sqrt Q) ^ 2 = max Q 0 := by
    rcases le_total 0 Q with h | h
    · rw [Real.sq_sqrt h, max_eq_left h]
    · rw [Real.sqrt_eq_zero_of_nonpos h, max_eq_right h]; norm_num
  have ht₂ := (sq_le_sq₀ (hn.trans ht) (by linarith only [hn])).mpr ht'
  exact ⟨(Real.sqrt_le_iff.mp ht).2, by linarith only [ht₂, he, hq, hr]⟩

/-- Relate the two denominators used to measure the cost of an increment. -/
private theorem denom_upper (hr : 3 ≤ r) (herr : |Q - h ^ 2| ≤ 100 * r)
    (ht₂ : t ^ 2 ≤ max Q 0 + 3 * r) (hu' : u ≤ Real.sqrt r + 1) :
    u + t ≤ 13 * (|h| + Real.sqrt r) := by
  have ha := Real.one_le_sqrt.mpr (show 1 ≤ r by linarith only [hr])
  have hn := abs_nonneg h
  have hmax : max Q 0 ≤ h ^ 2 + 100 * r := by
    exact max_le (by linarith only [(abs_le.mp herr).2]) (by linarith only [hr, sq_nonneg h])
  have hroot := Real.sq_sqrt (show 0 ≤ r by linarith only [hr])
  have ht : t ≤ |h| + 11 * Real.sqrt r := by
    apply le_of_sq_le_sq _ (by linarith only [hn, ha])
    linarith only [ht₂, hmax, hroot, sq_abs h, hr,
      mul_nonneg hn (Real.sqrt_nonneg r)]
  linarith only [ht, hu', ha, hn]

private theorem increment_bound (hr : 3 ≤ r) (herr : |Q - h ^ 2| ≤ 100 * r)
    (ht : Real.sqrt Q ≤ t) (ht₂ : t ^ 2 ≤ max Q 0 + 3 * r)
    (hu : Real.sqrt r ≤ u) (hu' : u ≤ Real.sqrt r + 1)
    (hs : |s| ≤ 1) (hτ : |τ| ≤ 1) (hmatch : 200 * r < Q → τ * h = s * |h|) :
    |s * t - τ * h| * (u + t) ≤ 1000 * r := by
  have ha := Real.one_le_sqrt.mpr (show 1 ≤ r by linarith only [hr])
  have tn := (Real.sqrt_nonneg Q).trans ht
  have un := (Real.sqrt_nonneg r).trans hu
  have hn := abs_nonneg h
  by_cases high : 200 * r < Q
  · -- On a large residual, the correct relative sign converts the error
    -- into a difference of lengths. Multiply it by their sum.
    have hq : 0 ≤ Q := by linarith only [hr, high]
    rw [max_eq_left hq] at ht₂
    have hat : Real.sqrt r ≤ t :=
      (Real.sqrt_le_sqrt (show r ≤ Q by linarith only [hr, high])).trans ht
    have hupp : u + t ≤ 3 * (t + |h|) := by linarith only [hu', ha, hat, hn]
    have hd : |t ^ 2 - h ^ 2| ≤ 103 * r := by
      rw [abs_le]
      constructor
      · linarith only [(Real.sqrt_le_iff.mp ht).2, (abs_le.mp herr).1, hr]
      · linarith only [(abs_le.mp herr).2, ht₂]
    rw [hmatch high, ← mul_sub, abs_mul]
    calc
      _ ≤ |t - (|h|)| * (3 * (t + |h|)) :=
        mul_le_mul (mul_le_of_le_one_left (abs_nonneg _) hs) hupp
          (add_nonneg un tn) (abs_nonneg _)
      _ = 3 * |t ^ 2 - h ^ 2| := by
        rw [← sq_abs h, sq_sub_sq, abs_mul, abs_of_nonneg (add_nonneg tn hn)]
        ring
      _ ≤ 1000 * r := by linarith only [hd, hr]
  · -- On a small residual, both lengths are bounded at the square-root scale.
    have hroot := Real.sq_sqrt (show 0 ≤ r by linarith only [hr])
    have hm : max Q 0 ≤ 200 * r := max_le (le_of_not_gt high) (by linarith only [hr])
    have ht' : t ≤ 20 * Real.sqrt r := by
      apply le_of_sq_le_sq _ (by linarith only [ha])
      linarith only [ht₂, hm, hroot, hr]
    have hh : |h| ≤ 20 * Real.sqrt r := by
      apply abs_le_of_sq_le_sq _ (by linarith only [ha])
      linarith only [(abs_le.mp herr).1, high, hroot, hr]
    have hd : |s * t - τ * h| ≤ 40 * Real.sqrt r := by
      refine (abs_sub _ _).trans ?_
      rw [abs_mul, abs_mul, abs_of_nonneg tn]
      linarith only [ht', hh, mul_le_of_le_one_left tn hs, mul_le_of_le_one_left hn hτ]
    have hb : u + t ≤ 22 * Real.sqrt r := by linarith only [hu', ht', ha]
    exact (mul_le_mul hd hb (add_nonneg un tn) (by linarith only [ha])).trans
      (by linarith only [hroot, hr])

/-- The rounded increment and the walk allowance fit within the observable
tolerance for the difference constraints. -/
theorem precision_forward (hr : 3 ≤ r) (hQr : Q ≤ r ^ 2)
    (herr : |Q - h ^ 2| ≤ 100 * r)
    (ht : Real.sqrt Q ≤ t) (ht' : t ≤ Real.sqrt Q + 1)
    (hu : Real.sqrt r ≤ u) (hu' : u ≤ Real.sqrt r + 1)
    (hs : |s| ≤ 1) (hτ : |τ| ≤ 1) (hmatch : 200 * r < Q → τ * h = s * |h|) :
    |s * t - τ * h| + (10 : ℝ)^9 * (r / (|h| + Real.sqrt r)) ≤
      (10 : ℝ)^12 * (r / (u + t)) := by
  have rp : 0 < r := by linarith only [hr]
  have ha := Real.sqrt_pos.mpr rp
  have ht₂ := (rounded_square hr hQr ht ht').2
  have hb := add_pos_of_pos_of_nonneg (ha.trans_le hu) ((Real.sqrt_nonneg Q).trans ht)
  have h₁ : |s * t - τ * h| ≤ 1000 * (r / (u + t)) := by
    rw [← mul_div_assoc, le_div_iff₀ hb]
    exact increment_bound hr herr ht ht₂ hu hu' hs hτ hmatch
  have h₂ : r / (|h| + Real.sqrt r) ≤ 13 * (r / (u + t)) := by
    rw [← mul_div_assoc, div_le_div_iff₀ (add_pos_of_nonneg_of_pos (abs_nonneg h) ha) hb]
    linarith only [mul_le_mul_of_nonneg_left (denom_upper hr herr ht₂ hu') rp.le]
  linarith only [h₁, h₂, div_nonneg rp.le hb.le]

/-- The observable residual bounds suffice for checking the squared error
of the rounded target, without referring to the true height. -/
private theorem target_square (hr : 3 ≤ r) (hQr : Q ≤ r ^ 2) (hQ : -100 * r ≤ Q)
    (ht : Real.sqrt Q ≤ t) (ht' : t ≤ Real.sqrt Q + 1)
    (hs : |s| ≤ 1) (hlarge : 200 * r < Q → |s| = 1) :
    |(s * t) ^ 2 - Q| ≤ 200 * r := by
  obtain ⟨hlo, hhi⟩ := rounded_square hr hQr ht ht'
  rw [abs_le]
  constructor
  · by_cases high : 200 * r < Q
    · have he : (s * t) ^ 2 = t ^ 2 := by
        rw [mul_pow, ← sq_abs s, hlarge high, one_pow, one_mul]
      linarith only [hr, hlo, he]
    · linarith only [high, sq_nonneg (s * t)]
  · have hn := (Real.sqrt_nonneg Q).trans ht
    have hs' : (s * t) ^ 2 ≤ t ^ 2 := by
      rw [sq_le_sq, abs_mul, abs_of_nonneg hn]
      exact mul_le_of_le_one_left hn hs
    have hm : max Q 0 ≤ Q + 100 * r := by
      exact max_le (by linarith only [hr]) (by linarith only [hQ])
    linarith only [hr, hs', hm, hhi]

/-- A solution of the difference constraints realizes every squared residual
to within a constant times its scale. -/
theorem precision_reverse (hr : 3 ≤ r) (hQr : Q ≤ r ^ 2)
    (ht : Real.sqrt Q ≤ t) (ht' : t ≤ Real.sqrt Q + 1)
    (hu : Real.sqrt r ≤ u) (_hu' : u ≤ Real.sqrt r + 1)
    (hQ : -100 * r ≤ Q) (hs : |s| ≤ 1) (hlarge : 200 * r < Q → |s| = 1)
    (hv : |v - s * t| ≤ (10 : ℝ)^12 * (r / (u + t))) :
    |v ^ 2 - Q| ≤ (10 : ℝ)^26 * r := by
  have rp : 0 < r := by linarith only [hr]
  have ha := Real.sqrt_pos.mpr rp
  have tn := (Real.sqrt_nonneg Q).trans ht
  have hb := add_pos_of_pos_of_nonneg (ha.trans_le hu) tn
  rw [← mul_div_assoc, le_div_iff₀ hb] at hv
  -- The denominator bounds both the square root of the scale and the
  -- absolute size of the target. These control the quadratic and mixed terms.
  have he : |v - s * t| ≤ (10 : ℝ)^12 * Real.sqrt r := by
    apply le_of_mul_le_mul_right _ ha
    calc
      _ ≤ |v - s * t| * (u + t) := mul_le_mul_of_nonneg_left
        (hu.trans (le_add_of_nonneg_right tn)) (abs_nonneg _)
      _ ≤ _ := by rw [mul_assoc, ← sq, Real.sq_sqrt rp.le]; exact hv
  have he₂ : (v - s * t) ^ 2 ≤ (10 : ℝ)^24 * r := by
    have hh := (sq_le_sq₀ (abs_nonneg _) (mul_nonneg (by norm_num) ha.le)).mpr he
    rw [sq_abs, mul_pow, Real.sq_sqrt rp.le] at hh
    norm_num at hh ⊢
    exact hh
  have hm : |(v - s * t) * (s * t)| ≤ (10 : ℝ)^12 * r := by
    rw [abs_mul, abs_mul s, abs_of_nonneg tn]
    exact (mul_le_mul_of_nonneg_left
      ((mul_le_of_le_one_left tn hs).trans (le_add_of_nonneg_left (ha.trans_le hu).le))
      (abs_nonneg _)).trans hv
  have htgt := abs_le.mp (target_square hr hQr hQ ht ht' hs hlarge)
  rw [abs_le]
  constructor
  · linarith only [htgt.1, (abs_le.mp hm).1, sq_nonneg (v - s * t), hr]
  · linarith only [htgt.2, (abs_le.mp hm).2, he₂, hr]

/-- Convert a squared-distance bound to an absolute error for distances.
Small distances need no division. -/
theorem precision_distance (hD : 0 ≤ D) (hd : 0 ≤ d)
    (h : |d ^ 2 - D ^ 2| ≤ (10 : ℝ)^26 * (D + 3)) :
    |d - D| ≤ (10 : ℝ)^28 := by
  by_cases hsum : 1 ≤ d + D
  · rw [sq_sub_sq, abs_mul, abs_of_nonneg (add_nonneg hd hD)] at h
    apply le_of_mul_le_mul_left _ (show 0 < d + D by linarith only [hsum])
    linarith only [h, hsum, hd]
  · rw [abs_le]
    constructor <;> linarith only [hsum, hd, hD]

end PlaneFit
