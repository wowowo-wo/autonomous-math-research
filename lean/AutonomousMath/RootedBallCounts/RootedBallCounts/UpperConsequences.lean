import RootedBallCounts.UpperUniform

/-! Two consequences of the uniform bound: no degree dependence in the
large-radius range and the minimum of the two terms for bounded degree. -/
namespace RootedBallCounts.Numeric
open Real
variable {n R C Δ f : ℝ}

theorem exp_estimate {x : ℝ} (hx : 0 ≤ x) (hc : x ≤ C) :
    exp x - 1 ≤ x * exp C := by
  have le := mul_le_mul_of_nonneg_right (add_one_le_exp (-x)) (exp_nonneg x)
  rw [← exp_add, neg_add_cancel, exp_zero] at le
  linarith only [le,mul_le_mul_of_nonneg_left (exp_le_exp.mpr hc) hx]

/-- No dependence on the degree remains once the radius exceeds the log. -/
theorem large (hn : 2 ≤ n) (hr : 1 ≤ R) (hrn : R ≤ n) (hc : 0 ≤ C)
    (big : log (2*n/R) ≤ R)
    (h : f ≤ C * (n/R * log n +
      n * log (2*n/R) * min Δ (exp (C * log (2*n/R) / R) - 1))) :
    f ≤ C * (1 + C * exp C) * (n/R * (log n + log (2*n/R)^2)) := by
  have np : 0 ≤ n := by linarith
  have rp : 0 < R := by linarith
  have yp : 0 ≤ log (2*n/R) := log_nonneg ((le_div_iff₀ rp).mpr (by linarith))
  have zp := log_nonneg (show 1 ≤ n by linarith)
  have upper : C * log (2*n/R) / R ≤ C :=
    (div_le_iff₀ rp).mpr (mul_le_mul_of_nonneg_left big hc)
  have lemma1 := exp_estimate (by positivity) upper
  have major := mul_le_mul_of_nonneg_left (le_trans (min_le_right Δ _) lemma1)
    (mul_nonneg np yp)
  have eq : n * log (2*n/R) * (C * log (2*n/R) / R * exp C) =
      C * exp C * (n/R * log (2*n/R)^2) := by ring
  rw [eq] at major
  apply h.trans
  rw [mul_assoc C (1+_)]
  apply mul_le_mul_of_nonneg_left _ hc
  have t := mul_nonneg (mul_nonneg hc (exp_nonneg C)) (mul_nonneg (div_nonneg np rp.le) zp)
  linarith only [major,t,mul_nonneg (div_nonneg np rp.le) (sq_nonneg (log (2*n/R)))]

theorem bounded (hn : 2 ≤ n) (hr : 1 ≤ R) (hrn : R ≤ n) (hc : 0 ≤ C) (hd : 0 ≤ Δ)
    (h : f ≤ C * (n/R * log n +
      n * log (2*n/R) * min Δ (exp (C * log (2*n/R) / R) - 1))) :
    f ≤ C * (1 + 2*Δ + C * exp C) * min (n * log n) (n/R * (log n + log (2*n/R)^2)) := by
  have np : 0 < n := by linarith
  have rp : 0 < R := by linarith
  have yp : 0 ≤ log (2*n/R) := log_nonneg ((le_div_iff₀ rp).mpr (by linarith))
  have zp := log_nonneg (show 1 ≤ n by linarith)
  have cp := mul_nonneg hc (exp_nonneg C)
  have pos : 0 ≤ C * (1 + 2*Δ + C * exp C) := by positivity
  have x := div_nonneg np.le rp.le
  have p1 := mul_nonneg x zp
  have p2 := mul_nonneg x (sq_nonneg (log (2*n/R)))
  have major := mul_le_mul_of_nonneg_left (min_le_left Δ (exp (C * log (2*n/R) / R) - 1))
    (mul_nonneg np.le yp)
  rw [mul_min_of_nonneg _ _ pos]
  apply le_min
  · have y : log (2*n/R) ≤ 2 * log n := by
      have le := log_le_log (show 0 < 2*n/R by positivity)
        (show 2*n/R ≤ n^2 from (div_le_iff₀ rp).mpr (by
          linarith only [mul_le_mul_of_nonneg_right hn np.le,
            mul_le_mul_of_nonneg_left hr (sq_nonneg n)]))
      rw [log_pow] at le
      norm_num at le
      exact le
    have xle : n/R ≤ n := (div_le_iff₀ rp).mpr (le_mul_of_one_le_right np.le hr)
    apply h.trans
    rw [mul_assoc C (1+_+_)]
    apply mul_le_mul_of_nonneg_left _ hc
    linarith only [major,mul_le_mul_of_nonneg_right xle zp,
      mul_le_mul_of_nonneg_left y (mul_nonneg np.le hd),mul_nonneg cp (mul_nonneg np.le zp)]
  · by_cases big : log (2*n/R) ≤ R
    · exact (large hn hr hrn hc big h).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (by linarith) hc) (by positivity))
    have yl : n * log (2*n/R) ≤ n/R * log (2*n/R)^2 := by
      calc
        _ = n/R * log (2*n/R) * R := by field_simp
        _ ≤ n/R * log (2*n/R) * log (2*n/R) :=
          mul_le_mul_of_nonneg_left (le_of_not_ge big) (mul_nonneg x yp)
        _ = _ := by ring
    apply h.trans
    rw [mul_assoc C (1+_+_)]
    apply mul_le_mul_of_nonneg_left _ hc
    linarith only [major,mul_le_mul_of_nonneg_right yl hd,p2,
      mul_nonneg cp p1,mul_nonneg cp p2,mul_nonneg hd p1,mul_nonneg hd p2]

end RootedBallCounts.Numeric
