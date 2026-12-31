import RootedBallCounts.UpperExponential

/-! Rounding the two incidence budgets. -/
namespace RootedBallCounts.Numeric
open Real
noncomputable section

variable {n R s q : ℕ} {r e L : ℝ}

def exceptional (n s : ℕ) (L : ℝ) : ℝ := 2 * ((n:ℝ) * L) / ((s : ℝ)+1)

def total (n s q Δ : ℕ) (L r e : ℝ) : ℝ :=
  min ((1-r^2)*n*(1+q*e)/r^2 + exceptional n s L) ((n:ℝ)*Δ)

def rate (n R Δ : ℕ) (L : ℝ) : ℝ :=
  min (Δ:ℝ) (exp (constant L * log (2*((n:ℝ)/R)) / R) - 1)

theorem rate_nonneg (a : Scale n R s q) (hL : 0 ≤ L) (Δ : ℕ) :
    0 ≤ rate n R Δ L := by
  apply le_min (Nat.cast_nonneg _)
  have hy : 0 ≤ log (2*((n:ℝ)/R)) := log_nonneg (by linarith [a.ratio])
  apply sub_nonneg.mpr
  apply one_le_exp
  unfold constant
  positivity

theorem sparse_bound (a : Scale n R s q) (hL : 0 ≤ L) :
    exceptional n s L ≤ 40000*L*((n:ℝ)/R) := by
  rw [exceptional, ← mul_div_assoc, div_le_div_iff₀ (by positivity) a.rpos]
  have h := mul_le_mul_of_nonneg_left a.radius (mul_nonneg (Nat.cast_nonneg (α := ℝ) n) hL)
  linarith only [h,mul_nonneg (Nat.cast_nonneg (α := ℝ) n) hL]

theorem ceilings (a : Scale n R s q) (hL : 0 ≤ L)
    (hr : r = exp (-3 * log (2*(q:ℝ)) / s)) (he : (1-r^s)*e = r^s) (Δ : ℕ) :
    (↑⌈total n s q Δ L r e⌉₊ : ℝ) ≤
      2 * n * rate n R Δ L + (40000*L+1)*((n:ℝ)/R) ∧
    (↑⌈exceptional n s L⌉₊ : ℝ) ≤ (40000*L+1)*((n:ℝ)/R) := by
  have small := sparse_bound a hL
  have ex : 0 ≤ exceptional n s L := by unfold exceptional; positivity
  obtain ⟨rp,rs,ep,eq⟩ := tail_bounds a hr he
  have h2 : 0 ≤ 1-r^2 := sub_nonneg.mpr (pow_le_one₀ rp.le rs.le)
  have start : 0 ≤ total n s q Δ L r e := by
    unfold total
    apply le_min <;> positivity
  have big : total n s q Δ L r e ≤ 2 * n * rate n R Δ L + exceptional n s L := by
    let t := exp (constant L * log (2*((n:ℝ)/R)) / R) - 1
    by_cases h : (Δ:ℝ) ≤ t
    · rw [rate, min_eq_left h]
      apply (min_le_right _ _).trans
      linarith only [ex, mul_nonneg (Nat.cast_nonneg (α := ℝ) n) (Nat.cast_nonneg (α := ℝ) Δ)]
    · rw [rate, min_eq_right (le_of_not_ge h)]
      apply (min_le_left _ _).trans
      refine add_le_add ?_ le_rfl
      have upper := incidence_rate a hL hr
      have nonneg := div_nonneg h2 (sq_nonneg r)
      have mul := mul_le_mul_of_nonneg_left eq (mul_nonneg (Nat.cast_nonneg (α := ℝ) n) nonneg)
      have le := mul_le_mul_of_nonneg_left upper (Nat.cast_nonneg (α := ℝ) n)
      rw [show (1-r^2)*n*(1+(q:ℝ)*e)/r^2 = n*((1-r^2)/r^2)*(1+(q:ℝ)*e) by ring]
      linarith only [le,mul]
  exact ⟨by linarith only [big,small,a.ratio,Nat.ceil_lt_add_one start],
    by linarith only [small,a.ratio,Nat.ceil_lt_add_one ex]⟩

end
end RootedBallCounts.Numeric
