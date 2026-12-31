import Light.Layer
import Mathlib.Analysis.Real.Sqrt

namespace Light.Slit
noncomputable section
abbrev Point := ℝ × ℝ
def inside (ρ L : ℝ) (p : Point) : Prop :=
  0 ≤ p.1 ∧ p.1 ≤ L ∧ |p.2| ≤ ρ * min p.1 (L - p.1)
def core (ρ L : ℝ) (p : Point) : Prop :=
  0 < p.1 ∧ p.1 < L ∧ |p.2| < ρ * min p.1 (L - p.1)
def gauge (ρ x y : ℝ) : ℝ :=
  max |x| (Real.sqrt (x^2+y^2) / Real.sqrt (1+ρ^2))

variable {ρ L : ℝ}

theorem gauge_horiz {x y : ℝ} (hp : 0 < ρ) (h : |y| ≤ ρ*|x|) :
    gauge ρ x y = |x| := by
  apply max_eq_left
  apply (div_le_iff₀ (by positivity : 0 < Real.sqrt (1+ρ^2))).mpr
  have h' := pow_le_pow_left₀ (abs_nonneg _) h 2
  rw [sq_abs, mul_pow, sq_abs] at h'
  apply (Real.sqrt_le_iff).mpr
  refine ⟨by positivity, ?_⟩
  rw [mul_pow, sq_abs, Real.sq_sqrt (by positivity)]
  linarith

theorem gauge_vert (ρ y : ℝ) : gauge ρ 0 y ≤ |y| := by
  unfold gauge
  rw [abs_zero,zero_pow (by decide : 2 ≠ 0),zero_add,Real.sqrt_sq_eq_abs]
  exact max_le (abs_nonneg _) <| div_le_self (abs_nonneg _) <|
    Real.one_le_sqrt.mpr (by nlinarith [sq_nonneg ρ])

theorem gauge_height (hp : 0 < ρ) (hr : ρ ≤ 1) (x y : ℝ) :
    |y| ≤ 2 * gauge ρ x y := by
  have h : Real.sqrt (1 + ρ^2) ≤ 2 :=
    Real.sqrt_le_iff.mpr ⟨by norm_num,by nlinarith⟩
  calc
    |y| = Real.sqrt (y^2) := (Real.sqrt_sq_eq_abs _).symm
    _ ≤ Real.sqrt (x^2 + y^2) := Real.sqrt_le_sqrt (le_add_of_nonneg_left (sq_nonneg _))
    _ ≤ gauge ρ x y * Real.sqrt (1 + ρ^2) :=
      (div_le_iff₀ (by positivity)).mp (le_max_right _ _)
    _ ≤ gauge ρ x y * 2 :=
      mul_le_mul_of_nonneg_left h ((abs_nonneg x).trans (le_max_left _ _))
    _ = _ := mul_comm _ _

def mark (ρ L : ℝ) (n i : ℕ) : Point :=
  (L/2, -(ρ*L/8) + i*(ρ*L/4)/(n:ℝ))

variable {n i : ℕ}
theorem mark_zero (ρ L : ℝ) (n : ℕ) : (mark ρ L n 0).2 = -(ρ*L/8) := by
  simp [mark]

theorem mark_end (ρ L : ℝ) (hn : 0 < n) : (mark ρ L n n).2 = ρ*L/8 := by
  simp only [mark]
  field_simp
  ring

theorem mark_width (hp : 0 < ρ) (hl : 0 < L) (hn : 0 < n) (hi : i ≤ n) :
    |(mark ρ L n i).2| ≤ ρ*L/8 := by
  have h : (i:ℝ)*(ρ*L/4)/(n:ℝ) ≤ ρ*L/4 := by
    rw [div_le_iff₀ (by positivity),mul_comm (ρ*L/4)]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hi) (by positivity)
  exact abs_le.mpr ⟨le_add_of_nonneg_right (by positivity), by simp only [mark];linarith⟩

theorem mark_inside (hp : 0 < ρ) (hl : 0 < L) (hn : 0 < n) (hi : i ≤ n) :
    inside ρ L (mark ρ L n i) := by
  refine ⟨half_pos hl |>.le, half_le_self hl.le, (mark_width hp hl hn hi).trans ?_⟩
  change _ ≤ ρ * min (L/2) (L - L/2)
  rw [show L - L/2 = L/2 by ring,min_self]
  nlinarith

theorem mark_step (hp : 0 < ρ) (hl : 0 < L) (hn : 0 < n) (i : ℕ) :
    gauge ρ 0 ((mark ρ L n (i+1)).2 - (mark ρ L n i).2) ≤ ρ*L/4/(n:ℝ) := by
  refine (gauge_vert _ _).trans ?_
  simp only [mark,Nat.cast_add,Nat.cast_one]
  ring_nf
  rw [abs_of_nonneg (by positivity)]

end
end Light.Slit
