import Bic.Sector
import Bic.Proper

/-! # Pairs of antipodes at successively smaller angular separations -/
open Set Filter
noncomputable section
namespace Bic.Sector
set_option maxHeartbeats 1000000

def ρ : ℝ := 1/1000
def tilt (j : ℕ) : ℝ := (1/8000)*(1/2:ℝ)^j
def rise (j : ℕ) : ℝ := Real.sqrt (ρ^2-(tilt j)^2/4)
def width (j : ℕ) := (tilt j)^2

theorem tilt_bound (j : ℕ) : 0 < tilt j ∧ tilt j ≤ 1/8000 := by
  unfold tilt
  exact ⟨by positivity, mul_le_of_le_one_right (by norm_num)
    (pow_le_one₀ (by norm_num) (by norm_num))⟩
theorem rise_bound (j : ℕ) : 0 ≤ rise j ∧ rise j ≤ ρ ∧ (rise j)^2 = ρ^2-(tilt j)^2/4 := by
  obtain ⟨ha,hb⟩ := tilt_bound j
  have he : (rise j)^2 = ρ^2-(tilt j)^2/4 :=
    Real.sq_sqrt (by unfold ρ; nlinarith)
  refine ⟨Real.sqrt_nonneg _,?_,he⟩
  have hr : 0 ≤ ρ := by unfold ρ; norm_num
  nlinarith [sq_nonneg (tilt j)]

theorem width_bound (j : ℕ) : 0 < width j ∧ width j ≤ ρ/4 := by
  obtain ⟨ha,hb⟩ := tilt_bound j
  unfold width ρ
  constructor <;> nlinarith

theorem width_zero : Tendsto width atTop (nhds 0) := by
  have he := ((tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).const_mul (1/8000)).pow 2
  rw [mul_zero,zero_pow (by decide : 2 ≠ 0)] at he
  exact he

def posEnd (j : ℕ) : Sector :=
  ⟨1+tilt j,5*ρ+rise j, by
    have := (rise_bound j).1
    unfold ρ
    positivity,by
    have a := (rise_bound j).2.1
    have b := (tilt_bound j).1
    unfold ρ at *
    linarith⟩

def negEnd (j : ℕ) : Sector :=
  ⟨1-tilt j,5*ρ-rise j,by
    have a := (rise_bound j).2.1
    unfold ρ at *
    linarith, by
    have a := (rise_bound j).1
    have b := (tilt_bound j).2
    unfold ρ
    linarith⟩

theorem opposite (j : ℕ) : gauge (posEnd j) (negEnd j) = 2*ρ := by
  unfold gauge cost
  simp only [posEnd,negEnd]
  have hn := (tilt_bound j).1
  have hl := (tilt_bound j).2
  have he := (rise_bound j).2.2
  have hr : 0 ≤ ρ := by unfold ρ; norm_num
  rw [show 1+tilt j - (1-tilt j) = 2*tilt j by ring,
      show 5*ρ+rise j - (5*ρ-rise j) = 2*rise j by ring]
  have hx : ell (2*tilt j) (2*rise j) = 2*ρ := by
    apply (sq_eq_sq₀ (ell_nonneg _ _) (by positivity)).mp
    rw [ell_sq]
    linarith
  rw [hx,abs_of_pos (by positivity)]
  exact max_eq_right (by unfold ρ; linarith)

theorem tilt_sep (i j : ℕ) (hij : i ≠ j) :
    width i + width j ≤ 8*(tilt i-tilt j)^2 := by
  have hn (k l : ℕ) (he : k < l) : 2*tilt l ≤ tilt k := by
    have hm := pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 1/2)
      (by norm_num : (1:ℝ)/2 ≤ 1) (show k+1 ≤ l from he)
    rw [pow_succ] at hm
    unfold tilt
    linarith
  have hp := (tilt_bound i).1
  have hq := (tilt_bound j).1
  unfold width
  rcases lt_or_gt_of_ne hij with h|h
  · nlinarith [hn i j h,mul_nonneg (sub_nonneg.mpr (hn i j h)) hp.le]
  · nlinarith [hn j i h,mul_nonneg (sub_nonneg.mpr (hn j i h)) hq.le]
end Bic.Sector
