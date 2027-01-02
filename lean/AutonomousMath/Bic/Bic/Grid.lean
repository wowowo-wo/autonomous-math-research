import Bic.Shoulders
import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-! # A positive fraction of the sampled offsets have small errors -/
noncomputable section
open Finset
namespace Bic.Rank.Grid

def rows (D L ε : ℝ) := ⌊D^2/(32*L*ε)⌋₊+1
def cols (D ρ : ℝ) := ⌊D/(128*ρ)⌋₊+1
def tilt (D ε : ℝ) (i : ℕ) := i*ε/D
def offset (ρ : ℝ) (j : ℕ) := (j+1:ℝ)*ρ
abbrev Idx := ℕ × ℕ
def rect (L D ε ρ : ℝ) := range (rows D L ε) ×ˢ range (cols D ρ)

variable {L D ε ρ κ : ℝ}

lemma col_lower (hρ : 0 < ρ) : D ≤ 128*(cols D ρ : ℝ)*ρ := by
  have h := (div_lt_iff₀ (by positivity : 0 < 128*ρ)).mp (Nat.lt_floor_add_one (D/(128*ρ)))
  unfold cols
  push_cast
  linarith

lemma row_lower (hL : 0 < L) (hε : 0 < ε) :
    D^2 ≤ 32*(rows D L ε : ℝ)*L*ε := by
  have h := (div_lt_iff₀ (by positivity : 0 < 32*L*ε)).mp (Nat.lt_floor_add_one (D^2/(32*L*ε)))
  unfold rows
  push_cast
  linarith

lemma col_upper (H : Regime L D ε ρ κ) {j : ℕ} (hj : j ≤ cols D ρ + 1) :
    (j:ℝ)*ρ ≤ D/64 := by
  have hp := H.mesh
  have hd := H.pos
  have h := (le_div_iff₀ (by positivity : 0 < 128*ρ)).mp
    (Nat.floor_le (by positivity : 0 ≤ D/(128*ρ)))
  have hk : (j : ℝ) ≤ (cols D ρ : ℝ)+1 := by exact_mod_cast hj
  unfold cols at hk
  push_cast at hk
  linarith only [mul_le_mul_of_nonneg_right hk hp.le,h,H.mesh_small,hp]

lemma row_upper (H : Regime L D ε ρ κ) {i : ℕ} (hi : i < rows D L ε) :
    tilt D ε i * L ≤ D/32 := by
  have hL := H.len
  have hε := H.eps
  have hd := H.pos
  have h := (le_div_iff₀ (by positivity : 0 < 32*L*ε)).mp
    (Nat.floor_le (by positivity : 0 ≤ D^2/(32*L*ε)))
  have hk : (i:ℝ) ≤ (⌊D^2/(32*L*ε)⌋₊:ℝ) := by exact_mod_cast Nat.le_of_lt_succ hi
  unfold tilt
  rw [div_mul_eq_mul_div,div_le_iff₀ hd]
  linarith only [h,mul_le_mul_of_nonneg_right hk (mul_pos hL hε).le]

/-- Telescope over a fixed slope. -/
lemma row_mass (H : Regime L D ε ρ κ) (U : ℕ → ℝ)
    (h₀ : U 0 ≤ U 1 + 3*ρ)
    (h₁ : U (cols D ρ+1) ≤ U (cols D ρ) + 3*ρ) :
    ∑ j ∈ range (cols D ρ), (U (j+2)+U j-2*U (j+1)+12*ε) ≤
      (cols D ρ:ℝ)*(780*ε) := by
  have ht := sum_range_sub (fun j => U (j+1)-U j) (cols D ρ)
  have hb : ρ ≤ 128*cols D ρ*ε := by
    apply le_of_mul_le_mul_right _ H.mesh
    linarith only [H.grid,mul_le_mul_of_nonneg_right (col_lower (D := D) H.mesh) H.eps.le]
  simp only [Nat.zero_add] at ht
  simp_rw [show ∀ j : ℕ, U (j+2)+U j-2*U (j+1)+12*ε =
    (U (j+1+1)-U (j+1)-(U (j+1)-U j))+12*ε by intro j; ring]
  rw [sum_add_distrib,sum_const,card_range,nsmul_eq_mul]
  linarith only [ht,h₀,h₁,hb]

end Bic.Rank.Grid
