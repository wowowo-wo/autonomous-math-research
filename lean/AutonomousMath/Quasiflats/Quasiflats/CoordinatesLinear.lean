import Quasiflats.Rounding
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-! # An integer basis for coarse coordinates

We maximize the absolute determinant among matrices whose columns lie in a
fixed finite ball. The columns need only span a sublattice of finite index.
Cramer's identities compare the given length to the resulting coordinates.
-/

namespace Quasiflats
namespace Frame

open Finset Matrix
noncomputable section

variable {n : ℕ} {t : L n → ℝ} {B : ℝ}
abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℤ

/-- The coordinate of a lattice point relative to an integer matrix. -/
def axis (W : Mat n) (i : Fin n) : L n →+ ℝ where
  toFun v := (W.cramer v i : ℝ) / (W.det : ℝ)
  map_zero' := by simp
  map_add' v w := by simp [add_div]

/-- The two upper bounds from a maximal determinant, one for column
lengths and one for the coordinates of all vectors in the same ball. -/
structure Good (t : L n → ℝ) (B : ℝ) (W : Mat n) : Prop where
  det : W.det ≠ 0
  col : ∀ i, t (Wᵀ i) ≤ B
  unit : ∀ v, t v ≤ B → ∀ i, |axis W i v| ≤ 1

theorem choose (s : Size t) (h : ∀ i : Fin n, t (Pi.single i 1) ≤ B) :
    ∃ W : Mat n, Good t B W := by
  classical
  let P := {W : Mat n | ∀ i, t (Wᵀ i) ≤ B}
  have fin : P.Finite := by
    have hf := Set.Finite.pi' (t := fun _ : Fin n => {v | t v ≤ B}) (fun _ => s.finite B)
    exact hf.preimage (f := fun W : Mat n => fun i => Wᵀ i)
      (fun W _ V _ e => Matrix.transpose_injective e)
  have one : (1 : Mat n) ∈ P := by
    intro i
    rw [transpose_one, show (1 : Mat n) i = Pi.single i 1 from
      funext fun _ => Matrix.one_eq_pi_single]
    exact h i
  obtain ⟨W, hW, hm⟩ := exists_max_image fin.toFinset (fun W => |W.det|)
    ⟨1, fin.mem_toFinset.mpr one⟩
  have hd : W.det ≠ 0 := by
    have h1 := hm 1 (fin.mem_toFinset.mpr one)
    intro e
    simp [e] at h1
  have hc := fin.mem_toFinset.mp hW
  refine ⟨W, hd, hc, ?_⟩
  intro v hv i
  have h' : W.updateCol i v ∈ P := by
    intro j
    by_cases e : j = i
    · subst j
      rw [show (W.updateCol i v)ᵀ i = v by ext; exact updateCol_self]
      exact hv
    · rw [show (W.updateCol i v)ᵀ j = Wᵀ j by ext; exact updateCol_ne e]
      exact hc j
  have hm' := hm (W.updateCol i v) (fin.mem_toFinset.mpr h')
  change |(W.cramer v i : ℝ) / (W.det : ℝ)| ≤ 1
  rw [abs_div, div_le_one (abs_pos.mpr (Int.cast_ne_zero.mpr hd)), cramer_apply]
  exact_mod_cast hm'

private theorem int_hom (s : Size t) (k : ℤ) (v : L n) :
    t (k • v) = |(k : ℝ)| * t v := by
  rw [s.scalar, ← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]

variable {W : Mat n}

theorem Good.lower (g : Good t B W) (s : Size t) (v : L n) :
    t v ≤ ∑ i, B * |axis W i v| := by
  have key : (∑ i, W.cramer v i • Wᵀ i) = W.det • v := by
    rw [← W.mulVec_cramer v]
    ext i
    simp [Matrix.mulVec, dotProduct, mul_comm]
  have hd : 0 < |(W.det : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr g.det)
  apply (mul_le_mul_iff_right₀ hd).mp
  rw [← int_hom s, ← key, mul_sum]
  refine (s.sum (fun i => W.cramer v i • Wᵀ i) univ).trans ?_
  apply sum_le_sum
  intro i _
  rw [int_hom s]
  refine (mul_le_mul_of_nonneg_left (g.col i) (abs_nonneg _)).trans ?_
  change _ ≤ |(W.det : ℝ)| * (B * |(W.cramer v i : ℝ) / (W.det : ℝ)|)
  rw [abs_div, mul_left_comm, mul_div_cancel₀ _ hd.ne', mul_comm]

/-- All integer coordinate vectors occur, possibly on a proper sublattice. -/
theorem Good.integral (g : Good t B W) (z : L n) :
    ∃ v : L n, ∀ i, axis W i v = (z i : ℝ) := by
  refine ⟨∑ j, z j • Wᵀ j, ?_⟩
  intro i
  have h (j : Fin n) : W.cramer (Wᵀ j) = Pi.single j W.det :=
    W.cramer_row_self (Wᵀ j) j fun _ => rfl
  change ((W.cramer _ i : ℤ) : ℝ) / (W.det : ℝ) = _
  rw [div_eq_iff (Int.cast_ne_zero.mpr g.det)]
  simp only [map_sum, Finset.sum_apply, map_zsmul, h]
  rw [sum_eq_single i]
  · simp
  · intro j _ ne
    simp [Pi.single_eq_of_ne ne.symm]
  simp

end
end Frame
end Quasiflats
