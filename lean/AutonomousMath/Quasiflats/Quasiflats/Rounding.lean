import Quasiflats.Size
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Module.Pi
import Mathlib.Tactic.Abel

/-! # Rounding integer displacements -/


namespace Quasiflats
noncomputable section
open Finset Equiv

variable {n : ℕ} {t : L n → ℝ}

def total (t : L n → ℝ) := ∑ i : Fin n, t (Pi.single i 1)

theorem divide (v : L n) (k : ℕ) (hk : 0 < k) :
    ∃ w z : L n, v = k • w + z ∧ ∀ i, |z i| ≤ (k : ℤ) := by
  refine ⟨fun i => v i / k, fun i => v i % k,?_,?_⟩
  · funext i
    simp only [Pi.add_apply,nsmul_eq_mul]
    exact (Int.mul_ediv_add_emod (v i) k).symm
  intro i
  rw [abs_of_nonneg (Int.emod_nonneg _ (by omega))]
  exact (Int.emod_lt_of_pos _ (by omega)).le

theorem Size.sum (s : Size t) (a : Fin n → L n) (S : Finset (Fin n)) :
    t (∑ i ∈ S, a i) ≤ ∑ i ∈ S, t (a i) := by
  induction S using Finset.induction_on with
  | empty => simp [s.zero]
  | @insert i S hi ih =>
    rw [sum_insert hi, sum_insert hi]
    exact (s.add _ _).trans (add_le_add_right ih _)

theorem Size.scalar (s : Size t) (v : L n) (m : ℤ) : t (m • v) = (m.natAbs:ℝ)* t v := by
  cases m with
  | ofNat k => simpa using s.hom k v
  | negSucc k =>
    rw [Int.negSucc_eq,neg_zsmul,s.neg,← Nat.cast_succ,natCast_zsmul,s.hom]
    rw [Int.natAbs_neg,Int.natAbs_natCast]

theorem Size.box (s : Size t) (v : L n) (k : ℕ) (h : ∀ i, |v i| ≤ (k : ℤ)) :
    t v ≤ k * total t := by
  let w (i : Fin n) : L n := v i • (Pi.single i 1 : L n)
  have repr : ∑ i, w i = v := by
    funext j
    rw [Finset.sum_apply, Finset.sum_eq_single j]
    · simp [w]
    · intro i _ ne
      simp [w,Pi.single_eq_of_ne ne.symm]
    simp
  conv_lhs => rw [← repr]
  refine (s.sum w univ).trans ?_
  unfold total
  rw [Finset.mul_sum]
  apply sum_le_sum
  intro i _
  unfold w
  rw [s.scalar]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (by have := h i; rw [← Int.natCast_natAbs] at this; omega)) (s.nn _)

end
end Quasiflats
