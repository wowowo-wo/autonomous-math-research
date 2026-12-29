import Quasiflats.Euclidean
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Ring

/-! # Averaging a squared linear form on the sign cube -/


namespace Quasiflats
noncomputable section
open Finset Equiv

namespace Cube
variable {n : ℕ}

abbrev Choice (n : ℕ) := Fin n → Bool
def sign (s : Choice n) (i : Fin n) : ℝ := if s i then 1 else -1

def change (i : Fin n) (s : Choice n) (j : Fin n) : Bool := if j = i then !(s j) else s j

def flip (i : Fin n) : Equiv.Perm (Choice n) where
  toFun := change i
  invFun := change i
  left_inv s := by funext j; by_cases h : j = i <;> simp [change,h]
  right_inv s := by funext j; by_cases h : j = i <;> simp [change,h]

theorem cancel (c d : ℝ) {i j : Fin n} (ne : i ≠ j) :
    ∑ s : Choice n, sign s i * c * (sign s j * d) = 0 := by
  let f (s : Choice n) := sign s i * c * (sign s j * d)
  have h (s : Choice n) : f (flip i s) = -f s := by
    have t : sign (flip i s) i = - sign s i := by
      change sign (change i s) i = _
      cases w : s i <;> simp [sign,change,w]
    have u : sign (flip i s) j = sign s j := by
      change sign (change i s) j = _
      simp [sign,change,ne.symm]
    unfold f
    rw [t,u,neg_mul,neg_mul]
  have q := Equiv.sum_comp (flip i) f
  simp_rw [h, sum_neg_distrib] at q
  change ∑ s, f s = 0
  linarith

theorem moment (w : Fin n → ℝ) :
    (∑ s : Choice n, (∑ i, sign s i * w i)^2) =
      Fintype.card (Choice n) * (∑ i, (w i)^2) := by
  simp only [sq,Finset.sum_mul,Finset.mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [sum_comm,sum_eq_single i]
  · have eq (s : Choice n) : sign s i * w i * (sign s i * w i) = w i * w i := by
      cases h : s i <;> simp [sign,h]
    simp [eq,nsmul_eq_mul]
  · intro j _ ne
    exact cancel _ _ ne
  simp

end Cube

end
end Quasiflats
