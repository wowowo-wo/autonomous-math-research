import Quasiflats.Translation
import Quasiflats.Rounding

/-! # Uniform properness and finiteness of the balls of translation lengths -/


namespace Quasiflats
noncomputable section
open Finset Equiv

namespace Action
variable {n : ℕ} {X : Type*} [Nonempty X] (A : Action n X)

theorem finite_ball (pr : A.Proper) (R : ℝ) : Set.Finite {v | A.tau v ≤ R} := by
  by_contra h
  have inf : Set.Infinite {v | A.tau v ≤ R} := h
  obtain ⟨k,w⟩ := pr (|R|+1) (by positivity)
  obtain ⟨S,s,m⟩ := inf.exists_subset_card_eq (k+1)
  obtain ⟨x,near⟩ := A.simultaneous S (show (0:ℝ) < 1 by norm_num)
  have bound := w x S fun v hv =>
    (near v hv).trans (add_le_add_left (le_trans (s hv) (le_abs_self R)) 1)
  omega

theorem length (pr : A.Proper) : Size A.tau where
  nn := A.tau_nn
  zero := by simpa using A.power 0 0
  neg := A.reverse
  add := A.subadd
  hom := A.power
  finite := A.finite_ball pr

end Action

theorem Size.positive {n : ℕ} {t : L n → ℝ} (s : Size t) (v : L n) (ne : v ≠ 0) :
    0 < t v := by
  by_contra! bad
  have z := le_antisymm bad (s.nn _)
  have a : ∃ i, v i ≠ 0 := by
    by_contra! zero
    exact ne (funext zero)
  obtain ⟨i,hi⟩ := a
  have inj : Function.Injective (fun k : ℕ => k • v) := by
    intro a b h
    have e := congrFun h i
    simp only [Pi.smul_apply,nsmul_eq_mul] at e
    exact Nat.cast_injective (R := ℤ) (mul_right_cancel₀ hi e)
  apply (s.finite 0).not_infinite
  refine (Set.infinite_range_of_injective inj).mono ?_
  rintro _ ⟨k,rfl⟩
  change t (k • v) ≤ 0
  rw [s.hom,z,mul_zero]

end
end Quasiflats
