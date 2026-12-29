import Quasiflats.Length
import Quasiflats.Global

/-! # Equivariant refined lattice maps -/


namespace Quasiflats
noncomputable section
open Finset Equiv

namespace Action
variable {n q : ℕ} {X : Type*} [Nonempty X] (A : Action n X)

theorem fine (pr : A.Proper) (hq : 0 < q) {ε : ℝ} (he : 0 < ε) (small : ε ≤ 1/2) :
    ∃ F : L n → X, A.Period q F ∧ Function.Injective F ∧ ∀ u v,
      (1-ε)*(A.tau (u-v)/q) ≤ A.d (F u) (F v) ∧
      A.d (F u) (F v) ≤ (1+ε/q)*(A.tau (u-v)/q) := by
  obtain ⟨F,p,h⟩ := A.refined (A.length pr) hq he small
    (fun S _ h => A.smooth hq S h) (A.length pr).positive
  refine ⟨F,p,?_,h⟩
  intro u v eq
  by_contra ne
  have a := (A.length pr).positive _ (sub_ne_zero.mpr ne)
  have b : 0 < (1-ε)*(A.tau (u-v)/q) :=
    mul_pos (by linarith) (div_pos a (Nat.cast_pos.mpr hq))
  have bad := b.trans_le (h u v).1
  rw [eq,A.diag] at bad
  exact (lt_irrefl _) bad

omit [Nonempty X] in
theorem Period.invariant {F : L n → X} {A : Action n X} (h : A.Period q F) (v : L n) :
    A.act v '' (Set.range F) = Set.range F := by
  ext x
  constructor
  · rintro ⟨_,⟨u,rfl⟩,rfl⟩
    exact ⟨_,h u v⟩
  rintro ⟨u,rfl⟩
  exact ⟨_,⟨u - q • v,rfl⟩,by rw [← h,sub_add_cancel]⟩

end Action

end
end Quasiflats
