import Quasiflats.Action

/-! # The infimum of the displacement function -/


namespace Quasiflats
noncomputable section
open Finset Equiv

namespace Action
variable {n : ℕ} {X : Type*} (A : Action n X)

theorem tau_le (v : L n) (x : X) : A.tau v ≤ A.d x (A.act v x) := by
  have bd : BddBelow (Set.range fun x => A.d x (A.act v x)) := by
    refine ⟨0,?_⟩
    rintro _ ⟨y,rfl⟩
    exact A.nn _ _
  exact csInf_le bd ⟨x,rfl⟩

theorem steps (v : L n) (x : X) (m : ℕ) :
    A.d x (A.act (m • v) x) ≤ m * A.d x (A.act v x) := by
  induction m with
  | zero => simp [A.zero,A.diag]
  | succ m ih =>
    rw [succ_nsmul,A.add,Nat.cast_succ,add_mul,one_mul]
    have h := A.tri x (A.act (m • v) x) (A.act (m • v) (A.act v x))
    rw [A.iso] at h
    exact h.trans (add_le_add_left ih _)

variable [Nonempty X]

theorem optimal (v : L n) : IsGLB (Set.range fun x => A.d x (A.act v x)) (A.tau v) := by
  refine isGLB_csInf (Set.range_nonempty _) ⟨0,?_⟩
  rintro _ ⟨x,rfl⟩
  exact A.nn _ _

theorem tau_nn (v : L n) : 0 ≤ A.tau v := by
  apply (A.optimal v).2
  rintro _ ⟨x,rfl⟩
  exact A.nn _ _

theorem approx (v : L n) {ε : ℝ} (h : 0 < ε) :
    ∃ x, A.d x (A.act v x) < A.tau v + ε := by
  obtain ⟨_,⟨x,rfl⟩,_,e⟩ := (A.optimal v).exists_between (lt_add_of_pos_right _ h)
  exact ⟨x,e⟩

end Action

end
end Quasiflats
