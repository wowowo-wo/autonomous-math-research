import Quasiflats.Mean

/-! # Simultaneous near minimizers and the length of a power -/


namespace Quasiflats
noncomputable section
open Finset Equiv

namespace Action
variable {n : ℕ} {X : Type*} [Nonempty X] (A : Action n X)

theorem simultaneous (S : Finset (L n)) {ε : ℝ} (pos : 0 < ε) :
    ∃ x, ∀ v ∈ S, A.d x (A.act v x) ≤ A.tau v + ε := by
  obtain ⟨F,p,h⟩ := A.smooth (show 0 < 1 by decide) S pos
  refine ⟨F 0,fun v hv => ?_⟩
  rw [← p 0 v]
  simpa only [one_nsmul,Nat.cast_one,div_one] using h v hv 0

theorem subadd (u v : L n) : A.tau (u+v) ≤ A.tau u + A.tau v := by
  apply le_of_forall_pos_le_add
  intro ε h
  obtain ⟨x,w⟩ := A.simultaneous {u,v} (show 0 < ε/2 by linarith)
  have z := A.tri x (A.act u x) (A.act (u+v) x)
  rw [A.add,A.iso,←A.add] at z
  linarith only [A.tau_le (u+v) x,z,w u (by simp),w v (by simp)]

theorem power (k : ℕ) (v : L n) : A.tau (k • v) = k * A.tau v := by
  have tz : A.tau 0 = 0 := by
    obtain ⟨x⟩ := ‹Nonempty X›
    have a := A.tau_le 0 x
    rw [A.zero,A.diag] at a
    exact le_antisymm a (A.tau_nn _)
  rcases k.eq_zero_or_pos with z|pos
  · simp [z,tz]
  apply le_antisymm
  · clear pos
    induction k with
    | zero => simp [tz]
    | succ k ih =>
      rw [succ_nsmul,Nat.cast_succ,add_mul,one_mul]
      exact (A.subadd _ _).trans (add_le_add_left ih _)
  apply (A.optimal _).2
  rintro _ ⟨x,rfl⟩
  let F (u : L n) := A.act u x
  have p : A.Period 1 F := by
    intro u w
    simp only [one_nsmul,F,add_comm u w,A.add]
  have g := A.mean_period p v pos 0 v
  rw [one_nsmul] at g
  have y := A.mean_endpoints F v pos 0
  rw [g] at y
  simp only [F,zero_add,A.zero] at y
  exact (mul_le_mul_of_nonneg_left (A.tau_le v _) (Nat.cast_nonneg _)).trans y

theorem reverse (v : L n) : A.tau (-v) = A.tau v := by
  have h (w : L n) : A.tau (-w) ≤ A.tau w := by
    apply (A.optimal _).2
    rintro _ ⟨x,rfl⟩
    have q := A.tau_le (-w) (A.act w x)
    rw [← A.add,neg_add_cancel,A.zero,A.symm] at q
    exact q
  exact le_antisymm (h v) (by simpa using h (-v))

end Action

end
end Quasiflats
