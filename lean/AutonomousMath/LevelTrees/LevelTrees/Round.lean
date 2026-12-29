import LevelTrees.Delta

/-! # Replacing every active edge of a given length -/

namespace LevelTrees
open Finset
open scoped Classical
noncomputable section
variable {V E U J : Type} [Fintype J] {H D : ℝ} {B h : ℕ}
  (N : Net V E) (e : E) (A : Device U J H D B h)

namespace Board
variable [Fintype E] [Fintype V] [Fintype U] (P : Board V E)

include A in
theorem finish_step (hlt : D < H) (a : ℕ)
    (count : (P.hits H).card = a)
    (mix : ∀ i ∈ P.act, P.N.w i = H ∨ P.N.w i = D)
    (obs : P.seen D) (mn : ∀ x, D ≤ P.label x) :
    ∃ (W F : Type) (_ : Fintype W) (_ : Fintype F) (Q : Board W F),
      Q.seen 0 ∧ (∀ x, D ≤ Q.label x) ∧
      (∀ i ∈ Q.act, Q.N.w i = D) ∧
      Fintype.card W = Fintype.card V + a * Fintype.card U ∧
      Q.act.card + a = P.act.card + a*B ∧
      Q.lower = P.lower + a * (B:ℝ) * D ∧
      Q.upper ≤ P.upper + a * (h:ℝ) * D := by
  induction a generalizing V E with
  | zero =>
    refine ⟨V,E,inferInstance,inferInstance,P,P.all_seen obs mn,mn,?_,?_⟩
    · intro i hi
      apply (mix i hi).resolve_left
      exact fun h => notMem_empty i ((card_eq_zero.mp count) ▸ (P.mem_hits.mpr ⟨hi,h⟩))
    · simp
  | succ a ih =>
    have pos : (P.hits H).Nonempty := card_pos.mp (by omega)
    obtain ⟨e,he⟩ := pos
    obtain ⟨ha,hw⟩ := P.mem_hits.mp he
    let Q := P.step e A hw ha
    have hq : (Q.hits H).card = a := Nat.succ.inj ((P.step_hits e A hw ha hlt).trans count)
    have mx : ∀ i ∈ Q.act, Q.N.w i = H ∨ Q.N.w i = D := by
      rintro (i|j) h
      · exact mix i (left_set.mp h)
      · exact .inr (A.active j (right_set.mp h)).1

    have minimum : ∀ x, D ≤ Q.label x := by
      rintro (x|y)
      · exact (mn x).trans_eq (P.step_labels e A hw ha x).symm
      · exact (P.step_new e A hw ha y).ge
    obtain ⟨W,F,hW,hF,T,ht,mi,ss,n,na,b,c⟩ :=
      ih Q hq mx (P.step_seen e A hw ha obs) minimum
    refine ⟨W,F,hW,hF,T,ht,mi,ss,?_,?_,?_,?_⟩
    · rw [n, Fintype.card_sum, Nat.succ_mul]
      omega
    · have hc : Q.act.card + 1 = _ := P.step_count e A hw ha
      rw [Nat.succ_mul]
      omega
    · rw [b,show Q.lower = _ from P.step_lower e A hw ha,Nat.cast_succ]
      ring
    · have hq' : Q.upper ≤ _ := P.step_upper e A hw ha
      rw [Nat.cast_succ]
      linarith only [hq',c]

end Board

end
end LevelTrees
