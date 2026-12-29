import CompletionSets.PatternWalk

/-! # Inspecting the vertices of a signed walk -/

namespace CompletionSets
noncomputable section
open scoped Classical
variable {X : Type*}

namespace Pattern
open Finset
variable {P : Spec X} {B : Data P} {d e : Table X} {x y z : X}
  {k l n m r s : ℕ} {a b u v : ℝ}


def Segment (B : Data P) (d : Table X) (x y : X) (k n : ℕ) (a : ℝ) (i j : ℕ)
    (s t : X) : Prop :=
  ∃ n₁ n₂ n₃ a₁ a₂ a₃ g₁ g₂ g₃ r₁ r₂ r₃,
    Route B d x s i n₁ a₁ g₁ r₁ ∧
    Route B d s t (j-i) n₂ a₂ g₂ r₂ ∧
    Route B d t y (k-j) n₃ a₃ g₃ r₃ ∧
    n = n₁+n₂+n₃ ∧ a = a₁+a₂+a₃

theorem Route.sequence (w : Route B d x y k n a u r) :
    ∃ (p : ℕ → X) (t : ℕ → Bool), p 0 = x ∧ p k = y ∧
      (∀ i, i < k → p i ≠ p (i+1) ∧ legal P (p i) (p (i+1)) (t i)) ∧
      (∑ i ∈ range k, gain P (p i) (p (i+1)) (t i)) = u ∧
      ∀ i j, i ≤ j → j ≤ k → Segment B d x y k n a i j (p i) (p j) := by
  induction w with
  | nil z =>
    refine ⟨fun _ => z,fun _ => false,rfl,rfl,by simp,by simp,?_⟩
    intro i j l h
    obtain rfl : j = 0 := by omega
    obtain rfl : i = 0 := by omega
    exact ⟨_,_,_,_,_,_,_,_,_,_,_,_,.nil _,.nil _,.nil _,rfl,by simp⟩
  | @cons x y z n a u r k m b v s edge tail ih =>
    obtain ⟨p,t,hp,hk,legal',total,split⟩ := ih
    obtain ⟨f,hf,eq⟩ := edge.tag
    let q : ℕ → X := fun i => Nat.casesOn i x p
    let g : ℕ → Bool := fun i => Nat.casesOn i f t
    refine ⟨q,g,rfl,hk,?_,?_,?_⟩
    · rintro (_|i) hi
      · change x ≠ p 0 ∧ legal P x (p 0) f
        rw [hp]
        exact ⟨edge.ne,hf⟩
      exact legal' i (by omega)
    · rw [sum_range_succ']
      change (∑ i ∈ range k, gain P (p i) (p (i+1)) (t i)) + gain P x (p 0) f = _
      rw [hp,← eq,total,add_comm]
    rintro (_|i) (_|j) lo hi
    · exact ⟨_,_,_,_,_,_,_,_,_,_,_,_,.nil _,.nil _,.cons edge tail,by omega,by simp⟩
    · obtain ⟨i₁,i₂,i₃,c₁,c₂,c₃,u₁,u₂,u₃,r₁,r₂,r₃,w₁,w₂,w₃,an,ac⟩ :=
        split 0 j (by omega) (by omega)
      have s₁ := w₁.zero rfl
      rw [hp] at w₂
      rw [Nat.sub_zero] at w₂
      unfold Segment
      simp only [Nat.sub_zero,Nat.succ_sub_succ_eq_sub]
      exact ⟨_,_,_,_,_,_,_,_,_,_,_,_,.nil _,.cons edge w₂,w₃,by omega,
        by linarith only [ac,s₁.2.2.1]⟩
    · omega
    obtain ⟨i₁,i₂,i₃,c₁,c₂,c₃,u₁,u₂,u₃,r₁,r₂,r₃,w₁,w₂,w₃,an,ac⟩ :=
      split i j (by omega) (by omega)
    unfold Segment
    simp only [Nat.succ_sub_succ_eq_sub]
    exact ⟨_,_,_,_,_,_,_,_,_,_,_,_,.cons edge w₁,w₂,w₃,by omega,by linarith only [ac]⟩

end Pattern

end
end CompletionSets
