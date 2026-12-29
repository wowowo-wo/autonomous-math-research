import CompletionSets.PatternSegments

/-! # Eliminating repetitions and exact chords -/

namespace CompletionSets
noncomputable section
open scoped Classical
variable {X : Type*}

namespace Pattern
open Finset
variable {P : Spec X} {B : Data P} {d e : Table X} {x y z : X}
  {k l n m r s : ℕ} {a b u v : ℝ}

def Shorter (B : Data P) (d : Table X) (K : ℕ) : Prop :=
  ∀ {x : X} {k n : ℕ} {a u : ℝ} {r : ℕ}, k < K → n ≤ 1 → Route B d x x k n a u r → 0 ≤ a

theorem Shorter.split (ih : Shorter B d (k+1)) {i j : ℕ} {p q : X}
    (edge : Arc B d y x m b v s) (se : 0 < s) (hn : n+m ≤ 1) (ij : i < j) (jk : j ≤ k)
    (seg : Segment B d x y k n a i j p q)
    (chord : p = q ∨ (i+1 < j ∧ P.H p q)) : 0 ≤ a+b := by
  obtain ⟨n₁,n₂,n₃,a₁,a₂,a₃,g₁,g₂,g₃,r₁,r₂,r₃,w₁,w₂,w₃,an,ac⟩ := seg
  have outer := (w₃.append edge.single).append w₁
  by_cases eq : p = q
  · subst q
    have inner := ih (by omega) (by omega) w₂
    have other := ih (by omega) (by omega) outer
    linarith only [inner,other,ac]
  obtain ⟨far,h⟩ := chord.resolve_left eq
  have exact1 := B.exact_on p q eq h
  have exact2 := B.us p q
  have exact3 := B.ls p q
  have obs := P.sub _ _ h
  have opp := P.es _ _ obs
  have shorter : j-i < k := by
    by_contra! ge
    have h₁ := (w₁.zero (by omega)).1
    have h₂ := (w₃.zero (by omega)).1
    apply (edge.last se).1
    rw [h₁,←h₂]
    exact P.hs _ _ h
  by_cases zero : n₂ = 0
  · have h₁ := ih (by omega) (by omega) (w₂.append (Arc.lo (B:=B) (d:=d) (Ne.symm eq) opp).single)
    have h₂ := ih (by omega) (by omega) (outer.append (Arc.up (B:=B) (d:=d) eq obs).single)
    linarith only [ac,h₁,h₂,exact1,exact3]
  have h₁ := ih (by omega) (by omega) (w₂.append (Arc.up (B:=B) (d:=d) (Ne.symm eq) opp).single)
  have h₂ := ih (by omega) (by omega) (outer.append (Arc.lo (B:=B) (d:=d) eq obs).single)
  linarith only [ac,h₁,h₂,exact1,exact2]

theorem Shorter.primitive (ih : Shorter B d (k+1)) (w : Route B d x y k n a u r)
    (edge : Arc B d y x m b v s) (hn : n+m ≤ 1) (se : 0 < s) (bad : a+b < 0) :
    ∃ (p : ℕ → X) (t : ℕ → Bool), p 0 = x ∧ p k = y ∧ chordless P k p ∧
      (∀ i, i < k → legal P (p i) (p (i+1)) (t i)) ∧
      (∑ i ∈ range k, gain P (p i) (p (i+1)) (t i)) = u := by
  obtain ⟨p,t,hx,hy,legal',total,seg⟩ := w.sequence
  refine ⟨p,t,hx,hy,⟨?_,?_⟩,fun i lo => (legal' i lo).2,total⟩
  · intro i j lt jk eq
    exact bad.not_ge (ih.split edge se hn lt jk (seg i j lt.le jk) (.inl eq))
  intro i j lt jk h
  exact bad.not_ge (ih.split edge se hn (by omega) jk (seg i j (by omega) jk) (.inr ⟨lt,h⟩))

end Pattern

end
end CompletionSets
