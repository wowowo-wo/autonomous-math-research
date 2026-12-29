import CompletionSets.PatternSplit
import CompletionSets.PatternTriangle

/-! # Sufficiency of the budget inequalities on each signed cycle -/

namespace CompletionSets
noncomputable section
open scoped Classical
variable {X : Type*}

namespace Pattern
open Finset
variable {P : Spec X} {B : Data P} {d e : Table X} {x y z : X}
  {k l n m r s : ℕ} {a b u v : ℝ}

variable {A : Data P}

theorem Criterion.trace (h : Criterion P) (p : ℕ → X) (t : ℕ → Bool)
    (ch : chordless P k p) (tags : ∀ i, i < k → legal P (p i) (p (i+1)) (t i)) :
    (∑ i ∈ range k, gain P (p i) (p (i+1)) (t i)) ≤ P.b (p 0) (p k) := by
  by_cases big : 2 ≤ k
  · exact h.path k p t big ch tags
  rcases (show k = 0 ∨ k = 1 by omega) with rfl | rfl
  · simpa using P.bn (p 0) (p 0)
  rw [sum_range_one]
  have lg := tags 0 (by omega)
  cases ht : t 0
  · rw [ht] at lg
    exact h.edge _ _ (ch.1 0 1 (by omega) le_rfl) lg
  exact (neg_nonpos.mpr (P.bn _ _)).trans (P.bn _ _)

theorem Shorter.close (ih : Shorter B d (k+1)) (h : Criterion P)
    (c : Changed P A B) (f : Satisfies P A d)
    (w : Route B d x y k n a u r) (edge : Arc B d y x m b v s)
    (hn : n+m ≤ 1) (se : 0 < s) : 0 ≤ a+b := by
  by_contra! bad
  obtain ⟨p,t,hx,hy,ch,tags,total⟩ := ih.primitive w edge hn se bad
  have budget := h.trace p t ch tags
  rw [total,hx,hy,P.bs] at budget
  have old := (w.append edge.single).old c f hn
  rw [signed_diag f.1] at old
  linarith only [old,(edge.last se).2,bad,budget]

theorem cycle (h : Criterion P) (c : Changed P A B) (f : Satisfies P A d)
    (g : Satisfies P B e) (w : Route B d x x k n a u r) (hn : n ≤ 1) : 0 ≤ a := by
  induction k using Nat.strong_induction_on generalizing x n a u r with
  | ind k ih =>
    by_cases obs : r = 0
    · simpa only [signed_diag g.1] using w.fresh g hn obs
    obtain ⟨p,q,i,j,f₀,l,w₀,t,n₁,n₂,a₂,g₂,a₁,g₁,r₁,r₂,ed,pt,pre,suf,
      eq1,eq2,eq3,_,_⟩ := w.rotate (by omega)
    have before : Shorter B d (l+j+1) := fun lt rt nt => ih _ (by omega) nt rt
    have done := before.close h c f (suf.append pre) ed (by omega) pt
    linarith only [done,eq3]

end Pattern

end
end CompletionSets
