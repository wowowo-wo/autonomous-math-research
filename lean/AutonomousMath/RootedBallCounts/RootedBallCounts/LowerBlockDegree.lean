import RootedBallCounts.LowerBlock

namespace RootedBallCounts.Block
open SimpleGraph
open scoped Classical
variable {A : Type} {G : SimpleGraph A} {d : ℕ}
variable (p : Ports G d) (x : Site A d)

private noncomputable def key (y : (graph p).neighborSet x) : Fin d :=
  if x.1 = y.val.1 then y.val.2.1 else x.2.1

private theorem inside_key {y : (graph p).neighborSet x} (h : Inside p x y.val) :
    key p x y = y.val.2.1 := by simp [key,h.1]

private theorem link_key {y : (graph p).neighborSet x} (h : Link p x y.val) :
    key p x y = x.2.1 := by simp [key,h.adj.ne]

private theorem key_injective : Function.Injective (key p x) := by
  intro y z e
  have hy : Inside p x y.val ∨ Link p x y.val := y.property
  have hz : Inside p x z.val ∨ Link p x z.val := z.property
  apply Subtype.ext
  rcases hy with hy|hy <;> rcases hz with hz|hz
  · rw [inside_key p x hy,inside_key p x hz] at e
    refine Prod.ext (hy.1.symm.trans hz.1) (Prod.ext e ?_)
    have h₁ := hy.2.1
    have h₂ := hz.2.1
    exact (by decide : ∀ a b c : Bool, a ≠ b → a ≠ c → b = c) _ _ _ h₁ h₂
  · rw [inside_key p x hy,link_key p x hz] at e
    exact (hy.cannot ⟨_,hz.1⟩ e.symm).elim
  · rw [link_key p x hy,inside_key p x hz] at e
    exact (hz.cannot ⟨_,hy.1⟩ e).elim
  · exact hy.unique hz

private theorem key_surjective : Function.Surjective (key p x) := by
  intro i
  by_cases h : i = x.2.1 ∧ Used p x
  · obtain ⟨y,hy⟩ := find_link h.2
    exact ⟨⟨y,Or.inr hy⟩,(link_key p x (y := ⟨y,Or.inr hy⟩) hy).trans h.1.symm⟩
  · have h' : x.2.1 ≠ i ∨ ¬ Used p x := by
      by_cases he : i = x.2.1
      · exact Or.inr (fun hu => h ⟨he,hu⟩)
      · exact Or.inl (Ne.symm he)
    let y := (x.1,i,!x.2.2)
    have hy : Inside p x y := ⟨rfl,by simp [y],h'⟩
    exact ⟨⟨y,Or.inl hy⟩,inside_key p x (y := ⟨y,Or.inl hy⟩) hy⟩

theorem degree [Fintype A] : (graph p).degree x = d := by
  rw [← card_neighborSet_eq_degree]
  exact (Fintype.card_congr (Equiv.ofBijective (key p x)
    ⟨key_injective p x,key_surjective p x⟩)).trans (Fintype.card_fin _)

end RootedBallCounts.Block
