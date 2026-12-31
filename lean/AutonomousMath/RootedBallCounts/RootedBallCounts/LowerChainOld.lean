import RootedBallCounts.LowerChain

namespace RootedBallCounts.Chain
open SimpleGraph
open scoped Classical

variable {A : Type} {G : SimpleGraph A} {a b : A} {d k : ℕ}

theorem hit_unique {x : A} {u v : Cell d k} (hn : a ≠ b)
    (hu : Hit a b x u) (hv : Hit a b x v) : u = v := by
  rcases hu with ⟨e,h,h'⟩|⟨e,h,h'⟩ <;> rcases hv with ⟨f,t,t'⟩|⟨f,t,t'⟩
  · exact Prod.ext (Fin.ext (h.trans t.symm)) (Fin.ext (h'.trans t'.symm))
  · exact (hn (e.symm.trans f)).elim
  · exact (hn (f.symm.trans e)).elim
  · exact Prod.ext (Fin.ext (h.trans t.symm)) (Fin.ext (h'.trans t'.symm))

theorem hit_unique_left {x y : A} {u : Cell d k}
    (hx : Hit a b x u) (hy : Hit a b y u) : x = y := by
  rcases hx with ⟨e,h,h'⟩|⟨e,h,h'⟩ <;> rcases hy with ⟨f,t,t'⟩|⟨f,t,t'⟩
  · exact e.trans f.symm
  · omega
  · omega
  · exact e.trans f.symm

noncomputable def oldKey (a b x : A) : V A d k → A :=
  Sum.elim id (fun _ => if x = a then b else a)

theorem key_pair {x : A} {u : Cell d k} (hn : a ≠ b) (h : Hit a b x u) :
    Pair a b x (oldKey a b x (.inr u)) := by
  rcases h with ⟨rfl,_⟩|⟨rfl,_⟩ <;> simp [oldKey,Pair,hn,Ne.symm hn]

theorem old_key_valid (he : G.Adj a b) (x : A) (z : V A d k)
    (h : (graph G a b d k).Adj (.inl x) z) : G.Adj x (oldKey a b x z) := by
  cases z with
  | inl y => exact h.1
  | inr u =>
    rcases key_pair he.ne (u := u) (x := x) h with ⟨hx,hy⟩|⟨hx,hy⟩
    · rw [hy,hx]; exact he
    · rw [hy,hx]; exact he.symm

theorem old_degree [Fintype A] (he : G.Adj a b) (hd : 3 ≤ d) (k : ℕ) (x : A) :
    (graph G a b d k).degree (.inl x) = G.degree x := by
  let f : (graph G a b d k).neighborSet (.inl x) → G.neighborSet x :=
    fun y => ⟨oldKey a b x y.val,old_key_valid he x y.val y.property⟩
  have hf : Function.Bijective f := by
    constructor
    · intro y z e
      have h : oldKey a b x y.val = oldKey a b x z.val := congrArg Subtype.val e
      apply Subtype.ext
      rcases y with ⟨y|u,hy⟩ <;> rcases z with ⟨z|v,hz⟩
      · exact congrArg Sum.inl h
      · have h' : y = oldKey a b x (.inr v) := h
        exact (hy.2 (h'.symm ▸ key_pair he.ne hz)).elim
      · have h' : oldKey a b x (.inr u) = z := h
        exact (hz.2 (h' ▸ key_pair he.ne hy)).elim
      · exact congrArg Sum.inr (hit_unique he.ne hy hz)
    · rintro ⟨y,hy⟩
      by_cases h : Pair a b x y
      · rcases h with ⟨hx,hy⟩|⟨hx,hy⟩
        · subst x y
          refine ⟨⟨.inr (first d k),at_first G a b d k⟩,Subtype.ext ?_⟩
          simp [f,oldKey]
        · subst x y
          refine ⟨⟨.inr (last hd k),at_last hd G a b k⟩,Subtype.ext ?_⟩
          simp [f,oldKey,he.ne.symm]
      · exact ⟨⟨.inl y,hy,h⟩,rfl⟩
  rw [← card_neighborSet_eq_degree, ← card_neighborSet_eq_degree]
  exact Fintype.card_congr (Equiv.ofBijective f hf)

end RootedBallCounts.Chain
