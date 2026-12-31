import RootedBallCounts.LowerChainOld

/-! Triangles recognize the inserted vertices. The only original vertices
touching them are the two ends of the deleted edge. -/

namespace RootedBallCounts.Chain
open SimpleGraph
variable {A B : Type} {G : SimpleGraph A} {H : SimpleGraph B}
variable {a b : A} {s t : B} {d k : ℕ}

theorem new_triangle (hd : 3 ≤ d) (G : SimpleGraph A) (a b : A) (u : Cell d k) :
    TriangleAt (graph G a b d k) (.inr u) := by
  have witness : ∃ j l : Fin (d+1), Internal u (u.1,j) ∧
      Internal (u.1,j) (u.1,l) ∧ Internal (u.1,l) u := by
    by_cases h : u.2.val ≤ 1
    · refine ⟨⟨2,by omega⟩,⟨3,by omega⟩,?_⟩
      simp only [Internal,Pair,true_and,ne_eq,Fin.ext_iff]
      omega
    · by_cases h' : u.2.val = 2
      · refine ⟨0,⟨3,by omega⟩,?_⟩
        simp only [Internal,Pair,true_and,ne_eq,Fin.ext_iff,Fin.val_zero]
        omega
      · refine ⟨0,⟨2,by omega⟩,?_⟩
        simp only [Internal,Pair,true_and,ne_eq,Fin.ext_iff,Fin.val_zero]
        omega
  obtain ⟨j,l,h₁,h₂,h₃⟩ := witness
  exact ⟨.inr (u.1,j),.inr (u.1,l),Or.inl h₁,Or.inl h₂,Or.inl h₃⟩

theorem old_clean (hg : ∀ x, ¬TriangleAt G x) (hn : a ≠ b) (x : A) :
    ¬TriangleAt (graph G a b d k) (.inl x) := by
  rintro ⟨y|u,z|v,h₁,h₂,h₃⟩
  · exact hg x ⟨y,z,h₁.1,h₂.1,h₃.1⟩
  · exact h₁.1.ne (hit_unique_left (u := v) h₃ h₂)
  · exact h₃.1.ne (hit_unique_left (u := u) h₂ h₁)
  · exact h₂.ne (congrArg Sum.inr (hit_unique hn h₁ h₃))

def Touch (G : SimpleGraph A) (x : A) := ∃ y, G.Adj x y ∧ TriangleAt G y

theorem Touch.map (e : G ≃g H) {x : A} (h : Touch G x) : Touch H (e x) := by
  obtain ⟨y,hy,ht⟩ := h
  exact ⟨e y,e.map_adj_iff.mpr hy,ht.map e⟩

theorem marked (hd : 3 ≤ d) (hg : ∀ x, ¬TriangleAt G x) (hn : a ≠ b) (x : A) :
    Touch (graph G a b d k) (.inl x) ↔ x = a ∨ x = b := by
  constructor
  · rintro ⟨y|u,h,ht⟩
    · exact (old_clean hg hn y ht).elim
    · exact Or.imp And.left And.left (show Hit a b x u from h)
  · rintro (rfl|rfl)
    · exact ⟨_,at_first _ _ _ _ _,new_triangle hd _ _ _ _⟩
    · exact ⟨_,at_last hd _ _ _ _,new_triangle hd _ _ _ _⟩

private theorem restores (hd : 3 ≤ d) (hg : ∀ x, ¬TriangleAt G x) (he : G.Adj a b)
    (x y : A) :
    G.Adj x y ↔ (graph G a b d k).Adj (.inl x) (.inl y) ∨
      x ≠ y ∧ Touch (graph G a b d k) (.inl x) ∧ Touch (graph G a b d k) (.inl y) := by
  rw [marked hd hg he.ne,marked hd hg he.ne]
  change _ ↔ (G.Adj x y ∧ ¬Pair a b x y) ∨ _
  constructor
  · intro h
    by_cases hp : Pair a b x y
    · exact Or.inr ⟨h.ne, hp.elim (fun e => Or.inl e.1) (fun e => Or.inr e.1),
        hp.elim (fun e => Or.inr e.2) (fun e => Or.inl e.2)⟩
    · exact Or.inl ⟨h,hp⟩
  · rintro (⟨h,_⟩|⟨hn,hx,hy⟩)
    · exact h
    · rcases hx with rfl|rfl <;> rcases hy with rfl|rfl <;>
        first | exact he | exact he.symm | contradiction

private theorem restrict (hd : 3 ≤ d) (hg : ∀ x, ¬TriangleAt G x) (hn : a ≠ b)
    (e : graph G a b d k ≃g graph H s t d k) (x : A) : ∃ y, e (.inl x) = .inl y := by
  cases h : e (.inl x) with
  | inl y => exact ⟨y,rfl⟩
  | inr u =>
    have ht := (new_triangle hd H s t u).map e.symm
    rw [← h,RelIso.symm_apply_apply] at ht
    exact (old_clean hg hn x ht).elim

private theorem transfers (hd : 3 ≤ d) (hg : ∀ x, ¬TriangleAt G x)
    (hh : ∀ y, ¬TriangleAt H y) (ha : G.Adj a b) (hb : H.Adj s t)
    (e : graph G a b d k ≃g graph H s t d k) {x y : A} {u v : B}
    (hx : e (.inl x) = .inl u) (hy : e (.inl y) = .inl v) (h : G.Adj x y) : H.Adj u v := by
  apply (restores (k := k) hd hh hb _ _).mpr
  rcases (restores (k := k) hd hg ha x y).mp h with h'|⟨hne,tx,ty⟩
  · rw [← hx,← hy]
    exact Or.inl (e.map_adj_iff.mpr h')
  · refine Or.inr ⟨?_,hx ▸ tx.map e,hy ▸ ty.map e⟩
    intro uv
    subst v
    exact hne (Sum.inl_injective (e.injective (hx.trans hy.symm)))

theorem recover (hd : 3 ≤ d) (hg : ∀ x, ¬TriangleAt G x) (hh : ∀ y, ¬TriangleAt H y)
    (ha : G.Adj a b) (hb : H.Adj s t)
    (e : graph G a b d k ≃g graph H s t d k) : Nonempty (G ≃g H) := by
  choose f hf using restrict hd hg ha.ne e
  choose g gh using restrict hd hh hb.ne e.symm
  have lh (x) : g (f x) = x := Sum.inl_injective (α := A) (β := Cell d k)
    (by rw [← gh, ← hf, RelIso.symm_apply_apply])
  have rh (y) : f (g y) = y := Sum.inl_injective (α := B) (β := Cell d k)
    (by rw [← hf, ← gh, RelIso.apply_symm_apply])
  refine ⟨⟨⟨f,g,lh,rh⟩,?_⟩⟩
  intro x y
  change H.Adj (f x) (f y) ↔ G.Adj x y
  exact ⟨transfers hd hh hg hb ha e.symm (e.symm_apply_eq.mpr (hf x).symm)
    (e.symm_apply_eq.mpr (hf y).symm),transfers hd hg hh ha hb e (hf x) (hf y)⟩

end RootedBallCounts.Chain
