import RootedBallCounts.LowerUniform

/-! A cancellation principle for local graph replacements. A choice of
matching on the affected old roots need not agree with the original
matching of decks. One can impose it without changing the old deck. -/

namespace RootedBallCounts.Patch
open SimpleGraph Caterpillar
open scoped Classical

variable {A B C : Type} {G : SimpleGraph A} {H : SimpleGraph B} {J : SimpleGraph C} {R : ℕ}

def Match (R : ℕ) (G : SimpleGraph A) (H : SimpleGraph B) (x : A) (y : B) : Prop :=
  ∃ f : G.induce {u | G.dist x u ≤ R} ≃g H.induce {v | H.dist y v ≤ R},
    f ⟨x, show G.dist x x ≤ R by simp⟩ = ⟨y, show H.dist y y ≤ R by simp⟩

theorem Match.symm {x : A} {y : B} (m : Match R G H x y) : Match R H G y x := by
  obtain ⟨f,hf⟩ := m
  exact ⟨f.symm,(f.symm_apply_eq).mpr hf.symm⟩

theorem Match.trans {x : A} {y : B} {z : C} (m : Match R G H x y) (n : Match R H J y z) :
    Match R G J x z := by
  obtain ⟨f,hf⟩ := m
  obtain ⟨g,hg⟩ := n
  exact ⟨f.trans g,(congrArg g hf).trans hg⟩

/-- Prescribe a partial bijection between two decks, provided each prescribed
pair sees the same rooted ball. -/
theorem align (hdeck : SameGraphDeck R G H) (e : A ≃ B) (s : Finset A)
    (h : ∀ x ∈ s, Match R G H x (e x)) :
    ∃ f : A ≃ B, (∀ x, Match R G H x (f x)) ∧ ∀ x ∈ s, f x = e x := by
  induction s using Finset.induction_on with
  | empty =>
    obtain ⟨f,hf⟩ := hdeck
    exact ⟨f,hf,by simp⟩
  | @insert x s hx ih =>
    obtain ⟨f,hf,he⟩ := ih (fun y hy => h y (Finset.mem_insert_of_mem hy))
    have hm := h x (Finset.mem_insert_self _ _)
    let g := f.trans (Equiv.swap (f x) (e x))
    refine ⟨g,?_,?_⟩
    · intro y
      change Match R G H y (Equiv.swap (f x) (e x) (f y))
      rw [Equiv.swap_apply_def]
      split
      · rename_i hxy
        exact f.injective hxy ▸ hm
      split
      · rename_i hxy
        have hy := hf y
        rw [hxy] at hy
        exact (hy.trans hm.symm).trans (hf x)
      · exact hf y
    · intro y hy
      change Equiv.swap (f x) (e x) (f y) = e y
      rcases Finset.mem_insert.mp hy with rfl|hy
      · exact Equiv.swap_apply_left _ _
      · have hn : y ≠ x := by intro hxy; subst y; contradiction
        rw [Equiv.swap_apply_of_ne_of_ne (f.injective.ne hn)
          (by rw [he y hy]; exact e.injective.ne hn)]
        exact he y hy

/-- The new vertex sets consist of the old roots and a common set of new
roots. The near roots and the new roots have a prescribed matching. The
remaining roots retain their old observations. -/
theorem replacement [Fintype A] {G' : SimpleGraph (A ⊕ C)} {H' : SimpleGraph (B ⊕ C)}
    (hd : SameGraphDeck R G H) (s : A → Prop) (t : B → Prop) (e : A ≃ B)
    (he : ∀ x, s x ↔ t (e x)) (ho : ∀ x, s x → Match R G H x (e x))
    (hn : ∀ x, s x → Match R G' H' (.inl x) (.inl (e x)))
    (hi : ∀ i, Match R G' H' (.inr i) (.inr i))
    (ha : ∀ x, ¬s x → Match R G G' x (.inl x))
    (hb : ∀ y, ¬t y → Match R H H' y (.inl y)) :
    SameGraphDeck R G' H' := by
  obtain ⟨f,hf,hf'⟩ := align hd e (Finset.univ.filter s)
    (fun x hx => ho x (Finset.mem_filter.mp hx).2)
  have hfix (x) (hx : s x) := hf' x (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hx⟩)
  refine ⟨Equiv.sumCongr f (Equiv.refl _),?_⟩
  rintro (x|i)
  · change Match R G' H' (.inl x) (.inl (f x))
    by_cases hx : s x
    · rw [hfix x hx]
      exact hn x hx
    · have hfar : ¬t (f x) := by
        intro h
        obtain ⟨y,hy⟩ := e.surjective (f x)
        have hs := (he y).mpr (hy.symm ▸ h)
        have eq := f.injective ((hfix y hs).trans hy)
        exact hx (eq ▸ hs)
      exact ((ha x hx).symm.trans (hf x)).trans (hb _ hfar)
  · exact hi i

end RootedBallCounts.Patch
