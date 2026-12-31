import RootedBallCounts.LowerLocal

/-! Edge replacement locality. Collapse the inserted vertices to a marked
endpoint and suppose the projection of an edge has length at most one. -/

namespace RootedBallCounts.Patch
open SimpleGraph Caterpillar

variable {A B C : Type} {G : SimpleGraph A} {H : SimpleGraph B} {R : ℕ}

def project (a : A) : A ⊕ C → A := Sum.elim id (fun _ => a)

/-- The old graph may change at a marked edge with endpoint a.
In this formulation all changes are confined to the closed unit ball at a. -/
structure Edit (G : SimpleGraph A) (G' : SimpleGraph (A ⊕ C)) (a : A) : Prop where
  connected : G'.Connected
  collapse : ∀ u v, G'.Adj u v →
    G.dist (project a u) (project a v) ≤ 1
  unchanged : ∀ x, 1 < G.dist a x → ∀ z,
    G'.Adj (.inl x) z ↔ ∃ y, G.Adj x y ∧ Sum.inl y = z

variable {G' : SimpleGraph (A ⊕ C)} {H' : SimpleGraph (B ⊕ C)} {a : A} {b : B}

theorem Edit.far (h : Edit G G' a) (hg : G.Connected) {x : A}
    (hx : ¬G.dist a x ≤ R+1) : Match R G G' x (.inl x) := by
  refine local_match hg h.connected x ⟨Sum.inl,Sum.inl_injective⟩ ?_
  intro y hy
  apply h.unchanged
  have ht := hg.dist_triangle (u := a) (v := y) (w := x)
  rw [dist_comm (u := y) (v := x)] at ht
  omega

theorem Edit.near (h : Edit G G' a) (hg : G.Connected) {x : A ⊕ C}
    (hx : G.dist a (project a x) ≤ R+1) (y : A ⊕ C) (hy : G'.dist x y ≤ R) :
    G.dist a (project a y) ≤ 2*R+1 := by
  have h₁ := propagate h.connected x (fun u n => G.dist a (project a u) ≤ R+1+n)
    hx (by
      intro u v n hn hu huv
      have ht := hg.dist_triangle (u := a) (v := project a u) (w := project a v)
      have he := h.collapse u v huv
      omega) y hy
  omega

private theorem from_perm (hg : G.Connected) (hh : H.Connected) (e : A ≃ B)
    (x : A) (he : ∀ y, G.dist x y ≤ R → ∀ z, H.Adj (e y) (e z) ↔ G.Adj y z) :
    Match R G H x (e x) := by
  apply local_match hg hh x e.toEmbedding
  intro y hy z
  obtain ⟨u,rfl⟩ := e.surjective z
  change H.Adj (e y) (e u) ↔ ∃ v, G.Adj y v ∧ e v = e u
  simp [he y hy,e.injective.eq_iff]

/-- A single chart covering the edit and its 2R-neighborhood is enough.
For the adjacency tests one may need neighbors at distance 2R+2. -/
theorem edit_deck [Fintype A] (hg : G.Connected) (hh : H.Connected)
    (hd : SameGraphDeck R G H) (ha : Edit G G' a) (hb : Edit H H' b)
    (e : A ≃ B)
    (zone : ∀ x, G.dist a x ≤ R+1 ↔ H.dist b (e x) ≤ R+1)
    (old : ∀ y, G.dist a y ≤ 2*R+1 → ∀ z, H.Adj (e y) (e z) ↔ G.Adj y z)
    (new : ∀ y, G.dist a (project a y) ≤ 2*R+1 → ∀ z,
      H'.Adj ((Equiv.sumCongr e (Equiv.refl C)) y)
        ((Equiv.sumCongr e (Equiv.refl C)) z) ↔ G'.Adj y z) :
    SameGraphDeck R G' H' := by
  have near (x : A ⊕ C) (hx : G.dist a (project a x) ≤ R+1) :
      Match R G' H' x (Equiv.sumCongr e (Equiv.refl C) x) :=
    from_perm ha.connected hb.connected _ _ (fun y hy => new y (ha.near hg hx y hy))
  apply replacement hd (fun x => G.dist a x ≤ R+1) (fun x => H.dist b x ≤ R+1) e zone
  · intro x hx
    apply from_perm hg hh e x
    intro y hy
    have := hg.dist_triangle (u := a) (v := x) (w := y)
    exact old y (by omega)
  · exact fun x hx => near (.inl x) hx
  · exact fun i => near (.inr i) (by change G.dist a a ≤ _; simp)
  · exact fun x hx => ha.far hg hx
  · exact fun x hx => hb.far hh hx

end RootedBallCounts.Patch
