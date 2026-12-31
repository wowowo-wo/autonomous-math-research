import RootedBallCounts.LowerBlockLift

/-! A uniform regularization theorem at orders divisible by twice the degree.
In addition, all output graphs are triangle-free. -/

namespace RootedBallCounts
open SimpleGraph Caterpillar
open scoped Classical

variable {A B : Type} {G : SimpleGraph A} {H : SimpleGraph B} {n R K d : ℕ}

def TriangleAt (G : SimpleGraph A) (x : A) : Prop :=
  ∃ y z, G.Adj x y ∧ G.Adj y z ∧ G.Adj z x

theorem TriangleAt.map (e : G ≃g H) {x} (h : TriangleAt G x) : TriangleAt H (e x) := by
  obtain ⟨y,z,h₁,h₂,h₃⟩ := h
  exact ⟨e y,e z,e.map_adj_iff.mpr h₁,e.map_adj_iff.mpr h₂,e.map_adj_iff.mpr h₃⟩

namespace Block
variable {p : Ports G d} {x y z : Site A d}

private theorem link_out (h : Link p x y) (h' : (graph p).Adj y z) (h'' : (graph p).Adj z x) :
    False := by
  have i : Inside p y z :=
    Or.resolve_right h' (fun l => h''.ne (Link.unique l h.flip))
  have j : Inside p z x :=
    Or.resolve_right h'' (fun l => h'.ne (Link.unique h l.flip))
  exact h.adj.ne (i.1.trans j.1).symm

theorem no_triangle (p : Ports G d) (x : Site A d) : ¬ TriangleAt (graph p) x := by
  rintro ⟨y,z,h₁,h₂,h₃⟩
  have a : Inside p x y := Or.resolve_right h₁ (fun l => link_out l h₂ h₃)
  have b : Inside p y z := Or.resolve_right h₂ (fun l => link_out l h₃ h₁)
  have c : Inside p z x := Or.resolve_right h₃ (fun l => link_out l h₁ h₂)
  exact (by decide : ∀ r s t : Bool, r ≠ s → s ≠ t → t ≠ r → False)
    _ _ _ a.2.1 b.2.1 c.2.1

end Block

def RegularFamily (n R d K : ℕ) : Prop :=
  ∃ T : Fin K → SimpleGraph (Fin n),
    (∀ i, (T i).Connected) ∧
    (∀ i x, (T i).degree x = d) ∧
    (∀ i j, SameGraphDeck R (T i) (T j)) ∧
    (∀ i j, (T i ≃g T j) → i = j)

def CleanFamily (n R d K : ℕ) : Prop :=
  ∃ T : Fin K → SimpleGraph (Fin n),
    (∀ i, (T i).Connected) ∧
    (∀ i x, (T i).degree x = d) ∧
    (∀ i j, SameGraphDeck R (T i) (T j)) ∧
    (∀ i j, (T i ≃g T j) → i = j) ∧
    (∀ i x, ¬TriangleAt (T i) x)

theorem regularize (h : SubcubicFamily n (R+2) K) (hd : 3 ≤ d) :
    CleanFamily (n*(2*d)) R d K := by
  obtain ⟨T,hc,hb,he,hi⟩ := h
  let p (i) := Classical.choice (Block.ports_exist hd (hb i))
  have card : Fintype.card (Block.Site (Fin n) d) = n*(2*d) := by
    simp [Block.Site,Nat.mul_comm d 2]
  let U (i) := (Block.graph (p i)).overFin card
  let f (i) : Block.graph (p i) ≃g U i := (Block.graph (p i)).overFinIso card
  refine ⟨U,fun i => (f i).connected_iff.mp (Block.connected _ hd (hc i)),?_,?_,?_,?_⟩
  · intro i x
    exact ((f i).symm.degree_eq x).symm.trans (Block.degree _ _)
  · intro i j
    exact (SameGraphDeck.of_iso (f i).symm).trans
      ((Block.regular_deck hd (hc i) (hc j) (p i) (p j) (he i j)).trans
        (SameGraphDeck.of_iso (f j)))
  · intro i j e
    obtain ⟨g⟩ := Block.recover (((f i).trans e).trans (f j).symm) hd
    exact hi i j g
  · intro i x ht
    exact Block.no_triangle _ _ (ht.map (f i).symm)

end RootedBallCounts
