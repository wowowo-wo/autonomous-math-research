import RootedBallCounts.LowerStretch
import RootedBallCounts.LowerReplacement

/-! Uniform replacements on the first edge of a specified subdivided arm. -/

namespace RootedBallCounts.Core
open SimpleGraph Patch Caterpillar

variable {A C : Type} {P Q : Core A} {h t R : ℕ}

def oldEdge (G : SimpleGraph A) : A ⊕ C → A ⊕ C → Prop
  | .inl u, .inl v => G.Adj u v
  | _, _ => False

inductive Label (C : Type) where
  | ordinary
  | first
  | second
  | added (i : C)

open scoped Classical

noncomputable def label (u v : A) : A ⊕ C → Label C
  | .inl x => if x = u then .first else if x = v then .second else .ordinary
  | .inr i => .added i

private theorem labels (e : Equiv.Perm A) {u v : A} (hu : e u = u) (hv : e v = v)
    (x : A ⊕ C) : label u v (Equiv.sumCongr e (Equiv.refl C) x) = label u v x := by
  cases x with
  | inr => rfl
  | inl x =>
    have h₁ : e x = u ↔ x = u := by rw [← hu, e.injective.eq_iff, hu]
    have h₂ : e x = v ↔ x = v := by rw [← hv, e.injective.eq_iff, hv]
    change label u v (Sum.inl (e x) : A ⊕ C) = _
    simp only [label,h₁,h₂]

/-- A table may change the marked edge, the subgraph on added vertices
and its incidence with the endpoints. The Edit assumptions also enforce
connectivity and locality of the result. -/
def Uses (G : SimpleGraph A) (G' : SimpleGraph (A ⊕ C)) (u v : A)
    (table : Label C → Label C → Prop → Prop) : Prop :=
  ∀ x y, G'.Adj x y ↔ table (label u v x) (label u v y) (oldEdge G x y)

theorem edited_deck [Fintype A] [Nonempty A]
    (hp : P.bare.Connected) (hq : Q.bare.Connected)
    (gp : 2*(t+1) < P.bare.girth) (gq : 2*(t+1) < Q.bare.girth)
    (hr : 2*R+1 ≤ span h * t) (a : A) (c : Color)
    {U V : SimpleGraph (Site A h ⊕ C)}
    (ep : Edit (P.stretched h) U (hub h a))
    (eq : Edit (Q.stretched h) V (hub h a))
    (table : Label C → Label C → Prop → Prop)
    (up : Uses (P.stretched h) U (hub h a) (a,start h c) table)
    (vq : Uses (Q.stretched h) V (hub h a) (a,start h c) table) :
    SameGraphDeck R U V := by
  have jp := joined_of_connected hp
  have jq := joined_of_connected hq
  have fp := P.free_of_girth gp
  have fq := Q.free_of_girth gq
  have hs := span_condition hr
  have cp := P.connected jp h
  have cq := Q.connected jq h
  obtain ⟨e,he⟩ := chart_exists P Q fp fq a a
  let f := lift e h
  have hf : f (hub h a) = hub h a := Prod.ext he.center rfl
  have hf' : f (a,start h c) = (a,start h c) := Prod.ext he.center rfl
  have old (y : Site A h) (hy : (P.stretched h).dist (hub h a) y ≤ 2*R+1)
      (z : Site A h) :
      (Q.stretched h).Adj (f y) (f z) ↔ (P.stretched h).Adj y z := by
    obtain ⟨p,hp'⟩ := cp.exists_walk_length_eq_dist (hub h a) y
    exact adjacency (y := z) (reached p) he (by omega)
  have deck : SameGraphDeck R (P.stretched h) (Q.stretched h) :=
    equal_deck jp jq fp fq (by omega)
  apply edit_deck cp cq deck ep eq f _ old
  · intro y hy z
    rw [up,vq,labels _ hf hf',labels _ hf hf']
    suffices oldEdge (Q.stretched h) (Equiv.sumCongr f (Equiv.refl C) y)
        (Equiv.sumCongr f (Equiv.refl C) z) = oldEdge (P.stretched h) y z by rw [this]
    cases y with
    | inr => rfl
    | inl y =>
      cases z with
      | inr => rfl
      | inl z => exact propext (old y hy z)
  · intro y
    exact balls_match jp jq (x := hub h a) (y := y) he (by omega)

end RootedBallCounts.Core
