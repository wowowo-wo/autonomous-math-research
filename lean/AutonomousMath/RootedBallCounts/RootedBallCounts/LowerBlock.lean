import RootedBallCounts.LowerSharp

/-! A regular replacement using a single bipartite block per vertex.
At each used port, delete its diagonal edge. Two links, one on each
side, connect the freed endpoints to the corresponding neighboring block. -/

namespace RootedBallCounts.Block
open SimpleGraph
open scoped Classical

variable {A : Type} {G : SimpleGraph A} {d : ℕ}

abbrev Site (A : Type) (d : ℕ) := A × Fin d × Bool
abbrev Ports (G : SimpleGraph A) (d : ℕ) := ∀ a, G.neighborSet a ↪ Fin d

theorem ports_exist [Fintype A] (hd : 3 ≤ d) (h : ∀ a, G.degree a ≤ 3) :
    Nonempty (Ports G d) := by
  have ex (a) : Nonempty (G.neighborSet a ↪ Fin d) :=
    Function.Embedding.nonempty_of_card_le (by
      rw [card_neighborSet_eq_degree,Fintype.card_fin]
      exact (h a).trans hd)
  exact ⟨fun a => Classical.choice (ex a)⟩

variable (p : Ports G d)

def Exit (x : Site A d) (b : A) : Prop :=
  ∃ h : G.Adj x.1 b, p x.1 ⟨b,h⟩ = x.2.1

def Used (x : Site A d) := ∃ b, Exit p x b

def Inside (x y : Site A d) :=
  x.1 = y.1 ∧ x.2.2 ≠ y.2.2 ∧ (x.2.1 ≠ y.2.1 ∨ ¬ Used p x)

def Link (x y : Site A d) :=
  Exit p x y.1 ∧ Exit p y x.1 ∧ x.2.2 = y.2.2

variable {p} {x y z : Site A d}

theorem Exit.unique (h : Exit p x y.1) (h' : Exit p x z.1) : y.1 = z.1 := by
  obtain ⟨a,ha⟩ := h
  obtain ⟨b,hb⟩ := h'
  exact congrArg Subtype.val ((p _).injective (ha.trans hb.symm))

theorem Exit.index {b : A} (h : Exit p x b) (h' : Exit p y b) (e : x.1 = y.1) :
    x.2.1 = y.2.1 := by
  rcases x with ⟨a,i,s⟩
  rcases y with ⟨a',j,t⟩
  change a = a' at e
  subst a'
  obtain ⟨u,hu⟩ := h
  obtain ⟨v,hv⟩ := h'
  exact hu.symm.trans hv

theorem used_eq (p : Ports G d) (e : x.1 = y.1) (h : x.2.1 = y.2.1) :
    Used p x ↔ Used p y := by
  unfold Used Exit
  rw [e,h]

theorem Inside.flip (h : Inside p x y) : Inside p y x := by
  refine ⟨h.1.symm,h.2.1.symm,?_⟩
  by_cases e : x.2.1 = y.2.1
  · exact Or.inr (fun hy => (h.2.2.resolve_left (not_not.mpr e)) ((used_eq p h.1 e).mpr hy))
  · exact Or.inl (Ne.symm e)

theorem Link.flip (h : Link p x y) : Link p y x := ⟨h.2.1,h.1,h.2.2.symm⟩

theorem Link.adj (h : Link p x y) : G.Adj x.1 y.1 := h.1.choose

theorem Link.unique (h : Link p x y) (h' : Link p x z) : y = z := by
  have e := Exit.unique h.1 h'.1
  exact Prod.ext e (Prod.ext (Exit.index h.2.1 h'.2.1 e) (h.2.2.symm.trans h'.2.2))

theorem Inside.cannot (h : Inside p x y) (hx : Used p x) : x.2.1 ≠ y.2.1 :=
  h.2.2.resolve_right (fun e => e hx)

def graph (p : Ports G d) : SimpleGraph (Site A d) where
  Adj u v := Inside p u v ∨ Link p u v
  symm := ⟨fun _ _ h => h.imp Inside.flip Link.flip⟩
  loopless := ⟨fun _ h => h.elim (fun e => e.2.1 rfl) (fun e => e.adj.ne rfl)⟩

theorem through (p : Ports G d) {a b : A} (h : G.Adj a b) (s : Bool) :
    Link p (a,p a ⟨b,h⟩,s) (b,p b ⟨a,h.symm⟩,s) :=
  ⟨⟨h,rfl⟩,⟨h.symm,rfl⟩,rfl⟩

theorem find_link (h : Used p x) : ∃ y, Link p x y := by
  obtain ⟨b,hb,he⟩ := h
  exact ⟨(b,p b ⟨x.1,hb.symm⟩,x.2.2),⟨hb,he⟩,⟨hb.symm,rfl⟩,rfl⟩

theorem three (hd : 3 ≤ d) (i j : Fin d) : ∃ k : Fin d, k ≠ i ∧ k ≠ j := by
  by_contra h
  have all (k : Fin d) : k = i ∨ k = j := by
    by_cases e : k = i
    · exact Or.inl e
    · exact Or.inr (by_contra fun e' => h ⟨k,e,e'⟩)
  have h₀ := all ⟨0,by omega⟩
  have h₁ := all ⟨1,by omega⟩
  have h₂ := all ⟨2,by omega⟩
  simp only [Fin.ext_iff] at h₀ h₁ h₂
  omega

private theorem across (p : Ports G d) (hd : 3 ≤ d) (a : A) (i j : Fin d) (s : Bool) :
    (graph p).Reachable (a,i,s) (a,j,s) := by
  obtain ⟨k,hk,hl⟩ := three hd i j
  have h₁ : (graph p).Adj (a,i,s) (a,k,!s) :=
    Or.inl ⟨rfl,by simp,Or.inl hk.symm⟩
  have h₂ : (graph p).Adj (a,j,s) (a,k,!s) :=
    Or.inl ⟨rfl,by simp,Or.inl hl.symm⟩
  exact h₁.reachable.trans h₂.reachable.symm

theorem within (p : Ports G d) (hd : 3 ≤ d) (e : x.1 = y.1) :
    (graph p).Reachable x y := by
  rcases x with ⟨a,i,s⟩
  rcases y with ⟨b,j,t⟩
  change a = b at e
  subst b
  by_cases h : s = t
  · subst t; exact across p hd a i j s
  obtain ⟨k,hk,_⟩ := three hd j j
  have he : (graph p).Adj (a,k,s) (a,j,t) := Or.inl ⟨rfl,h,Or.inl hk⟩
  exact (across p hd _ _ _ _).trans he.reachable

theorem connected (p : Ports G d) (hd : 3 ≤ d) (hc : G.Connected) :
    (graph p).Connected := by
  let anchor (a : A) : Site A d := (a,⟨0,by omega⟩,false)
  have : Nonempty (Site A d) := ⟨anchor (Classical.choice hc.nonempty)⟩
  have transfer {a b : A} (q : G.Walk a b) : (graph p).Reachable (anchor a) (anchor b) := by
    induction q with
    | nil => exact .refl _
    | @cons a b c h _ ih =>
      have e : (graph p).Adj (a,p a ⟨b,h⟩,false) (b,p b ⟨a,h.symm⟩,false) :=
        Or.inr (through p h false)
      exact (within p hd (x := anchor a) (y := (a,p a ⟨b,h⟩,false)) rfl).trans
        (e.reachable.trans ((within p hd (x := (b,p b ⟨a,h.symm⟩,false)) (y := anchor b) rfl).trans ih))
  constructor
  intro x y
  obtain ⟨q⟩ := hc.preconnected x.1 y.1
  exact (within p hd (x := x) (y := anchor x.1) rfl).trans
    ((transfer q).trans (within p hd (x := anchor y.1) (y := y) rfl))

end RootedBallCounts.Block
