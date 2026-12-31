import RootedBallCounts.LowerRegular

/-! Pad the order by a chain of cliques with one missing edge in each.
The two exposed endpoints take the place of an old edge. -/

namespace RootedBallCounts.Chain
open SimpleGraph
open scoped Classical

variable {A : Type} {G : SimpleGraph A} {d k : ℕ}
abbrev Cell (d k : ℕ) := Fin (k+1) × Fin (d+1)
abbrev V (A : Type) (d k : ℕ) := A ⊕ Cell d k

def Pair (a b x y : A) := (x = a ∧ y = b) ∨ (x = b ∧ y = a)

def Hit (a b x : A) (u : Cell d k) : Prop :=
  x = a ∧ u.1.val = 0 ∧ u.2.val = 0 ∨ x = b ∧ u.1.val = k ∧ u.2.val = 1

def Internal (u v : Cell d k) : Prop :=
  u.1 = v.1 ∧ u.2 ≠ v.2 ∧ ¬Pair 0 1 u.2.val v.2.val

def Forward (u v : Cell d k) : Prop := u.1.val + 1 = v.1.val ∧ u.2.val = 1 ∧ v.2.val = 0

def edge (G : SimpleGraph A) (a b : A) : V A d k → V A d k → Prop
  | .inl x, .inl y => G.Adj x y ∧ ¬Pair a b x y
  | .inl x, .inr u => Hit a b x u
  | .inr u, .inl x => Hit a b x u
  | .inr u, .inr v => Internal u v ∨ Forward u v ∨ Forward v u

def graph (G : SimpleGraph A) (a b : A) (d k : ℕ) : SimpleGraph (V A d k) where
  Adj := edge G a b
  symm := by
    constructor
    rintro (x|u) (y|v) h
    · simp only [edge,Pair] at h ⊢
      exact ⟨h.1.symm,by tauto⟩
    · exact h
    · exact h
    · simp only [edge,Internal,Pair] at h ⊢
      grind
  loopless := by
    constructor
    rintro (x|u)
    · simp [edge]
    · simp [edge,Internal,Forward]

variable {a b : A}

theorem cells (hd : 3 ≤ d) (G : SimpleGraph A) (a b : A)
    (u v : Cell d k) : (graph G a b d k).Reachable (.inr u) (.inr v) := by
  let hub (i : Fin (k+1)) : Cell d k := (i,⟨2,by omega⟩)
  have mid (x : Cell d k) : (graph G a b d k).Reachable (.inr x) (.inr (hub x.1)) := by
    by_cases h : x.2.val = 2
    · have eq : x = hub x.1 := Prod.ext rfl (Fin.ext h)
      rw [← eq]
    · have he : (graph G a b d k).Adj (.inr x) (.inr (hub x.1)) := by
        left
        simp only [Internal,Pair,hub]
        exact ⟨trivial,fun e => h (congrArg Fin.val e),by omega⟩
      exact he.reachable
  have walk (i : Fin (k+1)) : (graph G a b d k).Reachable (.inr (hub 0)) (.inr (hub i)) := by
    obtain ⟨i,hi⟩ := i
    induction i with
    | zero => exact .refl _
    | succ i ih =>
      let x : Cell d k := (⟨i,by omega⟩,⟨1,by omega⟩)
      let y : Cell d k := (⟨i+1,hi⟩,0)
      have he : (graph G a b d k).Adj (.inr x) (.inr y) := Or.inr (Or.inl ⟨rfl,rfl,rfl⟩)
      exact (((ih (by omega)).trans (mid x).symm).trans he.reachable).trans (mid y)
  exact (((mid u).trans (walk _).symm).trans (walk _)).trans (mid v).symm

def first (d k : ℕ) : Cell d k := (0,0)
def last (hd : 3 ≤ d) (k : ℕ) : Cell d k := (Fin.last k,⟨1,by omega⟩)

theorem at_first (G : SimpleGraph A) (a b : A) (d k : ℕ) :
    (graph G a b d k).Adj (.inl a) (.inr (first d k)) := Or.inl ⟨rfl,rfl,rfl⟩

theorem at_last (hd : 3 ≤ d) (G : SimpleGraph A) (a b : A) (k : ℕ) :
    (graph G a b d k).Adj (.inl b) (.inr (last hd k)) := Or.inr ⟨rfl,rfl,rfl⟩

theorem connected (hd : 3 ≤ d) (hc : G.Connected) (a b : A) (k : ℕ) :
    (graph G a b d k).Connected := by
  have : Nonempty (V A d k) := ⟨.inl a⟩
  have along : (graph G a b d k).Reachable (.inl a) (.inl b) :=
    ((at_first G a b d k).reachable.trans (cells hd _ _ _ _ _)).trans (at_last hd G a b k).reachable.symm
  have old {x y} (p : G.Walk x y) :
      (graph G a b d k).Reachable (.inl x) (.inl y) := by
    induction p with
    | nil => exact .refl _
    | @cons u v w h _ ih =>
      refine Reachable.trans ?_ ih
      by_cases h' : Pair a b u v
      · rcases h' with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
        · exact along
        · exact along.symm
      · exact Adj.reachable (show (graph G a b d k).Adj (.inl u) (.inl v) from ⟨h,h'⟩)
  have each (x : V A d k) : (graph G a b d k).Reachable (.inl a) x := by
    cases x with
    | inl u => exact old (Classical.choice (hc.preconnected a u))
    | inr u => exact (at_first _ _ _ _ _).reachable.trans (cells hd _ _ _ _ _)
  exact ⟨fun x y => (each x).symm.trans (each y)⟩

end RootedBallCounts.Chain
