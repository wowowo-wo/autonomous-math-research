import RootedBallCounts.Graphs

namespace RootedBallCounts
namespace Graphs
open SimpleGraph
noncomputable section
open scoped Classical

variable {V : Type} {G : SimpleGraph V} {R : ℕ}

def center (G : SimpleGraph V) (p : V) (R : ℕ) : closed G p R :=
  ⟨p,show G.dist p p ≤ R by rw [dist_self]; omega⟩

theorem reaches (conn : G.Connected) (p : V) (x : closed G p R) :
    (G.induce (closed G p R)).Reachable (center G p R) x := by
  generalize h : G.dist p x.val = n
  induction n generalizing x with
  | zero =>
    have e : center G p R = x := Subtype.ext (conn.dist_eq_zero_iff.mp h)
    rw [e]
  | succ n ih =>
    have d : n+1 ≤ R := h ▸ (show G.dist p x.val ≤ R from x.property)
    obtain ⟨y,hy,e⟩ := geodesic conn p x.val n (show n ≤ G.dist p x.val by omega)
    change G.dist p y = n at hy
    change G.dist p x.val = n + G.dist y x.val at e
    let z : closed G p R := ⟨y,show G.dist p y ≤ R by omega⟩
    have edge : (G.induce (closed G p R)).Adj z x :=
      induce_adj.mpr (dist_eq_one_iff_adj.mp (show G.dist y x.val = 1 by omega))
    exact (ih z hy).trans edge.reachable

theorem ball_connected (conn : G.Connected) (p : V) :
    (G.induce (closed G p R)).Connected :=
  by
    let : Nonempty (closed G p R) := ⟨center G p R⟩
    exact ⟨fun x y => (reaches conn p x).symm.trans (reaches conn p y)⟩

/-- Equality of rooted induced ball multisets by matching their occurrences. -/
def SameDeck (R : ℕ) (G F : SimpleGraph V) :=
  ∃ σ : V ≃ V, ∀ x, ∃ f : G.induce (closed G x R) ≃g F.induce (closed F (σ x) R),
    f (center G x R) = center F (σ x) R

theorem allowed_of_deck {F : SimpleGraph V} (h : SameDeck R G F) :
    Allowed (fun x => G.induce (closed G x R)) (fun x => center G x R) R F := by
  obtain ⟨σ,e⟩ := h
  intro y
  obtain ⟨x,rfl⟩ := σ.surjective y
  obtain ⟨f,hf⟩ := e x
  exact ⟨x,f,congrArg Subtype.val hf⟩

end
end Graphs
end RootedBallCounts
