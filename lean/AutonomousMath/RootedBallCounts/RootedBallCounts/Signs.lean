import RootedBallCounts.Graphs

namespace RootedBallCounts
namespace Lifts
open SimpleGraph
noncomputable section
open scoped Classical

variable {V : Type} {G : SimpleGraph V} {R : ℕ}

def LongCycles (G : SimpleGraph V) (R : ℕ) :=
  ∀ x (w : G.Walk x x), w.IsCycle → 2*R + 1 < w.length

abbrev Signing (G : SimpleGraph V) := G.edgeSet → Bool

def label (σ : Signing G) (x y : V) :=
  if h : s(x,y) ∈ G.edgeSet then σ ⟨s(x,y),h⟩ else false

theorem symmetric (σ : Signing G) (x y : V) : label σ x y = label σ y x := by
  unfold label
  rw [Sym2.eq_swap]

def parity (σ : Signing G) {x p : V} : G.Walk x p → Bool
  | .nil => false
  | @Walk.cons _ _ u v _ _ t => label σ u v ^^ parity σ t

theorem extend {x y p : V} (w : G.Walk x p) (hw : w.length = G.dist x p)
    (h : G.Adj y x) (d : G.dist x p ≤ G.dist y p) :
    (w.cons h).IsPath := by
  refine (Walk.isPath_of_length_eq_dist w hw).cons ?_
  intro hy
  have a := dist_le (w.takeUntil y hy)
  have b := dist_le (w.dropUntil y hy)
  have c := congrArg Walk.length (w.take_spec hy)
  rw [Walk.length_append] at c
  rw [dist_eq_one_iff_adj.mpr h.symm] at a
  omega

theorem parity_local (conn : G.Connected) (long : LongCycles G R) (p : V)
    (σ : Signing G) :
    ∃ f : V → Bool, f p = false ∧
      ∀ x y, G.dist p x ≤ R → G.dist p y ≤ R → G.Adj x y →
      label σ x y = (f x ^^ f y) := by
  choose w eq using fun x => conn.exists_walk_length_eq_dist x p
  let f (x : V) := parity σ (w x)
  have step (x y : V) (hx : G.dist p x ≤ R) (hy : G.dist p y ≤ R)
      (a : G.Adj x y) (d : G.dist x p ≤ G.dist y p) :
      f y = (label σ y x ^^ f x) := by
    have e : (w x).cons a.symm = w y := by
      by_contra ne
      obtain ⟨z,_,_,c,hc,l⟩ := (extend _ (eq x) a.symm d).exists_isCycle_length_le_add_of_ne
        (Walk.isPath_of_length_eq_dist _ (eq y)) ne
      have := long z c hc
      rw [Walk.length_cons,eq,eq,dist_comm (u := x),dist_comm (u := y)] at l
      omega
    unfold f
    rw [← e,parity]
  refine ⟨f,?_,?_⟩
  · have h := eq p
    rw [dist_self] at h
    have e : w p = .nil := by generalize w p = t at *; cases t <;> simp_all
    simp [f,e,parity]
  · intro x y hx hy a
    rcases le_total (G.dist x p) (G.dist y p) with d | d
    · rw [step x y hx hy a d,symmetric σ y x]
      cases label σ x y <;> cases f x <;> rfl
    · rw [step y x hy hx a.symm d]
      cases label σ x y <;> cases f y <;> rfl

end
end Lifts
end RootedBallCounts
