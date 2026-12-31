import RootedBallCounts.Signs
import RootedBallCounts.Deck

namespace RootedBallCounts
namespace Lifts
open SimpleGraph
noncomputable section
open scoped Classical

variable {V U : Type} {G : SimpleGraph V} {R : ℕ}

/-- Every extra vertex is adjacent to both copies of the same base point.
Even one such vertex connects the sheets for arbitrary edge signs. -/
abbrev Space (V U : Type) := (V × Bool) ⊕ U

def proj (p : V) : Space V U → V
  | .inl x => x.1
  | .inr _ => p

def double (U : Type) (p : V) (σ : Signing G) : SimpleGraph (Space V U) where
  Adj
    | .inl x, .inl y => G.Adj x.1 y.1 ∧ label σ x.1 y.1 = (x.2 ^^ y.2)
    | .inl x, .inr _ => x.1 = p
    | .inr _, .inl y => y.1 = p
    | .inr _, .inr _ => False
  symm := by
    constructor
    rintro (x|x) (y|y) h
    · refine ⟨h.1.symm,?_⟩
      rw [symmetric, h.2, Bool.xor_comm]
    all_goals exact h
  loopless := by
    constructor
    rintro (x|x) h
    · exact h.1.ne rfl
    · exact h

theorem projected (p : V) (σ : Signing G) {x y : Space V U}
    (h : (double U p σ).Adj x y) :
    G.dist (proj p x) (proj p y) ≤ 1 := by
  rcases x with x | x <;> rcases y with y | y
  · exact (dist_eq_one_iff_adj.mpr h.1).le
  · change x.1 = p at h
    simp [proj,h]
  · change y.1 = p at h
    simp [proj,h]
  · contradiction

theorem to_extra (p : V) (σ : Signing G) (u : U) (x : V) (w : G.Walk x p) (b : Bool) :
    (double U p σ).Reachable (.inl (x,b)) (.inr u) := by
  induction w generalizing b with
  | @nil z =>
    have h : (double U z σ).Adj (.inl (z,b)) (.inr u) := by exact rfl
    exact h.reachable
  | @cons x y z e w ih =>
    let c := b ^^ label σ x y
    have h : (double U z σ).Adj (.inl (x,b)) (.inl (y,c)) := by
      refine ⟨e,?_⟩
      change label σ x y = (b ^^ c)
      unfold c
      cases b <;> cases label σ x y <;> rfl
    exact h.reachable.trans (ih c)

theorem connected [Nonempty U] (conn : G.Connected) (p : V) (σ : Signing G) :
    (double U p σ).Connected := by
  let u := Classical.arbitrary U
  have each (v : Space V U) : (double U p σ).Reachable v (.inr u) := by
    rcases v with ⟨x,b⟩ | w
    · obtain ⟨t⟩ := conn x p
      exact to_extra p σ u x t b
    · have a : (double U p σ).Adj (.inr w) (.inl (p,false)) := rfl
      have b : (double U p σ).Adj (.inl (p,false)) (.inr u) := rfl
      exact a.reachable.trans b.reachable
  exact ⟨fun x y => (each x).trans (each y).symm⟩

def flip (f : V → Bool) : Space V U → Space V U
  | .inl (x,b) => .inl (x,b ^^ f x)
  | .inr u => .inr u

theorem invol (f : V → Bool) (x : Space V U) : flip f (flip f x) = x := by
  rcases x with ⟨x,b⟩ | u
  · simp [flip]
  · rfl

theorem transform (p : V) (σ τ : Signing G) (f : V → Bool) (a : V)
    (law : ∀ x y, G.dist a x ≤ R → G.dist a y ≤ R → G.Adj x y →
      label σ x y = ((label τ x y ^^ f x) ^^ f y))
    (x y : Space V U) (hx : G.dist a (proj p x) ≤ R) (hy : G.dist a (proj p y) ≤ R) :
    (double U p τ).Adj (flip f x) (flip f y) ↔ (double U p σ).Adj x y := by
  rcases x with ⟨x,b⟩ | u <;> rcases y with ⟨y,c⟩ | v <;> try rfl
  change (G.Adj x y ∧ label τ x y = ((b ^^ f x) ^^ (c ^^ f y))) ↔
    G.Adj x y ∧ label σ x y = (b ^^ c)
  by_cases e : G.Adj x y
  · rw [law x y hx hy e]
    cases b <;> cases c <;> cases f x <;> cases f y <;> cases label τ x y <;> simp
  · simp [e]

theorem local_flip (conn : G.Connected) (long : LongCycles G R) (p : V) (σ τ : Signing G)
    (x : Space V U) : ∃ e : Space V U ≃ Space V U, e x = x ∧
      (∀ y, proj p (e y) = proj p y) ∧
      ∀ y z, G.dist (proj p x) (proj p y) ≤ R → G.dist (proj p x) (proj p z) ≤ R →
      ((double U p τ).Adj (e y) (e z) ↔ (double U p σ).Adj y z) := by
  obtain ⟨f,hf,af⟩ := parity_local conn long (proj p x) σ
  obtain ⟨g,hg,ag⟩ := parity_local conn long (proj p x) τ
  let k := fun v => f v ^^ g v
  refine ⟨⟨flip k,flip k,invol k,invol k⟩,?_,?_,?_⟩
  · change flip k x = x
    rcases x with ⟨x,b⟩ | u
    · change f x = false at hf
      change g x = false at hg
      simp [flip,k,hf,hg]
    · rfl
  · rintro (⟨y,b⟩|u) <;> rfl
  · apply transform p σ τ k
    intro y z hy hz a
    rw [af y z hy hz a,ag y z hy hz a]
    unfold k
    cases f y <;> cases g y <;> cases f z <;> cases g z <;> rfl

end
end Lifts
end RootedBallCounts
