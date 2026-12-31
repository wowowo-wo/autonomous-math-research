import RootedBallCounts.LowerArms
import Mathlib.Combinatorics.SimpleGraph.Metric

/-! Paths in the subdivided graph. Distances between branch vertices detect
edges of the original uncolored graph at the exact subdivision scale. -/

namespace RootedBallCounts.Core
open SimpleGraph

variable {A : Type} (P : Core A) {h : ℕ}

def Joined (P : Core A) := ∀ x y, ∃ w, P.read x w = y

def hub (h : ℕ) (a : A) : Site A h := (a,none)

theorem arm_path (a : A) (c : Color) (i : Fin (h+1)) :
    ∃ p : (P.stretched h).Walk (hub h a) (a,some (c,i)), p.length = i.val + 1 := by
  obtain ⟨i,hi⟩ := i
  induction i with
  | zero =>
    have h₁ : (P.stretched h).Adj (hub h a) (a,some (c,⟨0,hi⟩)) := Or.inl ⟨rfl,rfl⟩
    exact ⟨.cons h₁ .nil,rfl⟩
  | succ i ih =>
    obtain ⟨p,hp⟩ := ih (by omega)
    have h₁ : (P.stretched h).Adj (a,some (c,⟨i,by omega⟩)) (a,some (c,⟨i+1,hi⟩)) :=
      Or.inl ⟨rfl,rfl,Or.inl rfl⟩
    exact ⟨p.concat h₁,by rw [Walk.length_concat,hp]⟩

theorem cross_path (a : A) (c : Color) (h : ℕ) :
    ∃ p : (P.stretched h).Walk (hub h a) (hub h (P.next a c)), p.length = span h := by
  obtain ⟨p,hp⟩ := P.arm_path a c (Fin.last h)
  obtain ⟨q,hq⟩ := P.arm_path (P.next a c) c (Fin.last h)
  have he : (P.stretched h).Adj (a,tip h c) (P.next a c,tip h c) :=
    Or.inr ⟨c,rfl,rfl,rfl⟩
  unfold tip at he
  refine ⟨(p.concat he).append q.reverse,?_⟩
  rw [Walk.length_append,Walk.length_concat,Walk.length_reverse,hp,hq]
  simp only [Fin.val_last,span]
  omega

theorem connected [Nonempty A] (hj : P.Joined) (h : ℕ) : (P.stretched h).Connected := by
  have : Nonempty (Site A h) := ⟨hub h (Classical.arbitrary A)⟩
  have hubReach (a : A) (w : List Color) :
      (P.stretched h).Reachable (hub h a) (hub h (P.read a w)) := by
    induction w with
    | nil => exact .refl _
    | cons c w ih => exact ih.trans ⟨(P.cross_path _ c h).choose⟩
  have cell (x : Site A h) : (P.stretched h).Reachable (hub h x.1) x := by
    rcases x with ⟨a,_|⟨c,i⟩⟩
    · exact .refl _
    · exact ⟨(P.arm_path a c i).choose⟩
  constructor
  intro x y
  obtain ⟨w,hw⟩ := hj x.1 y.1
  have hh := hubReach x.1 w
  rw [hw] at hh
  exact ((cell x).symm.trans hh).trans (cell y)

variable {P}

theorem advance {a : A} {x y : Site A h} (p : (P.stretched h).Walk x y)
    {n : ℕ} (hx : P.Reached a n x) : P.Reached a (n+p.length) y := by
  induction p generalizing n with
  | nil => exact hx
  | cons he p ih =>
    rw [Walk.length_cons,show n+(p.length+1) = n+1+p.length by omega]
    exact ih (hx.step he)

theorem reached {x y : Site A h} (p : (P.stretched h).Walk x y) : P.Reached x.1 p.length y := by
  simpa using advance p (initial _ _)

theorem edge_iff [Nonempty A] (hj : P.Joined) (a b : A) (h : ℕ) :
    (∃ c, b = P.next a c) ↔
      a ≠ b ∧ (P.stretched h).dist (hub h a) (hub h b) ≤ span h := by
  constructor
  · rintro ⟨c,rfl⟩
    obtain ⟨p,hp⟩ := P.cross_path a c h
    exact ⟨(P.moves a c).symm,(dist_le p).trans_eq hp⟩
  · rintro ⟨hne,hb⟩
    obtain ⟨p,hp⟩ := (P.connected hj h).exists_walk_length_eq_dist (hub h a) (hub h b)
    obtain ⟨w,_,hw,hl⟩ := reached p
    change P.read a w = b at hw
    have hw' : w.length ≤ 1 := by
      by_contra hh
      have : span h * 2 ≤ span h * w.length := Nat.mul_le_mul_left _ (by omega)
      unfold span at *
      omega
    match w with
    | [] => exact (hne hw).elim
    | [c] => exact ⟨c,hw.symm⟩
    | _ :: _ :: _ => simp at hw'

end RootedBallCounts.Core
