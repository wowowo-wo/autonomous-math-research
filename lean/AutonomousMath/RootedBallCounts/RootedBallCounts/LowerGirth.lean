import RootedBallCounts.LowerSuppress
import Mathlib.Combinatorics.SimpleGraph.Girth

/-! The ordinary graph girth hypothesis implies injectivity on reduced words.
The walks below are read from the endpoint back to the starting vertex. -/

namespace RootedBallCounts.Core
open SimpleGraph
open scoped Classical

variable {A : Type} (P : Core A)

private theorem reverse_edge (x : A) (c : Color) : P.bare.Adj (P.next x c) x :=
  ⟨c,(P.back x c).symm⟩

def trace (a : A) : (w : List Color) → P.bare.Walk (P.read a w) a
  | [] => .nil
  | c :: w => .cons (P.reverse_edge _ c) (trace a w)

theorem trace_length (a : A) (w : List Color) : (P.trace a w).length = w.length := by
  induction w with
  | nil => rfl
  | cons c w ih => exact congrArg Nat.succ ih

private theorem not_snd (a : A) {c : Color} {w : List Color} (h : w.head? ≠ some c) :
    (P.trace a w).snd ≠ P.next (P.read a w) c := by
  cases w with
  | nil => exact (P.moves a c).symm
  | cons b w =>
    intro e
    have hs : (P.trace a (b::w)).snd = P.read a w := Walk.snd_cons (P.trace a w) (P.reverse_edge _ b)
    have hx : P.read a w = P.next (P.next (P.read a w) b) c := hs.symm.trans e
    have he := (P.back (P.read a w) b).trans hx
    exact h (congrArg some (P.separate _ he))

private theorem unique_short {x y : A} {p q : P.bare.Walk x y} (hp : p.IsPath) (hq : q.IsPath)
    (hl : p.length + q.length < P.bare.girth) : p = q := by
  by_contra hn
  obtain ⟨_,_,_,_,hc,he⟩ := hp.exists_isCycle_length_le_add_of_ne hq hn
  exact (not_lt_of_ge (hc.girth_le_length.trans he)) hl

theorem trace_path (a : A) (w : List Color) (hr : Reduced w) (hl : w.length < P.bare.girth) :
    (P.trace a w).IsPath := by
  induction w with
  | nil => exact .nil
  | cons c w ih =>
    rw [List.length_cons] at hl
    have hw := ih hr.2 (by omega)
    rw [trace]
    apply hw.cons
    intro h
    let p := P.trace a w
    let b := P.next (P.read a w) c
    let q : P.bare.Walk (P.read a w) b := .cons (P.reverse_edge _ c).symm .nil
    have hq : q.IsPath := Walk.IsPath.nil.cons (by
      rw [Walk.mem_support_nil_iff]
      exact (P.moves _ _).symm)
    have hs : p.takeUntil b h = q := by
      apply P.unique_short (hw.takeUntil h) hq
      change (p.takeUntil b h).length + q.length < P.bare.girth
      have he : (p.takeUntil b h).length ≤ p.length := p.length_takeUntil_le_length h
      have hv : p.length = w.length := P.trace_length a w
      have ht : q.length = 1 := rfl
      omega
    have hh := Walk.snd_takeUntil (P.moves _ c) p h
    rw [hs] at hh
    exact P.not_snd a hr.1 hh.symm

theorem trace_injective (a : A) : Function.Injective (fun w => (P.trace a w).support) := by
  intro u v e
  have len : u.length = v.length := by
    have hh := congrArg List.length e
    simp only [Walk.length_support,trace_length] at hh
    omega
  induction u generalizing v with
  | nil => cases v <;> simp_all
  | cons c u ih =>
    cases v with
    | nil => simp at len
    | cons b v =>
      change (P.trace a (c::u)).support = (P.trace a (b::v)).support at e
      change P.next (P.read a u) c :: (P.trace a u).support =
        P.next (P.read a v) b :: (P.trace a v).support at e
      obtain ⟨h₁,h₂⟩ := List.cons.inj e
      have hu := ih h₂ (Nat.succ.inj len)
      subst v
      exact congrArg (fun z => z::u) (P.separate _ h₁)

private theorem same_support {x y z : A} (p : P.bare.Walk x z) (q : P.bare.Walk y z)
    (hp : p.IsPath) (hq : q.IsPath) (hl : p.length + q.length < P.bare.girth)
    (e : x = y) : p.support = q.support := by
  subst y
  rw [P.unique_short hp hq hl]

theorem free_of_girth {t : ℕ} (hg : 2*t < P.bare.girth) : P.Free t := by
  intro a u v hu hv hu' hv' he
  apply P.trace_injective a
  exact P.same_support _ _ (P.trace_path a u hu (by omega)) (P.trace_path a v hv (by omega))
    (by rw [trace_length,trace_length]; omega) he

end RootedBallCounts.Core
