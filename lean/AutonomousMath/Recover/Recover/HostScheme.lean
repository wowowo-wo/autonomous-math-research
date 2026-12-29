import Recover.HostWire
import Mathlib.Tactic.Linarith

/-! # Lower bounds for routes through auxiliary centers

At a center keep three simultaneous bounds. A label incident to that
center costs another half unit, one incident to a neighboring center
costs another three halves, and any label incident to a center in the
same block costs another five halves. These bounds propagate through
every edge, including a sequence of several auxiliary edges.
-/

namespace Recover.Network
open Finset
open scoped Classical

variable {X Z B C I : Type} {d : Table X}

structure Scheme (C B : Type) (d : Table X) where
  group : C → B
  member : C → X → Prop
  near : C → C → Prop
  symm : ∀ a b, near a b → near b a
  common : ∀ a b, near a b → group a = group b
  one : ∀ a x y, member a x → member a y → d x y ≤ 1
  two : ∀ a b x y, near a b → member a x → member b y → d x y ≤ 2
  three : ∀ a b x y, group a = group b → member a x → member b y → d x y ≤ 3

namespace Scheme

variable (S : Scheme C B d)

def legal : Wire X C → Prop
  | .pair _ _ => True
  | .spoke x a => S.member a x
  | .bridge a b => S.near a b

def lift {d' : Table (X ⊕ Z)} (old : ∀ x y, d' (.inl x) (.inl y) = d x y) :
    Scheme C B d' where
  group := S.group
  member a x := Sum.elim (S.member a) (fun _ => False) x
  near := S.near
  symm := S.symm
  common := S.common
  one := by
    rintro a (x|z) (y|w) hx hy <;> try contradiction
    rw [old]
    exact S.one a x y hx hy
  two := by
    rintro a b (x|z) (y|w) h hx hy <;> try contradiction
    rw [old]
    exact S.two a b x y h hx hy
  three := by
    rintro a b (x|z) (y|w) h hx hy <;> try contradiction
    rw [old]
    exact S.three a b x y h hx hy

theorem lift_legal {d' : Table (X ⊕ Z)} (old : ∀ x y, d' (.inl x) (.inl y) = d x y)
    {e : Wire X C} (ok : S.legal e) : (S.lift old).legal e.lift := by
  cases e <;> exact ok

private def Good (t : X) (r : ℝ) : X ⊕ C → Prop
  | .inl x => d x t ≤ r
  | .inr a =>
    (∀ x, S.member a x → d x t ≤ r + 1/2) ∧
    (∀ b x, S.near a b → S.member b x → d x t ≤ r + 3/2) ∧
    (∀ b x, S.group a = S.group b → S.member b x → d x t ≤ r + 5/2)

private theorem incident (md : Metric d) {a : C} {x t : X} {r : ℝ} (mem : S.member a x)
    (h : S.Good t r (.inl x)) : S.Good t (1/2 + r) (.inr a) := by
  change d x t ≤ r at h
  refine ⟨?_, ?_, ?_⟩
  · intro y hy
    linarith only [h, md.tri y x t, S.one a y x hy mem]
  · intro b y ab hy
    linarith only [h, md.tri y x t, S.two b a y x (S.symm _ _ ab) hy mem]
  · intro b y ab hy
    linarith only [h, md.tri y x t, S.three b a y x ab.symm hy mem]

private theorem cross {a b : C} {t : X} {r : ℝ} (ab : S.near a b)
    (h : S.Good t r (.inr b)) : S.Good t (1 + r) (.inr a) := by
  obtain ⟨_, two, three⟩ := h
  have ba := (S.common a b ab).symm
  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    linarith only [two a x (S.symm a b ab) hx]
  · intro c x ac hx
    linarith only [three c x (ba.trans (S.common a c ac)) hx]
  · intro c x ac hx
    linarith only [three c x (ba.trans ac) hx]

private theorem pair_cost (md : Metric d) (x y : X) :
    d x y ≤ (Wire.pair (C := C) x y).cost d := by
  simp only [Wire.cost]
  split
  · rename_i eq
    rw [eq, md.diag]
    exact zero_le_one
  · exact le_rfl

private theorem step (md : Metric d) (e : Wire X C) (ok : S.legal e) (t : X) (r : ℝ) :
    (S.Good t r e.ends.2 → S.Good t (e.cost d + r) e.ends.1) ∧
    (S.Good t r e.ends.1 → S.Good t (e.cost d + r) e.ends.2) := by
  cases e with
  | pair x y =>
    have le := pair_cost (C := C) md x y
    constructor
    · intro h
      exact (md.tri x y t).trans (add_le_add le h)
    · intro h
      rw [md.symm x y] at le
      exact (md.tri y x t).trans (add_le_add le h)
  | spoke x a =>
    constructor
    · intro h
      rw [add_comm]
      exact h.1 x ok
    · exact S.incident md ok
  | bridge a b => exact ⟨S.cross ok, S.cross (S.symm _ _ ok)⟩

variable [Fintype I] {L : I → Wire X C}

private theorem propagate (md : Metric d) (valid : ∀ i, S.legal (L i))
    {u v : X ⊕ C} {E : Finset (Fin (Fintype.card I))} (p : Trail (wiring L) u v E)
    (t : X) (h : S.Good t 0 v) : S.Good t (∑ i ∈ E, weights L d i) u := by
  induction p with
  | nil _ => simpa using h
  | @step a b c E i adj fresh _ ih =>
    rw [sum_insert fresh]
    have step := S.step md _ (valid ((Fintype.equivFin I).symm i)) t
      (∑ j ∈ E, weights L d j)
    change (S.Good t _ (wiring L i).2 → S.Good t (weights L d i + _) (wiring L i).1) ∧
      (S.Good t _ (wiring L i).1 → S.Good t (weights L d i + _) (wiring L i).2) at step
    rcases adj with e | e <;> rw [e] at step
    · exact step.1 (ih h)
    · exact step.2 (ih h)

/-- The displayed routes are shortest. -/
theorem realized [Nonempty X] [Fintype C] (md : Metric d)
    (size : Fintype.card C ≤ Fintype.card I)
    (valid : ∀ i, S.legal (L i)) (routes : ∀ x y, Route L d x y) :
    Realized d (Fintype.card I) := by
  refine Realized.of_aux size (wiring L) (weights L d) (fun _ => Wire.positive md _)
    (fun x y => Path.reaches (routes x y) md) ?_
  intro x y E p
  exact S.propagate md valid p y (md.diag y).le

end Scheme

end Recover.Network
