import RootedBallCounts.UpperRecovery
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Option

/-!
Counting graphs by incidence alphabets. The header specifies chart positions,
edges, and two partial readers. The readers may depend on the full header,
including the selected radii, but never on the unknown graph.
-/
namespace RootedBallCounts
namespace Encoding
open Finset
noncomputable section
open scoped Classical

variable {H A B I V X P : Type*} {C : H → Type*} {k m : ℕ}

/-- A padded record has one optional letter per slot. -/
def reports (read : A → Option P) (u : Fin k → Option A) (p : P) : Prop :=
  ∃ i, (u i).bind read = some p

theorem pack (read : A → Option P) (S : Finset P) (cap : S.card ≤ k)
    (ok : ∀ p ∈ S, ∃ a, read a = some p) :
    ∃ u : Fin k → Option A, ∀ p, reports read u p ↔ p ∈ S := by
  choose a ha using (fun p : S => ok p p.property)
  let e : S ↪ Fin k := S.equivFin.toEmbedding.trans (Fin.castLEEmb cap)
  let u := Function.extend e (fun p => some (a p)) (fun _ => none)
  have hu (p : S) : (u (e p)).bind read = some p.val := by
    rw [show u (e p) = some (a p) from e.injective.extend_apply _ _ p]
    exact ha p
  refine ⟨u, fun p => ⟨?_, fun hp => ⟨_, hu ⟨p, hp⟩⟩⟩⟩
  rintro ⟨i, hi⟩
  by_cases h : ∃ q, e q = i
  · obtain ⟨q, rfl⟩ := h
    rw [hu] at hi
    exact (Option.some.inj hi) ▸ q.property
  · have emp : u i = none := Function.extend_apply' _ _ i h
    rw [emp] at hi
    contradiction

structure Readers (C : H → Type*) (I A B : Type*) where
  index : ∀ h, C h → I
  edge : ∀ h, C h → C h → Prop
  short : ∀ h, A → Option (C h × C h)
  long : ∀ h, B → Option (C h × C h)

variable (R : Readers C I A B)

def dataCode (h : H) (s t : Finset (C h × C h)) : ChartCode (C h) I where
  index := R.index h
  edge := R.edge h
  link a b := (a,b) ∈ s ∨ (a,b) ∈ t

def messageCode (h : H) (u : Fin k → Option A) (v : Fin m → Option B) :
    ChartCode (C h) I where
  index := R.index h
  edge := R.edge h
  link a b := reports (R.short h) u (a,b) ∨ reports (R.long h) v (a,b)

def valid {D : Type*} (d : ChartCode D I) (E : V → V → Prop) : Prop :=
  ∃ r : d.Realization E, ∀ x, ∃ y, d.index (r.own x) ≠ d.index (r.own y)

def affordable (k m : ℕ) (E : V → V → Prop) : Prop :=
  ∃ (h : H) (s t : Finset (C h × C h)),
    s.card ≤ k ∧ t.card ≤ m ∧
    (∀ p ∈ s, ∃ a, R.short h a = some p) ∧ (∀ p ∈ t, ∃ b, R.long h b = some p) ∧
    valid (dataCode R h s t) E

theorem encode {E : V → V → Prop} (ok : affordable R k m E) :
    ∃ w : H × (Fin k → Option A) × (Fin m → Option B),
      valid (messageCode R w.1 w.2.1 w.2.2) E := by
  obtain ⟨h, s, t, hs, ht, rs, rt, good⟩ := ok
  obtain ⟨u, hu⟩ := pack _ _ hs rs
  obtain ⟨v, hv⟩ := pack _ _ ht rt
  refine ⟨(h, u, v), ?_⟩
  change valid (messageCode R h u v) E
  simpa only [messageCode, hu, hv, dataCode] using good

theorem same_message {D : Type*} {d : ChartCode D I} {E F : V → V → Prop}
    (se : ∀ {x y}, E x y → E y x) (sf : ∀ {x y}, F x y → F y x)
    (ce : ∀ x y, Relation.ReflTransGen E x y) (cf : ∀ x y, Relation.ReflTransGen F x y)
    (e : valid d E) (f : valid d F) :
    ∃ w : V ≃ V, ∀ x y, E x y ↔ F (w x) (w y) := by
  obtain ⟨r, hr⟩ := e
  obtain ⟨s, hs⟩ := f
  obtain ⟨a, ha⟩ := r.recovery se ce hr
  obtain ⟨b, hb⟩ := s.recovery sf cf hs
  refine ⟨a.trans b.symm, fun x y => ?_⟩
  rw [← ha, ← hb]
  simp

/-- Explicit finite count, with no asymptotic notation and no assumption
that the pieces in the individual charts are connected. -/
theorem count [Fintype X] [Fintype H] [Fintype A] [Fintype B]
    (E : X → V → V → Prop)
    (symm : ∀ i {x y}, E i x y → E i y x)
    (conn : ∀ i x y, Relation.ReflTransGen (E i) x y)
    (distinct : ∀ i j, (∃ w : V ≃ V, ∀ x y, E i x y ↔ E j (w x) (w y)) → i = j)
    (budget : ∀ i, affordable R k m (E i)) :
    Fintype.card X ≤ Fintype.card H *
      ((Fintype.card A + 1)^k * (Fintype.card B + 1)^m) := by
  choose w hw using fun i => encode R (budget i)
  have inj : Function.Injective w := by
    intro i j eq
    apply distinct
    have e := hw i
    rw [eq] at e
    exact same_message (symm i) (symm j) (conn i) (conn j) e (hw j)
  simpa only [Fintype.card_prod, Fintype.card_fun, Fintype.card_option, Fintype.card_fin]
    using Fintype.card_le_of_injective w inj

end
end Encoding
end RootedBallCounts
