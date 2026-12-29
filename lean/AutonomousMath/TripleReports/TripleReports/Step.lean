import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Comparisons of graphs on triples

A comparison preserves the connectivity of every connected triple and all
three edges of each triangle. It therefore preserves reachability throughout
any component with at least five vertices.
-/

namespace TripleReports

/-- A comparison of the two triple tests at consecutive thresholds. -/
structure Step {V : Type} (G H : SimpleGraph V) : Prop where
  wedge : ∀ ⦃x y z : V⦄, y ≠ z → G.Adj x y → G.Adj x z →
    (H.Adj x y ∧ H.Adj x z) ∨ (H.Adj x y ∧ H.Adj y z) ∨ (H.Adj x z ∧ H.Adj y z)
  triangle : ∀ ⦃x y z : V⦄, G.Adj x y → G.Adj x z → G.Adj y z → H.Adj x y

variable {V : Type} {A B : SimpleGraph V} {x y u v : V}

/-- When an edge disappears, both remaining edges of any incident wedge occur. -/
theorem Step.forced (ab : Step A B) (h : A.Adj x y) (lost : ¬ B.Adj x y)
    (hu : A.Adj x u) (ne : y ≠ u) : B.Adj x u ∧ B.Adj y u := by
  rcases ab.wedge ne h hu with ⟨e, _⟩ | ⟨e, _⟩ | edges
  · exact (lost e).elim
  · exact (lost e).elim
  · exact edges

/-- The edges lost during one comparison form a matching. -/
theorem Step.matching (ab : Step A B) (hu : A.Adj x u) (lu : ¬ B.Adj x u)
    (hv : A.Adj x v) (lv : ¬ B.Adj x v) : u = v := by
  by_contra ne
  exact lv (ab.forced hu lu hv ne).1

/-- A predicate closed under adjacency holds throughout the component. -/
theorem of_reachable {P : V → Prop} (hx : P x)
    (next : ∀ ⦃u v⦄, P u → A.Adj u v → P v) (h : A.Reachable x y) : P y := by
  rw [SimpleGraph.reachable_iff_reflTransGen] at h
  induction h with
  | refl => exact hx
  | tail _ adj ih => exact next ih adj

/-- Four vertices, possibly repeated, cannot cover a large component. -/
theorem not_cover_four (big : 5 ≤ Nat.card {v // A.Reachable x v}) (a b c d : V)
    (cover : ∀ ⦃v⦄, A.Reachable x v → v = a ∨ v = b ∨ v = c ∨ v = d) : False := by
  classical
  let s : Finset V := {a, b, c, d}
  let f : {v // A.Reachable x v} → s := fun v => ⟨v.val, by
    simpa [s] using cover v.property⟩
  have inj : Function.Injective f := fun _ _ eq => Subtype.ext (congrArg (fun t : s => t.val) eq)
  have bound := big.trans (Nat.card_le_card_of_injective f inj)
  rw [Nat.card_eq_finsetCard] at bound
  have h₁ := Finset.card_insert_le a ({b, c, d} : Finset V)
  have h₂ := Finset.card_insert_le b ({c, d} : Finset V)
  have h₃ := Finset.card_insert_le c ({d} : Finset V)
  rw [Finset.card_singleton] at h₃
  unfold s at bound
  omega

private theorem Step.only_neighbor (ab : Step A B) (h : A.Adj x y)
    (sep : ¬ B.Reachable x y) (hu : A.Adj x u) : u = y := by
  by_contra ne
  obtain ⟨xu, yu⟩ := ab.forced h (fun e => sep e.reachable) hu (Ne.symm ne)
  exact sep (xu.reachable.trans yu.symm.reachable)

/-- A comparison preserves reachability in every component of size at least five. -/
theorem Step.large (ab : Step A B) (big : 5 ≤ Nat.card {v // A.Reachable x v}) :
    ∀ ⦃z⦄, A.Reachable x z → B.Reachable x z := by
  intro z reach
  rw [SimpleGraph.reachable_iff_reflTransGen] at reach
  induction reach with
  | refl => exact .rfl
  | @tail y z reach edge ih =>
    by_cases yz : B.Reachable y z
    · exact ih.trans yz
    exfalso
    have xy := (A.reachable_iff_reflTransGen x y).mpr reach
    apply not_cover_four big y z y z
    intro v xv
    suffices v = y ∨ v = z from this.imp_right Or.inl
    refine of_reachable (P := fun u => u = y ∨ u = z) (.inl rfl) ?_ (xy.symm.trans xv)
    rintro u w (rfl | rfl) e
    · exact .inr (ab.only_neighbor edge yz e)
    · exact .inl (ab.only_neighbor edge.symm (fun r => yz r.symm) e)

end TripleReports
