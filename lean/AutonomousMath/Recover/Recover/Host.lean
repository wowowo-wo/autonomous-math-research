import Recover.HostRoutes

/-! # Sparse realizations of the lower-bound family

Only the chosen cell-to-vertical edges depend on the secret. In each
block the remaining auxiliary edges take linear space in the number
of choices, despite the quadratic number of unit pairs.
-/

namespace Recover.Grid
open Network Point
open scoped Classical

variable {h f p m : ℕ}

namespace Gadget

/-- Keep the original layout and add all center and root edges to new
labels, together with one edge from the hub to each leaf. -/
inductive PadEdge (h f p m : ℕ)
  | old (e : Edge h f p)
  | centerTo (i : Option (Fin m))
  | rootTo (i : Option (Fin m))
  | hubTo (i : Fin m)
  deriving Fintype

def padLayout (m : ℕ) (α : Code p) (u : Secret h f p) :
    PadEdge h f p m → Wire (Padded h f p m) (Aux f p)
  | .old e => (layout α u e).lift
  | .centerTo i => .pair (.inl (.inl center)) (.inr i)
  | .rootTo i => .pair (.inl (.inl root)) (.inr i)
  | .hubTo i => .pair (.inr none) (.inr (some i))

theorem pad_edges (h f p m : ℕ) : Fintype.card (PadEdge h f p m) =
    edgeBudget (Fintype.card (Padded h f p m)) h f p m := by
  rw [← Fintype.card_congr (PadEdge.proxyTypeEquiv h f p m)]
  simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_option,
    edge_count, edgeBudget]
  omega

theorem pad_slots (h f m : ℕ) (hp : 2 ≤ p) :
    Fintype.card (Aux f p) ≤ Fintype.card (PadEdge h f p m) := by
  apply (slots h f hp).trans
  rw [← Fintype.card_congr (PadEdge.proxyTypeEquiv h f p m)]
  simp only [Fintype.card_sum]
  omega

theorem old_dist (m : ℕ) (u : Secret h f p) (x y : Label h f p) :
    padded m u (.inl x) (.inl y) = d u x y := rfl

theorem pad_valid (m : ℕ) (α : Code p) (u : Secret h f p) (e : PadEdge h f p m) :
    ((scheme α u).lift (old_dist m u)).legal (padLayout m α u e) := by
  cases e with
  | old e => exact (scheme α u).lift_legal (old_dist m u) (valid α u e)
  | _ => exact True.intro

theorem pad_routes (m : ℕ) (α : Code p) (u : Secret h f p) (x y : Padded h f p m) :
    Route (padLayout m α u) (padded m u) x y := by
  let R := Route (padLayout m α u) (padded m u)
  have md := padded_metric m u
  have old (a b : Label h f p) : R (.inl a) (.inl b) := by
    have path : Path (layout α u) (d u) (.inl a) (.inl b) (d u a b) := routes α u a b
    exact path.lift (L' := padLayout m α u) (old_dist m u) fun e => ⟨.old e, rfl⟩
  have armRoute (i : Option (Fin m)) : R (.inl (.inl center)) (.inr i) :=
    Route.direct md (.centerTo i) rfl
  have cross (a : Label h f p) (i : Option (Fin m)) : R (.inl a) (.inr i) := by
    apply Route.via (old a (.inl center)) (armRoute i)
    simp [padded, (metric u).diag]
  rcases x with a | i <;> rcases y with b | j
  · exact old a b
  · exact cross a j
  · exact Route.flip (cross b i) md
  by_cases eq : i = j
  · subst j
    exact Route.self md _
  rcases i with _ | i <;> rcases j with _ | j
  · contradiction
  · exact Route.direct md (.hubTo j) rfl
  · apply Route.flip _ md
    exact Route.direct md (.hubTo i) rfl
  · apply Route.via (Route.flip (armRoute (some i)) md) (armRoute (some j))
    have ne : i ≠ j := fun h => eq (congrArg some h)
    norm_num [padded, arm, (metric u).diag, ne]

end Gadget

open Gadget

/-- The unpadded family requires one edge per cell and block,
plus a linear-size graph for the fixed distances. -/
theorem realized (hp : 2 ≤ p) (u : Secret h f p) :
    Realized (d u) (4 * (h*h) + 2*h + Fintype.card (Label h f p) + h*h*f +
      f * (8*p + 2*(Nat.sqrt p + 1)^2)) := by
  let : Nonempty (Label h f p) := ⟨.inl center⟩
  obtain ⟨α⟩ := has_code hp
  rw [← edge_count]
  exact (scheme α u).realized (metric u) (slots h f hp) (valid α u) (routes α u)

/-- The extra hub and leaves fit the realization budget used in the
parameter selection, including the two families of direct edges. -/
theorem padded_realized (m : ℕ) (hp : 2 ≤ p) (u : Secret h f p) :
    Realized (padded m u) (edgeBudget (Fintype.card (Padded h f p m)) h f p m) := by
  let : Nonempty (Padded h f p m) := ⟨.inr none⟩
  obtain ⟨α⟩ := has_code hp
  rw [← pad_edges]
  exact ((scheme α u).lift (old_dist m u)).realized (padded_metric m u)
    (pad_slots h f m hp) (pad_valid m α u) (pad_routes m α u)

end Recover.Grid
