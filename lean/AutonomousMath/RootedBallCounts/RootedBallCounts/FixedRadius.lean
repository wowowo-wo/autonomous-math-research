import RootedBallCounts.PowerBound
import RootedBallCounts.Deck

namespace RootedBallCounts
namespace Graphs
open SimpleGraph Finset Peeling Real
open scoped Classical

variable {V D X : Type} {W : D → Type}
variable [Fintype V] [Fintype D] [Fintype X] [∀ d, Fintype (W d)] {R : ℕ}

/-- A complementary estimate for small radii. Only one chart is used per
peeling step. No degree bound or prescribed frequencies are required. -/
theorem power_dictionary (E : X → SimpleGraph V) (conn : ∀ i, (E i).Connected)
    (distinct : ∀ i j, Nonempty (E i ≃g E j) → i = j)
    (K : ∀ d, SimpleGraph (W d)) (root : ∀ d, W d)
    (list : Fintype.card D ≤ Fintype.card V)
    (allow : ∀ i, Allowed K root R (E i))
    (hn : 2 ≤ Fintype.card V) (pos : 1 ≤ R) :
    log (max 1 (Fintype.card X : ℝ)) ≤
      10 * Fintype.card V * exp (log (Fintype.card V) / R) * log (Fintype.card V) := by
  let T := {d // Fintype.card (W d) ≤ Fintype.card V}
  have few : Fintype.card T ≤ Fintype.card V :=
    (Fintype.card_le_of_injective (fun t : T => t.val) Subtype.val_injective).trans list
  have ok (i : X) : Allowed (fun t : T => K t.val) (fun t => root t.val) R (E i) := by
    intro x
    obtain ⟨d,f,h⟩ := allow i x
    have size : Fintype.card (W d) ≤ Fintype.card V :=
      Fintype.card_le_of_injective (fun y => (f y).val)
        (fun _ _ e => f.injective (Subtype.ext e))
    exact ⟨⟨d,size⟩,f,h⟩
  exact power_log hn pos (fun _ cap => power_bound E conn distinct
    (fun t : T => K t.val) (fun t => root t.val) few (fun t => t.property) ok pos cap)

theorem power_deck (E : X → SimpleGraph V) (conn : ∀ i, (E i).Connected)
    (distinct : ∀ i j, Nonempty (E i ≃g E j) → i = j)
    (G : SimpleGraph V) (deck : ∀ i, SameDeck R G (E i))
    (hn : 2 ≤ Fintype.card V) (pos : 1 ≤ R) :
    log (max 1 (Fintype.card X : ℝ)) ≤
      10 * Fintype.card V * exp (log (Fintype.card V) / R) * log (Fintype.card V) :=
  power_dictionary E conn distinct (fun x => G.induce (closed G x R))
    (fun x => center G x R) le_rfl (fun i => allowed_of_deck (deck i)) hn pos

end Graphs
end RootedBallCounts
