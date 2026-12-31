import RootedBallCounts.DictionaryBound
import RootedBallCounts.UpperConsequences

namespace RootedBallCounts
namespace Graphs
open SimpleGraph Distances Real
noncomputable section
open scoped Classical

variable {V D X : Type} {W : D → Type}
variable [Fintype V] [Fintype X] [Fintype D] [∀ d, Fintype (W d)]
variable {R : ℕ}

def cost (n R : ℕ) : ℝ := (n:ℝ)/R * (log n + log (2*n/R)^2)

theorem C_nonnegative : 0 ≤ C :=
  le_trans (by norm_num : (0:ℝ) ≤ 10^13) (le_max_left _ _)

/-- Large radii require no degree hypothesis. -/
theorem large_radius (E : X → SimpleGraph V) (conn : ∀ i, (E i).Connected)
    (distinct : ∀ i j, Nonempty (E i ≃g E j) → i = j)
    (K : ∀ d, SimpleGraph (W d)) (root : ∀ d, W d)
    (list : Fintype.card D ≤ Fintype.card V)
    (allow : ∀ i, Allowed K root R (E i))
    (n : 2 ≤ Fintype.card V) (pos : 1 ≤ R) (order : R ≤ Fintype.card V)
    (big : log (2*Fintype.card V/R) ≤ R) :
    log (max 1 (Fintype.card X : ℝ)) ≤ C * (1 + C * exp C) * cost (Fintype.card V) R := by
  have deg (i : X) (x : V) : (E i).degree x ≤ Fintype.card V := by
    rw [← card_neighborFinset_eq_degree]
    exact Finset.card_le_univ _
  exact Numeric.large (by exact_mod_cast n) (by exact_mod_cast pos) (Nat.cast_le.mpr order)
    C_nonnegative big (dictionary_bound E conn distinct K root list allow pos order _ deg)

/-- Upper half of the sharp two-sided estimate for any fixed degree bound. -/
theorem bounded_degree (E : X → SimpleGraph V) (conn : ∀ i, (E i).Connected)
    (distinct : ∀ i j, Nonempty (E i ≃g E j) → i = j)
    (G : SimpleGraph V) (deck : ∀ i, SameDeck R G (E i))
    (n : 2 ≤ Fintype.card V) (pos : 1 ≤ R) (order : R ≤ Fintype.card V)
    (Δ : ℕ) (degree : ∀ i x, (E i).degree x ≤ Δ) :
    log (max 1 (Fintype.card X : ℝ)) ≤ C * (1 + 2*Δ + C * exp C) *
      min (Fintype.card V * log (Fintype.card V)) (cost (Fintype.card V) R) :=
  Numeric.bounded (by exact_mod_cast n) (by exact_mod_cast pos) (Nat.cast_le.mpr order)
    C_nonnegative (Nat.cast_nonneg Δ) (deck_bound E conn distinct G deck pos order Δ degree)

end
end Graphs
end RootedBallCounts
