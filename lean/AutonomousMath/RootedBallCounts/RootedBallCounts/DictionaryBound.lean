import RootedBallCounts.Deck
import RootedBallCounts.Small
import RootedBallCounts.UpperUniform

namespace RootedBallCounts
namespace Graphs
open SimpleGraph Distances Real
noncomputable section
open scoped Classical

variable {V D X : Type} {W : D → Type}
variable [Fintype V] [Fintype X] [Fintype D] [∀ d, Fintype (W d)]
variable {R : ℕ}

/-- An absolute constant. The Ramsey step makes it very large. -/
def C : ℝ := max (10^13) (Numeric.constant overlapCap)

def logBudget (n R Δ : ℕ) : ℝ :=
  C * ((n:ℝ)/R * log n + n * log (2*n/R) *
    min (Δ:ℝ) (exp (C * log (2*n/R) / R) - 1))

/-- A uniform upper bound with no promise on the supplied list, including
the possibility of disconnected types or types too large to occur. -/
theorem dictionary_bound (E : X → SimpleGraph V) (conn : ∀ i, (E i).Connected)
    (distinct : ∀ i j, Nonempty (E i ≃g E j) → i = j)
    (K : ∀ d, SimpleGraph (W d)) (root : ∀ d, W d)
    (list : Fintype.card D ≤ Fintype.card V)
    (allow : ∀ i, Allowed K root R (E i))
    (pos : 1 ≤ R) (order : R ≤ Fintype.card V)
    (Δ : ℕ) (degree : ∀ i x, (E i).degree x ≤ Δ) :
    log (max 1 (Fintype.card X : ℝ)) ≤ logBudget (Fintype.card V) R Δ := by
  let n := Fintype.card V
  let s := R / 10000
  have nn : 1 ≤ n := pos.trans order
  by_cases big : 10^7 ≤ s
  · let q := 2 * budget n s
    let T := {d // (K d).Connected ∧ Fintype.card (W d) ≤ n}
    have few : Fintype.card T ≤ n :=
      (Fintype.card_le_of_injective (fun t : T => t.val) Subtype.val_injective).trans list
    have ok (i : X) : Allowed (fun t : T => K t.val) (fun t => root t.val) R (E i) := by
      intro x
      obtain ⟨d,f,h⟩ := allow i x
      have size : Fintype.card (W d) ≤ n :=
        Fintype.card_le_of_injective (fun y => (f y).val)
          (fun _ _ e => f.injective (Subtype.ext e))
      exact ⟨⟨d,f.connected_iff.mpr (ball_connected (conn i) x),size⟩,f,h⟩
    have scale : Numeric.Scale n R s q :=
      ⟨big,by unfold s; omega,by unfold s; omega,order,rfl⟩
    have : Nonempty V := Fintype.card_pos_iff.mp nn
    exact Numeric.from_count (Δ := Δ) scale few (Nat.cast_nonneg overlapCap)
      (le_max_right _ _) (fun k m => finite_count E conn distinct
        (fun t : T => K t.val) (fun t => root t.val)
        (fun t => t.property.1) (fun t => t.property.2) ok scale.low big
        (show 2 * budget n s ≤ q from le_rfl) Δ degree (k := k) (m := m))
  · have nr : (R:ℝ) ≤ n := Nat.cast_le.mpr order
    have lo : (1:ℝ) ≤ R := by exact_mod_cast pos
    have hi : (R:ℝ) ≤ 10^11 := by exact_mod_cast (show R ≤ 10^11 by unfold s at big; omega)
    have hc : 10^13 ≤ C := le_max_left _ _
    have cap (i : X) (x : V) : (E i).degree x ≤ min Δ n := by
      apply le_min (degree i x)
      rw [← card_neighborFinset_eq_degree]
      exact Finset.card_le_univ _
    have b := (log_adjacency (adjacency_count E distinct _ cap)).trans
      (small_scale nr lo hi hc (Nat.cast_nonneg _)
        (Nat.cast_le.mpr (min_le_right Δ n)))
    unfold logBudget
    rw [mul_div_assoc 2 (Fintype.card V:ℝ) (R:ℝ)]
    have ratio : 1 ≤ (n:ℝ)/R := (one_le_div (by linarith)).mpr nr
    have l : 0 ≤ log (2*((n:ℝ)/R)) := log_nonneg (by linarith)
    exact b.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl
      (mul_le_mul_of_nonneg_left (min_le_min (Nat.cast_le.mpr (min_le_left Δ n)) le_rfl)
        (mul_nonneg (Nat.cast_nonneg _) l))) (by linarith : 0 ≤ C))

/-- In particular, the same estimate holds for a single deck. -/
theorem deck_bound (E : X → SimpleGraph V) (conn : ∀ i, (E i).Connected)
    (distinct : ∀ i j, Nonempty (E i ≃g E j) → i = j)
    (G : SimpleGraph V) (deck : ∀ i, SameDeck R G (E i))
    (pos : 1 ≤ R) (order : R ≤ Fintype.card V)
    (Δ : ℕ) (degree : ∀ i x, (E i).degree x ≤ Δ) :
    log (max 1 (Fintype.card X : ℝ)) ≤ logBudget (Fintype.card V) R Δ :=
  dictionary_bound E conn distinct (fun x => G.induce (closed G x R))
    (fun x => center G x R) le_rfl (fun i => allowed_of_deck (deck i)) pos order Δ degree

end
end Graphs
end RootedBallCounts
