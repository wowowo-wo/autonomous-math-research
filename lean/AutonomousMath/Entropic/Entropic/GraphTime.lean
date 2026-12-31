import Entropic.CountingTime
import Entropic.Adjacency
import Entropic.Space

namespace Entropic
open Finset
noncomputable section

variable {X : Type} [Fintype X] (G : SimpleGraph X) [DecidableRel G.Adj]
  {d : ℕ} (hd : 3 ≤ d) (hG : G.IsRegularOfDegree d)
  (E : Finset (X × X)) (hv : ∀ p ∈ E, G.Adj p.1 p.2)

include hv in
theorem graph_legal : ∀ p ∈ E, p.2 ∈ (ofGraph G hd hG).N p.1 := by
  intro p hp
  rw [graph_neighbors, G.mem_neighborFinset]
  exact hv p hp

include hv in
theorem graph_counting (he : E.Nonempty) :
    let R := ofGraph G hd hG
    let j := countingTime (d - 1 : ℝ) (d * (Fintype.card X : ℝ)) E.card
    E.card * R.q ^ j ≤ R.space.card ∧
      (R.space.card : ℝ) ≤ E.card * R.q ^ (j+1) := by
  let R := ofGraph G hd hG
  have hs : E ⊆ R.space :=
    fun p hp => (R.mem_space p).mpr (graph_legal G hd hG E hv p hp)
  have ht := countingTime_spec (q := R.q) (by linarith [R.q_two])
    (Nat.cast_pos.mpr (card_pos.mpr he)) (Nat.cast_le.mpr (card_le_card hs))
  have hc : (R.space.card : ℝ) = d * (Fintype.card X : ℝ) := by
    rw [R.space_card, Nat.cast_mul]
    rfl
  rw [hc] at ht
  change E.card * R.q ^ _ ≤ R.space.card ∧ (R.space.card : ℝ) ≤ E.card * R.q ^ _
  rw [hc]
  exact ht

end
end Entropic
