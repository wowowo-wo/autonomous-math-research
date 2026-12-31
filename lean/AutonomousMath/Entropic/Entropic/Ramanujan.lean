import Entropic.GraphEntropy
import Entropic.GraphTime
import Entropic.AllEdges

namespace Entropic
open Finset Real
noncomputable section

/-- Theorem 1.1. The window is positive, independent of graph and starting set,
and centered at the floor of the base-(d-1) logarithm of dN/k. -/
theorem ramanujan_window (d : ℕ) (hd : 3 ≤ d) (ε : ℝ) (he : 0 < ε) :
    let q := (d : ℝ) - 1
    ∃ b : ℕ, 0 < b ∧
      ∀ (X : Type) [Fintype X] (G : SimpleGraph X) [DecidableRel G.Adj]
        (hG : G.IsRegularOfDegree d),
      AdjacencyBound G d (fun μ => |μ| ≤ tree q) →
      ∀ E : Finset (X × X), E.Nonempty → (∀ p ∈ E, G.Adj p.1 p.2) →
      let R := ofGraph G hd hG
      let j := countingTime q (d * (Fintype.card X : ℝ)) E.card
      (∀ t : ℕ, t + b ≤ j → 1 - ε ≤ R.tv (R.directed E t)) ∧
      (∀ t : ℕ, j + b ≤ t → R.tv (R.directed E t) ≤ ε) := by
  let q := (d : ℝ) - 1
  have hq : 2 ≤ q := by unfold q; linarith [show (3 : ℝ) ≤ d by exact_mod_cast hd]
  obtain ⟨b, h⟩ := all_edges q ε hq he
  refine ⟨b + 1, Nat.succ_pos _, ?_⟩
  intro X _ G _ hG hb E hn hv
  let j := countingTime q (d * (Fintype.card X : ℝ)) E.card
  obtain ⟨lo, hi⟩ := graph_counting G hd hG E hv hn
  obtain ⟨early, late⟩ := h X (ofGraph G hd hG) rfl
    (Kernel.absolute_of_eigenvalues (graph_bound G hd hG hb)) E hn
    (graph_legal G hd hG E hv) j lo hi
  exact ⟨fun t ht => early t ((Nat.add_le_add_left (Nat.le_succ b) t).trans ht),
    fun t ht => late t ((Nat.add_le_add_left (Nat.le_succ b) j).trans ht)⟩

/-- Directed entropy at and after counting time needs only the upper spectral bound. -/
theorem graph_directed_entropy (d : ℕ) (hd : 3 ≤ d) :
    let q := (d : ℝ) - 1
    ∃ D : ℝ, 0 ≤ D ∧
      ∀ (X : Type) [Fintype X] (G : SimpleGraph X) [DecidableRel G.Adj]
        (hG : G.IsRegularOfDegree d),
      AdjacencyBound G d (fun μ => μ ≤ tree q) →
      ∀ E : Finset (X × X), E.Nonempty → (∀ p ∈ E, G.Adj p.1 p.2) →
      ∀ t : ℕ, countingTime q (d * (Fintype.card X : ℝ)) E.card ≤ t →
        log (d * (Fintype.card X : ℝ)) - entropy ((ofGraph G hd hG).directed E t) ≤ D := by
  let q := (d : ℝ) - 1
  have hq : 2 ≤ q := by unfold q; linarith [show (3 : ℝ) ≤ d by exact_mod_cast hd]
  obtain ⟨D, hD, h⟩ := all_kl q hq
  refine ⟨D, hD, ?_⟩
  intro X _ G _ hG hb E hn hv t ht
  have hi := (graph_counting G hd hG E hv hn).2
  have hle := hi.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ (by linarith : 1 ≤ q) (Nat.succ_le_succ ht)) (by positivity))
  have hh := h X (ofGraph G hd hG) rfl
    (Kernel.upper_of_eigenvalues (graph_bound G hd hG hb)) E hn
    (graph_legal G hd hG E hv) t hle
  rw [Regular.space_card, Nat.cast_mul] at hh
  exact hh

end
end Entropic
