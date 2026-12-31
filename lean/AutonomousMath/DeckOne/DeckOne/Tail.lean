import DeckOne.Deviation
import DeckOne.Disclose
import DeckOne.Far

/-! Exponential penalty for being far from bipartite, uniformly over
lists of rooted radius-one cards. -/
namespace DeckOne
open SimpleGraph Finset
open scoped Classical
noncomputable section

variable {V I J : Type} [Fintype V] [Fintype I] [Fintype J]

/-- Every two-coloring leaves at least h monochromatic edges. Equivalently
at least h edges must be deleted to obtain a bipartite graph. -/
def FarFromCut (G : SimpleGraph V) (h : ℕ) : Prop :=
  ∀ S : Finset V, h ≤ (internal G.edgeFinset S).card

/-- The capped count is over labeled graphs, with no connectivity assumption
or degree bound. The overhead is exponential in O(n^(3/2) log n). -/
theorem list_tail (G : I → SimpleGraph V) (C : J → RootCard)
    (size : Fintype.card J ≤ Fintype.card V)
    (fit : ∀ i x, ∃ j, Fits (G i) x (C j))
    (inj : Function.Injective G) (large : 12 ≤ Fintype.card V)
    (h : ℕ) (far : ∀ i, FarFromCut (G i) h) :
    2^(h/100000) * Fintype.card I ≤ overhead (Fintype.card V) *
      fees (Fintype.card V) * 2^(Fintype.card V ^ 2 / 4) := by
  obtain ⟨W,hw,good,cov⟩ := list_cover G C size fit inj large
  apply cover_deviation W hw cov
  intro c hc F fixed
  obtain ⟨hu,q,S,hs⟩ := good c hc
  let t := h/100000
  by_cases small : c.1.card + t ≤ Fintype.card V ^ 2 / 4
  · apply (Nat.mul_le_mul_left _ (cell_size inj fixed)).trans
    rw [← pow_add]
    apply le_trans _ (Nat.le_mul_of_pos_left _ (by unfold fees; positivity))
    exact Nat.pow_le_pow_right (by decide) (by unfold t at small; omega)
  apply le_trans _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) q))
  apply cell_deviation inj fixed (rect c.1 S)
  · intro A e he
    exact (mem_sdiff.mp (mem_filter.mp he).1).1
  · intro i _
    exact far_alternative (t := t) (G i) hu hs (by omega)
      ((show 100000*t ≤ h from Nat.mul_div_le _ _).trans (far i S))
  · intro H sub heavy
    exact disclose G C size fit inj c hu t H (fun i hi => fixed i (sub hi)) heavy

end
end DeckOne
