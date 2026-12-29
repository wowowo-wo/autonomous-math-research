import RankFour.TenSystem
import RankFour.CycleProfile

/-! A fixed undirected graph with an independent set of size four and
block minrank precisely 4d + 1 in every positive dimension. -/

namespace RankFour.Ten

def graph : CycleGraph.Data Index Test := ⟨slot, wire, neg, correct⟩

theorem card_vertices : Fintype.card graph.Vertex = 274 := by
  rw [graph.card_vertices]
  simp [Index, Test]

/-- The entries in adj are conflicts, hence nonedges of the side-information graph.
Fitting matrices need not be symmetric. -/
theorem nonattainment (K : Type) [Field K] (two : (2 : K) ≠ 0) :
    fractional K graph.adj = 4 ∧
    ∀ d r : ℕ, 0 < d → (BlockFit K graph.adj d r ↔ 4*d+1 ≤ r) := by
  let : NeZero (2 : K) := ⟨two⟩
  have p := graph.profile two (by
    intro d hd
    let : NeZero d := ⟨hd.ne'⟩
    exact upper K d)
  refine ⟨p.1, fun d r hd => ?_⟩
  let : NeZero d := ⟨hd.ne'⟩
  rw [p.2 d r hd]
  constructor
  · rintro (lt | ⟨_,v,hv⟩)
    · exact lt
    · exact (lower v hv).elim
  · exact Or.inl

end RankFour.Ten
