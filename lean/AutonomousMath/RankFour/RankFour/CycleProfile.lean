import RankFour.CycleRank
import RankFour.Rates

namespace RankFour.CycleGraph.Data

open Module

variable {I T : Type} (g : Data I T) [Finite I] [Finite T]
  {K : Type} [Field K]

/-- A common field and graph, with no change of block length in either direction. -/
theorem profile (two : (2 : K) ≠ 0)
    (near : ∀ d : ℕ, 0 < d → ∃ v : I → (End K (Fin d → K))ˣ, ∀ t,
      (g.product v t)^2 = 1 ∧ finrank K (LinearMap.range ((g.product v t).val - 1)) ≤ 1) :
    fractional K g.adj = 4 ∧
    ∀ d r : ℕ, 0 < d → (BlockFit K g.adj d r ↔ 4*d < r ∨
      (r = 4*d ∧ ∃ v : I → (End K (Fin d → K))ˣ, ∀ t, g.product v t = 1)) := by
  have hi (d : ℕ) (hd : 0 < d) : BlockFit K g.adj d (4*d+1) := by
    obtain ⟨v,hv⟩ := near d hd
    exact g.fit_with_spare two v 1 hv
  refine ⟨?_, ?_⟩
  · simpa using fractional_of_unit_gap 4 (K := K) (U := g.adj)
      (fun d hd => ⟨hi d hd, fun _ => g.lower_bound⟩)
  · intro d r hd
    constructor
    · intro h
      rcases (g.lower_bound h).eq_or_lt with e|l
      · subst r
        exact Or.inr ⟨rfl,(g.at_four two).mp h⟩
      · exact Or.inl l
    · rintro (lt | ⟨rfl,h⟩)
      · obtain ⟨M,p,q,b⟩ := hi d hd
        exact ⟨M,p,q,b.trans lt⟩
      · exact (g.at_four two).mpr h

end RankFour.CycleGraph.Data
