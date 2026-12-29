import ComponentCosts.Broadcast
import ComponentCosts.Attainment

namespace ComponentCosts

/-- Exact broadcast length for a linear encoder, even if receivers
are allowed arbitrary decoding functions. -/
theorem broadcast_realization (M : AddSubmonoid ℕ) :
    ∃ (I : Type) (_ : Finite I) (U : I → Set I), (∀ i, i ∉ U i) ∧
      ∀ (k : Type) [Field k] (d r : ℕ), 0 < d →
        (LinearBroadcast k U d r ↔ 3*d < r ∨ (3*d = r ∧ d ∈ M)) := by
  obtain ⟨I,hI,U,hu,h⟩ := realization M
  refine ⟨I,hI,U,hu,?_⟩
  intro k _ d r hd
  exact (broadcast_iff hu).trans ((h k).2.2 d r hd)

end ComponentCosts
