import RankFour.SimultaneousRank
import RankFour.TenGraph

/-! A fixed graph with the exact inverse-linear loss from the question
in Hexagon 2612.09426v1, section 16. -/

namespace RankFour.Ten

open Module Signed

/-- No finite size attains four, even allowing a separate field per size. -/
theorem all_fields (d r : ℕ) (hd : 0 < d) :
    (∃ (K : Type) (_ : Field K), BlockFit K graph.adj d r) ↔ 4*d+1 ≤ r := by
  constructor
  · rintro ⟨K,_,fit⟩
    by_cases h : (2 : K) = 0
    · have := graph.lower_of_two h fit
      omega
    · exact ((nonattainment K h).2 d r hd).mp fit
  · exact fun h => ⟨ℚ,inferInstance,((nonattainment ℚ (by norm_num)).2 d r hd).mpr h⟩

theorem projective_nonattainment (K : Type) [RCLike K] (d r : ℕ) (hd : 0 < d) :
    graph.Projective K d r ↔ 4*d+1 ≤ r := by
  let : NeZero d := ⟨hd.ne'⟩
  let f := euclid K d
  let := NormedAddCommGroup.induced _ _ f f.injective
  let := InnerProductSpace.induced f
  have dim : finrank K (Fin d → K) = d := by simp
  constructor
  · intro h
    rcases (graph.projective_lower h).eq_or_lt with eq|lt
    · subst r
      obtain ⟨v,_,hv⟩ := graph.projective_extract (E := Fin d → K) (by rw [dim]; exact h)
      exact (lower v hv).elim
    · exact lt
  · intro hr
    obtain ⟨u,hu,near⟩ := upper_in K d (unitary K d)
      (cycle_mem K d) (signs_mem K d) (reorder_mem K d)
    have b := graph.projective_upper u (r - 4*d) hu (fun t =>
      ⟨(near t).1, (near t).2.trans (by omega)⟩)
    rwa [dim, Nat.add_sub_of_le (by omega : 4*d ≤ r)] at b

/-- All four conventions agree. For the third clause the field can vary
even before taking the infimum over block sizes. -/
theorem inverse_linear :
    Fintype.card graph.Vertex = 274 ∧
    (∀ (K : Type) [Field K], (2 : K) ≠ 0 →
      fractional K graph.adj = 4 ∧
      ∀ d r : ℕ, 0 < d → (BlockFit K graph.adj d r ↔ 4*d+1 ≤ r)) ∧
    (∀ d r : ℕ, 0 < d →
      ((∃ (K : Type) (_ : Field K), BlockFit K graph.adj d r) ↔ 4*d+1 ≤ r)) ∧
    ∀ (K : Type) [RCLike K], projRank graph K = 4 ∧
      ∀ d r : ℕ, 0 < d → (graph.Projective K d r ↔ 4*d+1 ≤ r) := by
  refine ⟨card_vertices,nonattainment,all_fields,fun K _ => ?_⟩
  exact ⟨projective_four_of_upper graph K (fun d hd =>
    (projective_nonattainment K d _ hd).mpr le_rfl), projective_nonattainment K⟩

end RankFour.Ten
