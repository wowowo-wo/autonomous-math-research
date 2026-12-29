import RankFour.TenSimultaneous

namespace RankFour.Ten

/-- A clique in the conflict relation is an independent set in the
side-information graph. Dimension nine at block size two rules out five. -/
theorem independence :
    IsGreatest {n : ℕ | ∃ a : Fin n → graph.Vertex,
      ∀ i j, i ≠ j → a j ∈ graph.adj (a i)} 4 := by
  exact graph.independence_four (((nonattainment ℚ (by norm_num)).2 2 9
    (by decide)).mpr (by decide))

/-- Each of the minima in the fixed-graph theorem, including the one
where the field may vary with block length. -/
theorem fixed_graph :
    Fintype.card graph.Vertex = 274 ∧
    (∀ i, i ∉ graph.adj i) ∧ (∀ i j, j ∈ graph.adj i → i ∈ graph.adj j) ∧
    IsGreatest {n : ℕ | ∃ a : Fin n → graph.Vertex,
      ∀ i j, i ≠ j → a j ∈ graph.adj (a i)} 4 ∧
    ∀ d : ℕ, 0 < d →
      (∀ (K : Type) [Field K], (2 : K) ≠ 0 →
        IsLeast {r | BlockFit K graph.adj d r} (4*d+1)) ∧
      IsLeast {r | ∃ (K : Type) (_ : Field K), BlockFit K graph.adj d r} (4*d+1) ∧
      ∀ (K : Type) [RCLike K], IsLeast {r | graph.Projective K d r} (4*d+1) := by
  refine ⟨card_vertices, graph.irrefl, fun _ _ => graph.symm, independence, ?_⟩
  intro d hd
  refine ⟨fun K _ two => ?_, ⟨(all_fields d _ hd).mpr le_rfl,
    fun _ => (all_fields d _ hd).mp⟩, fun K _ => ?_⟩
  · have h := (nonattainment K two).2 d
    exact ⟨(h _ hd).mpr le_rfl, fun _ => (h _ hd).mp⟩
  · exact ⟨(projective_nonattainment K d _ hd).mpr le_rfl,
      fun _ => (projective_nonattainment K d _ hd).mp⟩

end RankFour.Ten
