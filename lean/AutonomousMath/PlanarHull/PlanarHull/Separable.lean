import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Tactic.Linarith

/-! # A bounded sequence model for each separable metric space -/

namespace PlanarHull

/-- Distances to a dense sequence, normalized at its first point, give
bounded coordinates with the prescribed supremum distance. -/
theorem separable {A : Type*} [MetricSpace A] [TopologicalSpace.SeparableSpace A] [Nonempty A] :
    ∃ z : A → ℕ → ℝ,
      (∀ a b, IsLUB (Set.range fun i => |z a i - z b i|) (Dist.dist a b)) ∧
      ∀ a, ∃ R : ℝ, ∀ i, |z a i| ≤ R := by
  let x := TopologicalSpace.denseSeq A
  have dense : DenseRange x := TopologicalSpace.denseRange_denseSeq A
  refine ⟨fun a i => Dist.dist a (x i) - Dist.dist (x 0) (x i), ?_,
    fun a => ⟨Dist.dist a (x 0), fun i => abs_dist_sub_le a (x 0) (x i)⟩⟩
  intro a b
  simp only [sub_sub_sub_cancel_right]
  constructor
  · rintro _ ⟨i,rfl⟩
    exact abs_dist_sub_le a b (x i)
  intro c upper
  apply le_of_forall_pos_le_add
  intro ε hε
  obtain ⟨i,hi⟩ := dense.exists_dist_lt b (half_pos hε)
  have bound := (le_abs_self _).trans (upper (Set.mem_range_self i))
  linarith only [hi,bound,_root_.dist_triangle a (x i) b,_root_.dist_comm b (x i)]

end PlanarHull
