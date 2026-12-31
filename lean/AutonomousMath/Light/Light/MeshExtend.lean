import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Topology.Sequences

namespace Light
open Filter Topology

theorem extend_mesh {X : Type*} [MetricSpace X] [CompleteSpace X] (S : Set ℝ) (f : ℝ → X)
    (hl : ∀ x ∈ S, ∀ y ∈ S, dist (f x) (f y) ≤ dist x y)
    (hd : Set.Icc (0:ℝ) 1 ⊆ closure S) :
    ∃ g : ℝ → X, LipschitzWith 1 g ∧ ∀ x ∈ S, x ∈ Set.Icc (0:ℝ) 1 → g x = f x := by
  let p := fun x : ℝ => max 0 (min x 1)
  have hp : LipschitzWith 1 p := by
    simpa [p] using (LipschitzWith.const (α := ℝ) (0:ℝ)).max
      (LipschitzWith.id.min (LipschitzWith.const 1))
  have hm (x : ℝ) : p x ∈ closure S :=
    hd ⟨le_max_left _ _, max_le zero_le_one (min_le_right _ _)⟩
  choose u hu ht using fun x => mem_closure_iff_seq_limit.mp (hm x)
  have hc (x : ℝ) : CauchySeq (fun n => f (u x n)) := by
    apply Metric.cauchySeq_iff.mpr
    intro ε he
    obtain ⟨N,hN⟩ := Metric.cauchySeq_iff.mp (ht x).cauchySeq ε he
    exact ⟨N, fun i hi j hj => (hl _ (hu x i) _ (hu x j)).trans_lt (hN i hi j hj)⟩
  choose g hg using fun x => cauchySeq_tendsto_of_complete (hc x)
  refine ⟨g, LipschitzWith.of_dist_le_mul fun x y => ?_, fun x hx hi => ?_⟩
  · apply le_trans _ (hp.dist_le_mul x y)
    exact le_of_tendsto_of_tendsto ((hg x).dist (hg y)) ((ht x).dist (ht y))
      (Eventually.of_forall fun n => hl _ (hu x n) _ (hu y n))
  · have hpx : p x = x := by simp [p, min_eq_left hi.2, max_eq_right hi.1]
    have hh : dist (g x) (f x) ≤ dist (p x) x :=
      le_of_tendsto_of_tendsto ((hg x).dist tendsto_const_nhds) ((ht x).dist tendsto_const_nhds)
        (Eventually.of_forall fun n => hl _ (hu x n) _ hx)
    rw [hpx, dist_self] at hh
    exact dist_eq_zero.mp (le_antisymm hh dist_nonneg)

end Light
