import MergeRanks.Square
import MergeRanks.Necessity
import MergeRanks.MetricTimes

/-!
# Characterization and optimal factor

For every finite label set V and a single sample size k, arbitrary
metrics have a bounded recovery factor precisely when the selected
rank comparisons distinguish partitions. In that case all and only the
factors at least the square root of two are attainable.
-/
namespace MergeRanks
open Finset
variable {V : Type*} [DecidableEq V] [Fintype V] {k : ℕ} {U : Finset ℕ}

/-- The numerical criterion is equivalent to separation of partitions. -/
theorem partition_criterion (hk : 3 ≤ k) (hn : k ≤ Fintype.card V)
    (hu : ∀ u ∈ U, 1 ≤ u ∧ u < k) :
    Separates V k U ↔ Enough (Fintype.card V) k U :=
  ⟨fun h => h.enough hk hn hu, fun h => (h.square hk hu).bounded.separates⟩

theorem bounded_iff (hk : 3 ≤ k) (hn : k ≤ Fintype.card V)
    (hu : ∀ u ∈ U, 1 ≤ u ∧ u < k) :
    BoundedRecovery V k U ↔ Separates V k U :=
  ⟨BoundedRecovery.separates,fun h => ((h.enough hk hn hu).square hk hu).bounded⟩

theorem square_iff (hk : 3 ≤ k) (hn : k ≤ Fintype.card V)
    (hu : ∀ u ∈ U, 1 ≤ u ∧ u < k) :
    Square V k U ↔ Enough (Fintype.card V) k U :=
  ⟨fun h => h.bounded.separates.enough hk hn hu, fun h => h.square hk hu⟩

/-- The input of the estimator consists of real merge times on k-sets.
Only entries of ranks in U are specified. -/
theorem selection (hk : 3 ≤ k) (hn : k ≤ Fintype.card V)
    (hu : ∀ u ∈ U, 1 ≤ u ∧ u < k) (K : ℝ) :
    HasEstimator V k U K ↔ Enough (Fintype.card V) k U ∧ Real.sqrt 2 ≤ K := by
  rw [← recovers_iff_estimator hu K]
  constructor
  · intro h
    have r : BoundedRecovery V k U := ⟨K,h⟩
    exact ⟨r.separates.enough hk hn hu,h.lower hk hn⟩
  · rintro ⟨h,he⟩
    exact (h.square hk hu).recovers he

theorem ultra_iff (hk : 3 ≤ k) (hn : k ≤ Fintype.card V)
    (hu : ∀ u ∈ U, 1 ≤ u ∧ u < k) :
    (∀ d e : V → V → ℝ, IsUltrametric d → IsUltrametric e →
      SameReports d e k U → d = e) ↔ Enough (Fintype.card V) k U :=
  ⟨fun h => (separates_of_ultra_exact h).enough hk hn hu,
    fun h _ _ hd he hs => (h.square hk hu).ultra_exact hd he hs⟩

theorem full_lists (hk : 3 ≤ k) (hn : k ≤ Fintype.card V) (K : ℝ) :
    HasEstimator V k (Ico 1 k) K ↔ 2*k ≤ Fintype.card V + 1 ∧ Real.sqrt 2 ≤ K := by
  rw [selection hk hn (fun _ h => mem_Ico.mp h)]
  refine and_congr_left (fun _ => ⟨fun h => h.2.2.2.1, fun h => ?_⟩)
  refine ⟨mem_Ico.mpr (by omega),mem_Ico.mpr (by omega), mem_Ico.mpr (by omega),h,?_⟩
  intro u v e he
  have hc := e.2.2.2 (u+1) (mem_Ico.mpr (by
    have := e.2.2.1
    have := (mem_Ico.mp e.2.1).2
    omega))
  rw [show v-2*u = 0 by omega,zero_mul,add_zero]
  exact h

end MergeRanks
