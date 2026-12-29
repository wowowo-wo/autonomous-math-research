import ComponentCosts.EdgeRank
import ComponentCosts.Variation

/-! Exact costs of filtrations by edge spaces. The coefficient is the
total increase in graphic rank over the union of all earlier edge sets. -/

namespace ComponentCosts.ExactCost

variable {G X : Type} [PartialOrder G] [Fintype G] [DecidableEq X] [Fintype X]

omit [Fintype X] in
private theorem monotone_space (K : Type) [Field K] (d : ℕ) :
    Monotone (space (X := X) K d) := by
  intro S T h
  apply (space_le_iff K d S _).mpr
  intro e he w
  exact (space_le_iff K d T _).mp le_rfl e (h he) w

omit [Fintype G] [Fintype X] in
private theorem prior_space (K : Type) [Field K] (d : ℕ) (S : G → Set (X × X)) (g : G) :
    (⨆ h, ⨆ (_ : h < g), space K d (S h)) =
      space K d {e | ∃ h, h < g ∧ e ∈ S h} := by
  apply le_antisymm
  · refine iSup_le fun h => iSup_le fun lt => monotone_space K d ?_
    exact fun _ he => ⟨h, lt, he⟩
  · apply (space_le_iff K d _ _).mpr
    rintro e ⟨h, lt, he⟩ w
    have le : space K d (S h) ≤ ⨆ k, ⨆ (_ : k < g), space K d (S k) :=
      le_iSup₂_of_le h lt le_rfl
    exact le ((space_le_iff K d (S h) _).mp le_rfl e he w)

/-- The coefficient depends only on the ordered family of edge sets.
The same formula holds for every field and every block size. -/
theorem uniform_cost (S : G → Set (X × X)) (mono : Monotone S) :
    ∃ a : ℕ, ∀ (K : Type) [Field K] (d r : ℕ),
      Feasible (fun g => space K d (S g)) r ↔ a*d ≤ r := by
  refine ⟨∑ g, (edgeRank (S g) - edgeRank {e | ∃ h, h < g ∧ e ∈ S h}), ?_⟩
  intro K _ d r
  rw [variation (fun g => space K d (S g)) ((monotone_space K d).comp mono) r, Finset.sum_mul]
  apply iff_of_eq
  apply congrArg (fun n : ℕ => n ≤ r)
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [prior_space K d S g, space_rank, space_rank, Nat.sub_mul]

omit [DecidableEq X] [Fintype X] in
/-- A failure of transitivity requires three strictly increasing
positive distances, each consecutive pair within the scale factor. -/
theorem scales_closed [MetricSpace X] {q : ℝ} (hq : 1 ≤ q)
    (no : ¬ ∃ a b c : ℝ, (∃ x y : X, dist x y = a) ∧
      (∃ x y : X, dist x y = b) ∧ (∃ x y : X, dist x y = c) ∧
      0 < a ∧ a < b ∧ b < c ∧ b ≤ q*a ∧ c ≤ q*b ∧ q*a < c) :
    ∀ x y u v w z : X, dist u v ≤ q * dist x y →
      dist w z ≤ q * dist u v → dist w z ≤ q * dist x y := by
  intro x y u v w z ab bc
  by_contra! ac
  have lt : dist x y < dist u v := by
    by_contra! h
    exact ac.not_ge (bc.trans (mul_le_mul_of_nonneg_left h (zero_le_one.trans hq)))
  have pos : 0 < dist x y := by
    rcases (dist_nonneg (x := x) (y := y)).eq_or_lt with e | h
    · rw [← e, mul_zero] at ab
      exact (lt.not_ge (ab.trans dist_nonneg)).elim
    · exact h
  exact no ⟨dist x y, dist u v, dist w z, ⟨x,y,rfl⟩, ⟨u,v,rfl⟩, ⟨w,z,rfl⟩,
    pos, lt, ab.trans_lt ac, ab, bc, ac⟩

end ComponentCosts.ExactCost
