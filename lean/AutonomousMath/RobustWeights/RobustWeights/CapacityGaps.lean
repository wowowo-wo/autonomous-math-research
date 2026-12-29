import RobustWeights.Basic

/-! # A finite collection of gaps on the real line

The number of gaps longer than a threshold integrates to the sum of the
gaps. We use this with an extra unit of mass for the first component.
-/

namespace RobustWeights.Radial
noncomputable section
open Finset MeasureTheory intervalIntegral

/-- The predecessor among the sampled radii, with a default of zero. -/
def before (R : Finset ℝ) (r : ℝ) : ℝ :=
  (insert 0 (R.filter (· < r))).max' (by simp)

def gap (R : Finset ℝ) (r : ℝ) : ℝ := r - before R r

theorem before_nn (R : Finset ℝ) (r : ℝ) : 0 ≤ before R r :=
  Finset.le_max' _ _ (mem_insert_self _ _)

theorem le_before {R : Finset ℝ} {r s : ℝ} (hr : r ∈ R) (h : r < s) :
    r ≤ before R s :=
  Finset.le_max' _ _ (mem_insert_of_mem (mem_filter.mpr ⟨hr, h⟩))

theorem gap_nn (R : Finset ℝ) {r : ℝ} (hr : 0 ≤ r) : 0 ≤ gap R r := by
  apply sub_nonneg.mpr
  apply Finset.max'_le
  intro u hu
  rcases mem_insert.mp hu with rfl | h
  · exact hr
  exact (mem_filter.mp h).2.le

/-- Summing successive differences to the last radius. -/
theorem sum_gaps (R : Finset ℝ) (nn : ∀ r ∈ R, 0 ≤ r) :
    ∀ r ∈ R, r ≤ ∑ s ∈ R, gap R s := by
  induction R using Finset.induction_on_max with
  | empty => simp
  | insert x S lt ih =>
    have ne : x ∉ S := fun h => (lt x h).false
    have hS (r) (hr : r ∈ S) : 0 ≤ r := nn _ (mem_insert_of_mem hr)
    have same : ∑ r ∈ S, gap (insert x S) r = ∑ r ∈ S, gap S r := by
      apply sum_congr rfl
      intro r hr
      simp [gap, before, filter_insert, (lt r hr).not_gt]
    have bound : before (insert x S) x ≤ ∑ s ∈ S, gap S s := by
      apply Finset.max'_le
      intro u hu
      rcases mem_insert.mp hu with rfl | hu
      · exact sum_nonneg fun r hr => gap_nn _ (hS r hr)
      obtain ⟨hum, hux⟩ := mem_filter.mp hu
      exact ih hS u ((mem_insert.mp hum).resolve_left hux.ne)
    intro r hr
    rw [sum_insert ne, same, gap]
    have hrx : r ≤ x := (mem_insert.mp hr).elim Eq.le (fun h => (lt r h).le)
    linarith

private def active (g t : ℝ) : ℝ := if t < g then 1 else 0

private theorem active_int (g u v : ℝ) : IntervalIntegrable (active g) volume u v := by
  apply Antitone.intervalIntegrable
  intro x y h
  unfold active
  split_ifs <;> linarith

private theorem active_bound {g T : ℝ} (hg : 0 ≤ g) (hT : g ≤ T) :
    g ≤ ∫ t in (0:ℝ)..T, active g t := by
  calc
    g = ∫ _ in (0:ℝ)..g, (1:ℝ) := by simp
    _ ≤ ∫ t in (0:ℝ)..g, active g t := by
      apply integral_mono_on_of_le_Ioo hg intervalIntegrable_const (active_int g 0 g)
      intro t ht
      simp [active, ht.2]
    _ ≤ _ := by
      refine integral_mono_interval le_rfl hg hT ?_ (active_int g 0 T)
      exact Filter.Eventually.of_forall fun t => by
        change (0 : ℝ) ≤ active g t
        unfold active
        split <;> norm_num

theorem integrate {T : ℝ} {M : ℝ → ℝ} (hT : 0 ≤ T) (hi : IntervalIntegrable M volume 0 T)
    (R : Finset ℝ) (g : ℝ → ℝ) (h : ∀ r ∈ R, 0 ≤ g r ∧ g r ≤ T)
    (count : ∀ t, 0 ≤ t → ((R.filter (fun r => t < g r)).card : ℝ) + 1 ≤ M t) :
    T + ∑ r ∈ R, g r ≤ ∫ t in (0:ℝ)..T, M t := by
  have each : ∀ r ∈ R, IntervalIntegrable (active (g r)) volume 0 T :=
    fun _ _ => active_int _ _ _
  have all : IntervalIntegrable (∑ r ∈ R, active (g r)) volume 0 T :=
    IntervalIntegrable.sum R each
  calc
    _ ≤ (∫ _ in (0:ℝ)..T, (1:ℝ)) + ∑ r ∈ R, ∫ t in (0:ℝ)..T, active (g r) t := by
      apply add_le_add
      · simp
      apply sum_le_sum
      intro r hr
      exact active_bound (h r hr).1 (h r hr).2
    _ = ∫ t in (0:ℝ)..T, (1:ℝ) + (∑ r ∈ R, active (g r)) t := by
      rw [integral_add intervalIntegrable_const all]
      simp_rw [Finset.sum_apply]
      rw [integral_finsetSum each]
    _ ≤ _ := by
      apply integral_mono_on hT (intervalIntegrable_const.add all) hi
      intro t ht
      rw [Finset.sum_apply]
      unfold active
      rw [sum_boole, add_comm]
      exact count t ht.1

end
end RobustWeights.Radial
