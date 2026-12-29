import RobustWeights.Blocks
import RobustWeights.CapacityGaps

/-! # Capacity of the single linkage hierarchy

Project the points to their distances from one endpoint of a linked pair.
Each gap between consecutive radii gives a cut. At any threshold below the
length of the gap the two sides belong to different components.
-/

namespace RobustWeights
noncomputable section
open Finset
variable {X : Type*} [Fintype X] {d : X → X → ℝ} {x y : X} {t T : ℝ}

namespace Radial

/-- The projected radii between the two endpoints, with repetitions removed. -/
def radii (d : X → X → ℝ) (x y : X) : Finset ℝ :=
  (univ.image (d x)).filter (· ≤ d x y)

private theorem present {u : X} (h : d x u ≤ d x y) : d x u ∈ radii d x y :=
  mem_filter.mpr ⟨mem_image_of_mem _ (mem_univ u), h⟩

private theorem attained {r : ℝ} (h : r ∈ radii d x y) : ∃ u : X, d x u = r := by
  obtain ⟨u, _, e⟩ := mem_image.mp (mem_filter.mp h).1
  exact ⟨u, e⟩

private theorem radius_nn (m : Metric d) {r : ℝ} (h : r ∈ radii d x y) : 0 ≤ r := by
  obtain ⟨u, rfl⟩ := attained h
  exact m.nn _ _

/-- Any link across a radial cut must pay at least the preceding gap. -/
private theorem crossed (m : Metric d) {u v : X} {r : ℝ} (hr : r ≤ d x y)
    (l : Link d t u v) (hu : d x u < r) (hv : r ≤ d x v) :
    gap (radii d x y) r ≤ t := by
  obtain ⟨a,ha,b,hb,e⟩ := l {z | d x z < r} hu (not_lt.mpr hv)
  change d x a < r at ha
  have lb : r ≤ d x b := le_of_not_gt hb
  have ub := le_before (present (ha.le.trans hr)) ha
  unfold gap
  linarith [m.tri x a b]

private theorem gap_bound (m : Metric d) (nn : 0 ≤ T) (l : Link d T x y)
    (r : ℝ) (hr : r ∈ radii d x y) :
    0 ≤ gap (radii d x y) r ∧ gap (radii d x y) r ≤ T := by
  refine ⟨gap_nn _ (radius_nn m hr), ?_⟩
  by_cases h : 0 < r
  · have b := (mem_filter.mp hr).2
    exact crossed m b l (by rw [m.diag]; exact h) b
  unfold gap
  linarith [before_nn (radii d x y) r]

/-- Choose one representative at radius zero and one at the upper
endpoint of every gap longer than the threshold. -/
private theorem count (m : Metric d) (x y : X) (t : ℝ) (nn : 0 ≤ t) :
    (((radii d x y).filter (fun r => t < gap (radii d x y) r)).card : ℝ) + 1 ≤ mass d t := by
  classical
  let R := radii d x y
  let S := R.filter (fun r => t < gap R r)
  let U := insert 0 S
  have sub : U ⊆ R := by
    intro r hr
    rcases mem_insert.mp hr with rfl | h
    · have a := present (x := x) (y := y) (u := x) (d := d) (by rw [m.diag]; exact m.nn x y)
      rw [m.diag] at a
      exact a
    exact (mem_filter.mp h).1
  have sel : ∀ r : ℝ, ∃ u : X, r ∈ U → d x u = r := by
    intro r
    by_cases h : r ∈ U
    · obtain ⟨u, e⟩ := attained (sub h)
      exact ⟨u, fun _ => e⟩
    exact ⟨x, fun hr => (h hr).elim⟩
  choose pick hp using sel
  have inj : Set.InjOn pick (↑U : Set ℝ) := by
    intro r hr s hs eq
    exact (hp r hr).symm.trans ((congrArg (d x) eq).trans (hp s hs))
  have apart {r s : ℝ} (hr : r ∈ U) (hs : s ∈ U) (lt : r < s) :
      ¬ Link d t (pick r) (pick s) := by
    intro l
    have sp := (radius_nn m (sub hr)).trans_lt lt
    obtain ⟨hsR, big⟩ := mem_filter.mp ((mem_insert.mp hs).resolve_left sp.ne')
    exact big.not_ge (crossed m (mem_filter.mp hsR).2 l
      (by rw [hp r hr]; exact lt) (hp s hs).symm.le)
  have size : ((U.image pick).card : ℝ) ≤ mass d t := by
    apply separated m
    intro a ha b hb ne l
    obtain ⟨r,hr,rfl⟩ := mem_image.mp ha
    obtain ⟨s,hs,rfl⟩ := mem_image.mp hb
    rcases lt_or_gt_of_ne (fun e : r = s => ne (congrArg pick e)) with h | h
    · exact apart hr hs h l
    exact apart hs hr h (l.symm m)
  have h0 : (0 : ℝ) ∉ S := by
    intro h
    have lt := (mem_filter.mp h).2
    unfold gap at lt
    linarith [before_nn R 0]
  rw [card_image_iff.mpr inj, card_insert_of_notMem h0, Nat.cast_add, Nat.cast_one] at size
  exact size

theorem linked (m : Metric d) (nn : 0 ≤ T) (l : Link d T x y) :
    T + d x y ≤ ∫ t in (0:ℝ)..T, mass d t := by
  have bound := sum_gaps (radii d x y) (fun _ h => radius_nn m h) (d x y) (present le_rfl)
  exact (add_le_add_right bound T).trans
    (integrate nn (mass_int m 0 T) _ _ (gap_bound m nn l) (count m x y))

end Radial

/-- Sufficient mass lies below the stopping threshold for the prescribed area. -/
theorem capacity (m : Metric d) {a T : ℝ} (nn : 0 ≤ T) (h : Stop d a T) :
    a ≤ ∫ t in (0:ℝ)..T, mass d t := by
  obtain ⟨x,y,l,b⟩ := h.1
  exact b.trans (Radial.linked m nn l)

end
end RobustWeights
