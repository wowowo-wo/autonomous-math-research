import Mathlib.MeasureTheory.Measure.Hausdorff

namespace Light
open MeasureTheory MeasureTheory.Measure Metric Set
open scoped ENNReal

variable {X Y : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
  {ι : Type*} [Countable ι] {p : X → Y} {d : ℝ}

theorem piece_mass (hd : 0 ≤ d) {F : Set X} (hi : Isometry (F.domRestrict p))
    (B : Set X) : μH[d] (F ∩ B) = μH[d] (p '' (F ∩ B)) := by
  let T := (Subtype.val : F → X) ⁻¹' B
  have eq : (Subtype.val : F → X) '' T = F ∩ B := by
    ext x
    exact ⟨fun ⟨a,ha,hx⟩ => hx ▸ show a.val ∈ F ∩ B from ⟨a.prop,ha⟩,
      fun h => ⟨⟨x,h.1⟩,h.2,rfl⟩⟩
  rw [← eq, ← image_comp, isometry_subtype_coe.hausdorffMeasure_image (.inl hd) T]
  exact (hi.hausdorffMeasure_image (.inl hd) T).symm

/-- Old pieces are measured in the stage metric. The exceptional set
accounts for all later insertions and the discarded seams. -/
theorem collapse_upper (hd : 0 ≤ d) (hp : LipschitzWith 1 p)
    (F : ι → Set X) (hi : ∀ i, Isometry ((F i).domRestrict p))
    (hmeas : ∀ i, MeasurableSet (p '' F i))
    (dis : Pairwise fun i j => Disjoint (p '' F i) (p '' F j))
    {E : Set X} (cover : ∀ y, y ∈ E ∨ ∃ i, y ∈ F i)
    (x : X) (r : ℝ) :
    μH[d] (ball x r) ≤ μH[d] (ball (p x) r) + μH[d] E := by
  let U := fun i => F i ∩ ball x r
  let V := fun i => (p '' F i) ∩ ball (p x) r
  have sub : ball x r ⊆ (⋃ i, U i) ∪ E := by
    intro y hy
    rcases cover y with h|⟨i,hi⟩
    · exact Or.inr h
    · exact Or.inl (mem_iUnion.mpr ⟨i,hi,hy⟩)
  have one (i) : μH[d] (U i) ≤ μH[d] (V i) := by
    unfold U
    rw [piece_mass hd (hi i)]
    apply measure_mono
    rintro _ ⟨y,⟨hy,hb⟩,rfl⟩
    refine ⟨mem_image_of_mem _ hy, ?_⟩
    exact lt_of_le_of_lt (by simpa using hp.dist_le_mul y x : dist (p y) (p x) ≤ dist y x)
      (mem_ball.mp hb)
  have pair : Pairwise fun i j => Disjoint (V i) (V j) :=
    fun _ _ hij => (dis hij).mono inter_subset_left inter_subset_left
  refine (measure_mono sub).trans ((measure_union_le _ _).trans (add_le_add_left ?_ _))
  calc
    μH[d] (⋃ i, U i) ≤ ∑' i, μH[d] (U i) := measure_iUnion_le _
    _ ≤ ∑' i, μH[d] (V i) := tsum_le_tsum one
    _ = μH[d] (⋃ i, V i) := (measure_iUnion pair
      (fun i => (hmeas i).inter measurableSet_ball)).symm
    _ ≤ μH[d] (ball (p x) r) := measure_mono (iUnion_subset fun _ => inter_subset_right)

/-- A collapse with additive distance loss at most u covers a smaller ball. -/
theorem collapse_lower (hd : 0 ≤ d) (hp : LipschitzWith 1 p)
    (sur : Function.Surjective p) {u : ℝ}
    (near : ∀ a b, dist a b ≤ dist (p a) (p b) + u) (x : X) (r : ℝ) :
    μH[d] (ball (p x) (r-u)) ≤ μH[d] (ball x r) := by
  have sub : ball (p x) (r-u) ⊆ p '' ball x r := by
    intro z hz
    obtain ⟨y,rfl⟩ := sur z
    exact ⟨y,mem_ball.mpr (lt_of_le_of_lt (near y x) (lt_sub_iff_add_lt.mp hz)),rfl⟩
  exact (measure_mono sub).trans (by simpa using hp.hausdorffMeasure_image_le hd (ball x r))

end Light
