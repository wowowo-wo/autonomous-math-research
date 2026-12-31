import Light.NetTwin
import Mathlib.Topology.MetricSpace.HausdorffDimension

namespace Light.Twin
open Set UniformSpace Filter MeasureTheory MeasureTheory.Measure Metric
open scoped ENNReal NNReal

variable (p : Plan)

/-- A single sequence of stage covers bounds every Hausdorff measure.
The factor eight is the diameter of a ball of radius four mesh units. -/
theorem stage_measure [MeasurableSpace (Completion (X p))] [BorelSpace (Completion (X p))]
    (s : ℝ) (hs : 0 ≤ s) :
    μH[s] (univ : Set (Completion (X p))) ≤
      liminf (fun j => ((2 * (edges p j).ncard : ℕ) : ℝ≥0∞) *
        ENNReal.ofReal (8 * d p j) ^ s) atTop := by
  choose S hf hc h using stage_cover p
  let : ∀ j, Fintype (S j) := fun j => (hf j).fintype
  let t (j : ℕ) (i : S j) := closedBall i.val (4 * d p j)
  have hr : Tendsto (fun j => ENNReal.ofReal (8 * d p j)) atTop (nhds 0) := by
    simpa using ENNReal.tendsto_ofReal ((decay p).const_mul 8)
  have hd (j : ℕ) (i : S j) : ediam (t j i) ≤ ENNReal.ofReal (8 * d p j) := by
    refine ediam_le_of_forall_dist_le ?_
    intro x hx y hy
    have hx' : dist x i.val ≤ 4 * d p j := hx
    have hy' : dist y i.val ≤ 4 * d p j := hy
    linarith [dist_triangle_right x y i.val]
  have ht (j : ℕ) : univ ⊆ ⋃ i, t j i := by
    intro z _
    obtain ⟨y,hy,hy'⟩ := h j z
    exact mem_iUnion.mpr ⟨⟨y,hy⟩,hy'⟩
  refine (hausdorffMeasure_le_liminf_sum s univ _ hr t (Eventually.of_forall hd)
    (Eventually.of_forall ht)).trans (liminf_le_liminf (Eventually.of_forall ?_))
  intro j
  calc
    _ ≤ ∑ _i : S j, ENNReal.ofReal (8 * d p j) ^ s :=
      Finset.sum_le_sum (fun i _ => ENNReal.rpow_le_rpow (hd j i) hs)
    _ = ((S j).ncard : ℝ≥0∞) * ENNReal.ofReal (8 * d p j) ^ s := by
      rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,← Nat.card_eq_fintype_card,
        Nat.card_coe_set_eq]
    _ ≤ _ := mul_le_mul_left (Nat.cast_le.mpr (hc j)) _

theorem stage_dim_le_one (h : ∀ s : ℝ, 1 < s →
    liminf (fun j => ((2 * (edges p j).ncard : ℕ) : ℝ≥0∞) *
      ENNReal.ofReal (8 * d p j) ^ s) atTop ≠ ⊤) :
    dimH (univ : Set (Completion (X p))) ≤ 1 := by
  let : MeasurableSpace (Completion (X p)) := borel (Completion (X p))
  have : BorelSpace (Completion (X p)) := ⟨rfl⟩
  apply dimH_le
  intro s hs
  by_contra! hh
  have h' : (1:ℝ) < s := by exact_mod_cast hh
  exact h s h' (top_unique (hs ▸ stage_measure p s s.coe_nonneg))

theorem one_le_dim (geo : Geodesic (Completion (X p))) :
    1 ≤ dimH (univ : Set (Completion (X p))) := by
  let a : X p := ⟨src,(base p).live.1⟩
  let b : X p := ⟨dst,(base p).live.2⟩
  let x : Completion (X p) := a
  let y : Completion (X p) := b
  have hp : 0 < dist x y := by
    change 0 < dist (a : Completion (X p)) (b : Completion (X p))
    rw [Completion.dist_eq]
    apply lt_of_lt_of_le _ (coord a b 0)
    simp [a,b,src,dst,Real.dist_eq]
  have hI : Icc 0 (dist x y) ⊆ range (dist x) := by
    intro t ht
    obtain ⟨z,hz,_⟩ := geo.interpolates x y t ht.1 ht.2
    exact ⟨z,hz⟩
  have he : dimH (Icc 0 (dist x y)) = 1 := by
    rw [Real.dimH_of_nonempty_interior (by rw [interior_Icc];exact nonempty_Ioo.mpr hp)]
    simp
  rw [← he]
  exact (dimH_mono hI).trans (LipschitzWith.dist_right x).dimH_range_le

end Light.Twin
