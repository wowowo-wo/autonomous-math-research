import MergeRanks.Metric

/-!
# Recovery by Floyd–Warshall

Each update enforces the triangle inequalities through the new pivot
while preserving those through all previous pivots. The same updates
preserve both bounds relative to any compatible metric.
-/

namespace MergeRanks

variable {V : Type*} {A d : V → V → ℝ}

/-- One simultaneous update with pivot `p`. -/
noncomputable def floydStep (A : V → V → ℝ) (p x y : V) : ℝ :=
  min (A x y) (A x p + A p y)

/-- Use the pivots from left to right, then rescale the resulting distances. -/
noncomputable def recover (A : V → V → ℝ) (L : List V) (x y : V) : ℝ :=
  Real.sqrt 2 * L.foldl floydStep A x y

/-- Each of the two legs through an earlier pivot may have shortened.
If both did, dropping the round trip between pivots only lowers the cost. -/
private theorem keep_triangle (nn : ∀ x y, 0 ≤ A x y) (p z : V)
    (tri : ∀ x y, A x y ≤ A x z + A z y) (x y : V) :
    floydStep A p x y ≤ floydStep A p x z + floydStep A p z y := by
  unfold floydStep
  rw [min_add, add_min, add_min]
  refine le_min (le_min ((min_le_left _ _).trans (tri x y)) ?_) (le_min ?_ ?_)
  · apply (min_le_right _ _).trans
    linarith only [tri x p]
  · apply (min_le_right _ _).trans
    linarith only [tri p y]
  · apply (min_le_right _ _).trans
    linarith only [nn p z, nn z p]

private structure Invariant (d B : V → V → ℝ) (L : List V) : Prop where
  symm : ∀ x y, B x y = B y x
  bounds : ∀ x y, d x y ≤ 2 * B x y ∧ B x y ≤ d x y
  triangle : ∀ z ∈ L, ∀ x y, B x y ≤ B x z + B z y

private theorem invariant (hd : IsMetric d) (sym : ∀ x y, A x y = A y x)
    (bounds : ∀ x y, d x y ≤ 2 * A x y ∧ A x y ≤ d x y) (L : List V) :
    Invariant d (L.foldl floydStep A) L := by
  induction L using List.reverseRecOn with
  | nil => exact ⟨sym, bounds, fun _ h => by simp at h⟩
  | append_singleton L p ih =>
    rw [List.foldl_append]
    let B := L.foldl floydStep A
    change Invariant d (floydStep B p) (L ++ [p])
    have nn (x y) : 0 ≤ B x y := by
      change 0 ≤ L.foldl floydStep A x y
      linarith only [hd.nonneg x y, (ih.bounds x y).1]
    constructor
    · intro x y
      unfold floydStep B
      rw [ih.symm x y, ih.symm x p, ih.symm p y, add_comm]
    · intro x y
      refine ⟨?_, (min_le_left _ _).trans (ih.bounds x y).2⟩
      unfold floydStep
      rw [mul_min_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2), mul_add]
      exact le_min (ih.bounds x y).1
        ((hd.triangle x p y).trans (add_le_add (ih.bounds x p).1 (ih.bounds p y).1))
    · intro z hz x y
      rcases List.mem_append.mp hz with hz | hz
      · exact keep_triangle nn p z (ih.triangle z hz) x y
      obtain rfl := List.mem_singleton.mp hz
      unfold floydStep
      rw [min_eq_left (le_add_of_nonneg_right (nn z z)),
        min_eq_left (le_add_of_nonneg_left (nn z z))]
      exact min_le_right _ _

/-- A pivot list covering the vertex set gives a metric within a factor
of `√2` of every compatible metric, even if pivots occur repeatedly. -/
theorem recover_spec (hd : IsMetric d) (sym : ∀ x y, A x y = A y x)
    (bounds : ∀ x y, d x y ≤ 2 * A x y ∧ A x y ≤ d x y)
    (L : List V) (all : ∀ x, x ∈ L) :
    IsMetric (recover A L) ∧ ∀ x y, d x y ≤ Real.sqrt 2 * recover A L x y ∧
      recover A L x y ≤ Real.sqrt 2 * d x y := by
  have h := invariant hd sym bounds L
  have hp : 0 < Real.sqrt 2 := Real.sqrt_pos_of_pos (by norm_num)
  unfold recover
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro x y
    apply mul_nonneg hp.le
    linarith only [hd.nonneg x y, (h.bounds x y).1]
  · intro x
    have eq : L.foldl floydStep A x x = 0 := by
      linarith only [hd.refl x, (h.bounds x x).1, (h.bounds x x).2]
    rw [eq, mul_zero]
  · intro x y n
    apply mul_pos hp
    linarith only [hd.pos x y n, (h.bounds x y).1]
  · intro x y
    rw [h.symm x y]
  · intro x y z
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (h.triangle y (all y) x z) hp.le
  · intro x y
    rw [← mul_assoc, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    exact ⟨(h.bounds x y).1, mul_le_mul_of_nonneg_left (h.bounds x y).2 hp.le⟩

end MergeRanks
