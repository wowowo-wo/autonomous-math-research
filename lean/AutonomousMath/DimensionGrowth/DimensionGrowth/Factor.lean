import DimensionGrowth.Threshold
import DimensionGrowth.Dydak

/-! Two universal conversion rules have the same least scale factor.
For necessity it suffices to test spaces with finite balls. -/

namespace DimensionGrowth

/-- A cover which contains all closed balls of radius a*r admits an
N-coloring with the same mesh at scale r precisely above this threshold. -/
theorem factor_iff (N : ℕ) (hN : 1 ≤ N) (a : ℝ) (ha : 0 < a) :
    (↑((N+1)/2 : ℕ) : ℝ) ≤ a ↔
    ∀ (X I : Type) [MetricSpace X] (r D : ℝ) (C : I → Set X), 0 < r →
      BallCover C (a*r) D N → ∃ c : X → Fin N, BoundedColoring r D c := by
  constructor
  · intro le X I inst r D C hr h
    apply sharp_upper (C := C) hr
    refine ⟨?_, h.2⟩
    intro x
    obtain ⟨i,hi⟩ := h.1 x
    exact ⟨i, (Metric.closedBall_subset_closedBall (mul_le_mul_of_nonneg_right le hr.le)).trans hi⟩
  · intro convert
    by_contra! lt
    obtain ⟨I,C,h⟩ := sharp_lower.2.1 N hN a ha lt
    have cover := enlarge_cover h
    rw [← mul_one a] at cover
    obtain ⟨c,hc⟩ := convert Space I 1 _ _ zero_lt_one cover
    exact noFiniteColor N _ c hc

/-- Even allowing a new mesh and an arbitrary finite palette for every
input, and requiring local bounds on the number of sets hit by a ball,
the least universal scale factor is unchanged. -/
theorem finite_ball_factor_iff (N : ℕ) (hN : 1 ≤ N) (a : ℝ) (ha : 0 < a) :
    (↑((N+1)/2 : ℕ) : ℝ) ≤ a ↔
    ∀ (X I : Type) [MetricSpace X], (∀ x : X, ∀ t : ℝ, (Metric.closedBall x t).Finite) →
      ∀ (r D : ℝ) (C : I → Set X), 0 < r → SparseCover C (a*r) D N →
        ∃ (q : ℕ) (B : ℝ), Families X (Fin q) r B := by
  constructor
  · intro le X I inst _ r D C hr h
    obtain ⟨c,hc⟩ := (factor_iff N hN a ha).mp le X I r _ _ hr (enlarge_cover h)
    exact ⟨N,_,families_iff.mpr ⟨c,hc⟩⟩
  · intro convert
    by_contra! lt
    obtain ⟨I,C,h⟩ := sharp_lower.2.1 N hN a ha lt
    obtain ⟨q,B,hq⟩ := convert Space I finiteBalls 1 (4*a) C zero_lt_one (by rw [mul_one]; exact h)
    exact finitistic_counterexample.2.2 q B hq

/-- The same locally finite metric space has both cover functions
equal to twice the integer part of the scale. Its coloring function
is zero below one and infinite from one on. -/
theorem exact_growth (t : ℝ) (ht : 0 < t) :
    IsLeast {n : ℕ | ∃ (I : Type) (C : I → Set Space) (D : ℝ),
      BallCover C t D (n+1)} (2*⌊t⌋₊) ∧
    IsLeast {n : ℕ | ∃ (I : Type) (C : I → Set Space) (D : ℝ),
      SparseCover C t D (n+1)} (2*⌊t⌋₊) ∧
    (t < 1 → ∃ c : Space → Fin 1, BoundedColoring t 0 c) ∧
    (1 ≤ t → ∀ (q : ℕ) (D : ℝ) (c : Space → Fin q), ¬ BoundedColoring t D c) := by
  obtain ⟨I,C,s⟩ := sparse_at_all_scales t ht.le
  have lower {n : ℕ} {J : Type} {A : J → Set Space} {D : ℝ}
      (h : BallCover A t D (n+1)) : 2*⌊t⌋₊ ≤ n := by
    by_contra! bad
    have le : (↑((n+1+1)/2 : ℕ) : ℝ) * 1 ≤ t := by
      rw [mul_one]
      exact (Nat.cast_le.mpr (show (n+1+1)/2 ≤ ⌊t⌋₊ by omega)).trans (Nat.floor_le ht.le)
    have small : BallCover A ((↑((n+1+1)/2 : ℕ) : ℝ) * 1) D (n+1) := by
      refine ⟨?_,h.2⟩
      intro x
      obtain ⟨i,hi⟩ := h.1 x
      exact ⟨i,(Metric.closedBall_subset_closedBall le).trans hi⟩
    obtain ⟨c,hc⟩ := sharp_upper zero_lt_one small
    exact noFiniteColor _ D c hc
  refine ⟨⟨⟨I,_,_,enlarge_cover s⟩,?_⟩,⟨⟨I,C,_,s⟩,?_⟩,?_,?_⟩
  · rintro n ⟨J,A,D,h⟩
    exact lower h
  · rintro n ⟨J,A,D,h⟩
    exact lower (enlarge_cover h)
  · intro lt
    refine ⟨fun _ => 0,?_⟩
    intro x y p
    have eq : x = y := by
      induction p with
      | refl => rfl
      | tail _ edge ih => exact ih.trans (integer_separation _ _ (edge.1.trans_lt lt))
    rw [eq,dist_self]
  · intro le q D c h
    apply noFiniteColor q D c
    intro x y p
    apply h
    induction p with
    | refl => exact .refl
    | tail _ edge ih => exact .tail ih ⟨edge.1.trans le,edge.2⟩

end DimensionGrowth
