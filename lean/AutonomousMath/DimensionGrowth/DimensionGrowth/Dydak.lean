import DimensionGrowth.Families
import DimensionGrowth.InfiniteSpace
import DimensionGrowth.Threshold

/-! Cover statements of the two density and finiteness results. -/

namespace DimensionGrowth

open Cardinal

universe u

/-- The full small-density assertion, in terms of disjoint families. -/
theorem small_density_families {X : Type u} [MetricSpace X]
    (κ : Cardinal.{u}) (hk : ℵ₀ ≤ κ) (hp : WeakParacompact X)
    {Z : Set X} (hz : Dense Z) (hZ : #Z < ⨆ n : ℕ, iterPow κ n) :
    ∀ r : ℝ, 0 < r → ∃ D, Families X κ.out r D := by
  intro r hr
  obtain ⟨D,c,h⟩ := density_upper κ hk hp hz hZ r hr
  exact ⟨D,families_iff.mpr ⟨c,h⟩⟩

/-- Exactly which density bounds allow a counterexample? The least one is
the countable supremum of the finite power tower. A counterexample is
already possible at the fixed scale one. -/
theorem density_threshold (κ δ : Cardinal.{u}) (hk : ℵ₀ ≤ κ) :
    (⨆ n : ℕ, iterPow κ n) ≤ δ ↔
      ∃ (X : Type u) (_ : MetricSpace X), WeakParacompact X ∧
        (∃ Z : Set X, Dense Z ∧ #Z ≤ δ) ∧ ¬ ∃ D, Families X κ.out 1 D := by
  constructor
  · intro h
    obtain ⟨X,inst,hx,_,_,hp,_,no⟩ := density_lower κ hk
    refine ⟨X,inst,hp,⟨Set.univ,dense_univ,?_⟩,?_⟩
    · simpa using hx.le.trans h
    · rintro ⟨D,hD⟩
      obtain ⟨c,hc⟩ := families_iff.mp hD
      exact no D c hc
  · rintro ⟨X,inst,hp,⟨Z,hz,size⟩,no⟩
    by_contra! h
    exact no (small_density_families κ hk hp hz (size.trans_lt h) 1 zero_lt_one)

/-- At every positive scale finite multiplicity and a uniform mesh suffice
to contain all balls. At scale one no finite number of separated families
suffices, irrespective of the allowed mesh. -/
theorem finitistic_counterexample :
    (∀ x : Space, ∀ t : ℝ, (Metric.closedBall x t).Finite) ∧
    (∀ t : ℝ, 0 < t → ∃ (I : Type) (C : I → Set Space),
      SparseCover C t (4*t) (2*⌊t⌋₊+1) ∧
      BallCover (enlarge C t) t (4*t + 2*t) (2*⌊t⌋₊+1)) ∧
    (∀ (q : ℕ) (D : ℝ), ¬ Families Space (Fin q) 1 D) := by
  refine ⟨finiteBalls,?_,?_⟩
  · intro t ht
    obtain ⟨I,C,h⟩ := sparse_at_all_scales t ht.le
    exact ⟨I,C,h,enlarge_cover h⟩
  · intro q D h
    obtain ⟨c,hc⟩ := families_iff.mp h
    exact noFiniteColor q D c hc

end DimensionGrowth
