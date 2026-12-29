import FourBalls.Grid
import FourBalls.Extract
import FourBalls.Threshold

/-! # Cubic grids of any prescribed side length -/

namespace FourBalls
open scoped ENNReal
variable {X : Type*} [PseudoMetricSpace X] {s h : ℝ}

/-- The four terminals depend on the side length but can be kept fixed
for every choice of mesh. -/
theorem large_grids (fin : D₃ X ≠ ⊤) (inf : D₄ X = ⊤)
    (hh : (D₃ X).toReal < h) (hs : 0 ≤ s) :
    ∃ a b c d : X,
      Compatible a b c d (s + 2*h) (s + 2*h) (s + 2*h) (s + 2*h) ∧
      (∀ y, 6 * s - 16 * h ≤ sumDist a b c d y) ∧
      ∀ q : ℕ, 0 < q → ∃ f : ℕ → ℕ → ℕ → X,
        (∀ i j k : ℕ, i ≤ q → j ≤ q → k ≤ q →
          Grid.Labels a b c d s (i*(s/q)) (j*(s/q)) (k*(s/q)) (f i j k) (100*(q:ℝ)^2*h)) ∧
        ∀ i j k u v w : ℕ, i ≤ q → j ≤ q → k ≤ q → u ≤ q → v ≤ q → w ≤ q →
          |dist (f i j k) (f u v w) - Grid.length (s/q) i j k u v w| ≤ 200*(q:ℝ)^2*h := by
  have hp : 0 < h := ENNReal.toReal_nonneg.trans_lt hh
  have tri := triples fin hh
  have wide : ∃ a b c d : X, 2*s + 6*h ≤ total a b c d - pairing a b c d := by
    by_contra! bounded
    have four : Four X (s/2 + 6*h) := by
      intro a b c d p q r t balls
      apply better
      refine (median_upper tri hp.le balls).trans_lt ?_
      rw [← lt_sub_iff_add_lt, max_lt_iff]
      exact ⟨by linarith, by linarith [bounded a b c d, balls.pairing_le]⟩
    have upper : D₄ X ≤ ENNReal.ofReal (s/2 + 6*h) := threshold_le (by linarith) four
    exact ENNReal.ofReal_ne_top (top_unique (inf ▸ upper))
  obtain ⟨a,b,c,d,room⟩ := wide
  obtain ⟨x,near⟩ := near_total a b c d hp
  obtain ⟨A,B,C,D,corners,lower⟩ := extract tri hp.le (total_le a b c d) near.le hs room
  exact ⟨A,B,C,D,corners,lower,grid tri hp.le hs corners lower⟩

end FourBalls
