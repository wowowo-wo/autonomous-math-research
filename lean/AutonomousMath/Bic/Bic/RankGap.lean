import Bic.TwoPairs
import Bic.Barrier
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Tactic.FieldSimp

/-! # Turning comparisons against fixed points into an estimate along the diagonal -/
noncomputable section
open Set
namespace Bic.Rank

variable {X : Type*} [PseudoMetricSpace X] {L δ : ℝ}

structure TestPath (a : ℝ → X) (L : ℝ) : Prop where
  speed : ∀ s ∈ Icc (0:ℝ) L, ∀ t ∈ Icc (0:ℝ) L, dist (a s) (a t) ≤ |s - t|
  mid : ∀ u r : ℝ, 0 ≤ u-r → u+r ≤ L → 0 < r →
    ∀ z, 2 * dist (a u) z ≤ dist (a (u-r)) z + dist (a (u+r)) z

def chord (F : ℝ → ℝ) (L t : ℝ) := F 0 + t * ((F L - F 0) / L)
def gap (a b : ℝ → X) (L t : ℝ) :=
  (dist (a t) (b t) - chord (fun s => dist (a s) (b s)) L t) / 2

variable {a b : ℝ → X}

theorem TestPath.cont (ha : TestPath a L) : ContinuousOn a (Icc 0 L) := by
  apply LipschitzOnWith.continuousOn (K := 1)
  apply LipschitzOnWith.of_dist_le_mul
  intro s hs t ht
  simpa [Real.dist_eq] using ha.speed s hs t ht

end Bic.Rank
