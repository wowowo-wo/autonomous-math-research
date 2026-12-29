import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Tactic.Linarith

/-! # Compatible balls and the three pairings of four points -/

namespace FourBalls
noncomputable section

/-- Every compatible triple of balls has a point within the stated error. -/
def Triple (X : Type*) [PseudoMetricSpace X] (h : ℝ) : Prop :=
  ∀ (a b c : X) (p q r : ℝ), 0 ≤ p → 0 ≤ q → 0 ≤ r →
    dist a b ≤ p + q → dist a c ≤ p + r → dist b c ≤ q + r →
    ∃ x, dist x a ≤ p + h ∧ dist x b ≤ q + h ∧ dist x c ≤ r + h

variable {X : Type*} [PseudoMetricSpace X]

structure Compatible (a b c d : X) (p q r s : ℝ) : Prop where
  p0 : 0 ≤ p
  q0 : 0 ≤ q
  r0 : 0 ≤ r
  s0 : 0 ≤ s
  ab : dist a b ≤ p + q
  ac : dist a c ≤ p + r
  ad : dist a d ≤ p + s
  bc : dist b c ≤ q + r
  bd : dist b d ≤ q + s
  cd : dist c d ≤ r + s

structure Meets (a b c d : X) (p q r s : ℝ) (x : X) (h : ℝ) : Prop where
  xa : dist x a ≤ p + h
  xb : dist x b ≤ q + h
  xc : dist x c ≤ r + h
  xd : dist x d ≤ s + h

def sumDist (a b c d x : X) : ℝ :=
  dist x a + dist x b + dist x c + dist x d

def pairing (a b c d : X) : ℝ :=
  max (dist a b + dist c d) (max (dist a c + dist b d) (dist a d + dist b c))

end
end FourBalls
