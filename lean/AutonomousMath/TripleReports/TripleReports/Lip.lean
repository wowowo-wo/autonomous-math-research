import TripleReports.Envelope
import TripleReports.FactorsPenalty

namespace TripleReports

/-- Multiplicative form of an L-Lipschitz estimate in log coordinates. -/
def Stable {V : Type} (D : Report V → ArrayOn V) (L : ℝ) : Prop :=
  ∀ ⦃A : ℝ⦄, 1 ≤ A → ∀ ⦃T U⦄, ReportsNear A T U →
    ∀ x y, Near (A ^ L) (D T x y) (D U x y)

/-- One metric-valued rule is stable globally and optimal at radius Q. -/
def OptimalLip {V : Type} (f : Target V) (F : ℝ → ℝ) (Q L : ℝ) : Prop :=
  ∃ D : Report V → ArrayOn V, (∀ T, IsMetric (D T)) ∧ Stable D L ∧
    ∀ T d, IsMetric d → ReportsNear Q (table d) T → ∀ x y, Near (optimum F Q) (f d x y) (D T x y)

end TripleReports
