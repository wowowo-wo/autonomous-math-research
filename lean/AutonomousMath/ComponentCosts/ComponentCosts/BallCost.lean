import ComponentCosts.BallUpper
import ComponentCosts.BallLower

namespace ComponentCosts.Observations

theorem ball_cost {μ : ℝ} (P : Input 1) (hμ : 1 ≤ μ) (K : Type) [Field K] (d : ℕ)
    (full : ∃ i, P.R i = Set.univ) (tri : P.strongTriangle)
    (balls : letI := P.metric; ∀ i, ∃ c r, P.R i = Metric.closedBall c r) :
    P.cost hμ K d = (P.m - 1)*d := by
  let := P.metric
  let := P.fin
  let e := P.loc.trans (Equiv.prodUnique P.X (Fin 1))
  let := Fintype.ofEquiv (Fin P.m) e
  have card : Fintype.card P.X = P.m := by
    rw [← Fintype.card_congr e, Fintype.card_fin]
  have : Nonempty P.X := (P.nonempty full.choose).to_subtype.map Subtype.val
  have tree := ball_tree P.R tri balls full
  rw [card] at tree
  exact le_antisymm (tree_upper P hμ K d tree) (full_lower P hμ K d full)

end ComponentCosts.Observations
