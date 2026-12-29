import ComponentCosts.Corner
import ComponentCosts.LocalDichotomy
import ComponentCosts.CommonRate

/-! Comparing the cost per copy at two coefficient fields and widths.
Multiplying by the two positive denominators avoids division. -/
namespace ComponentCosts.Observations

open Module Slots Systems
open scoped Classical

variable {μ ρ : ℝ} {S : Set ℝ} {K L : Type} [Field K] [Field L] {d e : ℕ}

/-- Rational thresholds turn transfer of solvability into a cost comparison,
without restrictions on the underlying metric or observations. -/
theorem compare_of_transfer (hμ : 1 ≤ μ) (he : 0 < e)
    (tr : Transfers L e K d) (P : Input 1) :
    e * P.cost hμ K d ≤ d * P.cost hμ L e := by
  obtain ⟨α,β,_,_,p,q,h⟩ := rational_budget P hμ (P.cost hμ L e) e he
  rw [mul_comm d, h K d]
  apply tr α β p q
  exact (h L e).mp (mul_comm _ _).le

/-- In the presence of an allowed triple, testing even intersection-closed
ultrametric examples forces transfer of every finite matrix system. -/
theorem comparison_iff (hμ : 1 ≤ μ) (hρ : 1 ≤ ρ)
    (bad : LocalObstruction S (μ*μ) ρ) (hd : 0 < d) (he : 0 < e) :
    (∀ P : Input 1, P.onScales S → P.resolved ρ → P.strongTriangle → P.closedRanges →
      e * P.cost hμ K d ≤ d * P.cost hμ L e) ↔ Transfers L e K d := by
  refine ⟨?_,fun tr P _ _ _ _ => compare_of_transfer hμ he tr P⟩
  intro all α β _ _ p q sol
  obtain ⟨P,n,hP,res,tri,closed,_,cost⟩ := local_matrix_cost hμ hρ bad p q
  have le := all P hP res tri closed
  change ∃ v : α → End L (Fin e → L), ∀ i, (p i).eval v = (q i).eval v at sol
  by_contra fail
  change ¬ ∃ v : α → End K (Fin d → K), ∀ i, (p i).eval v = (q i).eval v at fail
  rw [cost K d hd, cost L e he, ite_eq_right fail, ite_eq_left sol,
    Nat.add_zero, mul_add, mul_one, show e * (n*d) = d * (n*e) by ac_rfl] at le
  simp only [Nat.add_zero] at le
  omega

private theorem different_widths (hμ : 1 ≤ μ) (hρ : 1 ≤ ρ)
    (bad : LocalObstruction S (μ*μ) ρ) :
    ∃ (P : Input 1) (n : ℕ), P.onScales S ∧ P.resolved ρ ∧ P.strongTriangle ∧ P.closedRanges ∧
      ∀ (F : Type) [Field F] (b : ℕ), 0 < b → P.cost hμ F b = n*b + 1 := by
  obtain ⟨P,n,hP,res,tri,closed,_,cost⟩ := local_matrix_cost hμ hρ bad
    (fun _ : Unit => Expr.const (α := Unit) 1) (fun _ => Expr.const 0)
  refine ⟨P,n,hP,res,tri,closed,?_⟩
  intro F _ b hb
  let : NeZero b := ⟨hb.ne'⟩
  rw [cost F b hb]
  simp [Expr.eval]

/-- The equality test separates the width and the scalar field theory. -/
theorem equality_iff (hμ : 1 ≤ μ) (hρ : 1 ≤ ρ)
    (bad : LocalObstruction S (μ*μ) ρ) (hd : 0 < d) (he : 0 < e) :
    (∀ P : Input 1, P.onScales S → P.resolved ρ → P.strongTriangle → P.closedRanges →
      e * P.cost hμ K d = d * P.cost hμ L e) ↔
      d = e ∧ ScalarTransfer L K ∧ ScalarTransfer K L := by
  constructor
  · intro all
    obtain ⟨P,n,hP,res,tri,closed,cost⟩ := different_widths hμ hρ bad
    have eq := all P hP res tri closed
    rw [cost K d hd, cost L e he, mul_add, mul_add, mul_one, mul_one,
      show e * (n*d) = d * (n*e) by ac_rfl] at eq
    have de : d = e := (Nat.add_left_cancel eq).symm
    subst e
    refine ⟨rfl,(transfer_iff_scalar hd).mp ?_,(transfer_iff_scalar hd).mp ?_⟩
    · exact (comparison_iff hμ hρ bad hd hd).mp fun Q a b c t => (all Q a b c t).le
    · exact (comparison_iff hμ hρ bad hd hd).mp fun Q a b c t => (all Q a b c t).ge
  · rintro ⟨rfl,lk,kl⟩ P _ _ _ _
    exact le_antisymm (compare_of_transfer hμ hd (transfer_matrices lk d) P)
      (compare_of_transfer hμ hd (transfer_matrices kl d) P)

end ComponentCosts.Observations
