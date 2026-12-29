import Recover.Game

/-! # Predicting unknown entries from the answers already obtained -/
namespace Recover
open Finset
open scoped Classical
variable {X : Type} {S T U : Domain X} {P : Goal X} {D : ℕ}

/-- Credit is in units of single queries. A prediction mistake pays for D
queries. A coordinate without a prediction pays for its own measurement. -/
structure Predictor (U : Domain X) (P : Goal X) (D : ℕ) where
  funds : Domain X → Bill X
  nonneg : ∀ {S}, S ⊆ U → ∀ d ∈ S, 0 ≤ funds S d
  mono : ∀ {S T}, S ⊆ U → T ⊆ S → ∀ d ∈ T, funds T d ≤ funds S d
  step : ∀ {S}, S ⊆ U → S.Nonempty → ¬P S →
    (∃ x y, ¬ Known S x y ∧ ∀ d ∈ S, funds (ask S x y d) d + 1 ≤ funds S d) ∨
    ∃ f : Table X, Agree S f ∧ ∀ {T}, T ⊆ S → ∀ d ∈ T,
      ∀ x y, Known T x y → f x y ≠ d x y → funds T d + D ≤ funds S d

def Strong (p : Predictor U P D) (S : Domain X) (f : Table X) : Prop :=
  Agree S f ∧ ∀ {T}, T ⊆ S → ∀ d ∈ T,
    ∀ x y, Known T x y → f x y ≠ d x y → p.funds T d + D ≤ p.funds S d

variable [Fintype X]

noncomputable def err (d : Table X) (x : X) (v : X → ℝ) : ℝ :=
  ∑ y, if v y = d x y then (0:ℝ) else 1

theorem err_nonneg (d : Table X) (x : X) (v : X → ℝ) : 0 ≤ err d x v := by
  apply sum_nonneg
  intro _ _
  split <;> simp

theorem err_le (d : Table X) (x : X) (v : X → ℝ) :
    err d x v ≤ Fintype.card X := by
  refine (sum_le_sum (fun y _ => show (if v y = d x y then (0:ℝ) else 1) ≤ 1 by
    split <;> simp)).trans ?_
  simp

end Recover
