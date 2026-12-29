import CompletionSets.PatternLine
import CompletionSets.PatternUniformDistance
import CompletionSets.Infinite
import CompletionSets.Correspondence
import CompletionSets.Projection
import CompletionSets.CenterExamples

/-! # Exact tests for weights and observation patterns -/

namespace CompletionSets
noncomputable section
open scoped Classical
variable {X : Type*}

theorem weights {w : Table X} (nn : ∀ x y, 0 ≤ w x y)
    (sym : ∀ x y, w x y = w y x) (pos : ∀ x y, x ≠ y → 0 < w x y) :
    EndpointTest w ↔ Star w ∧ UniformAway w :=
  ⟨fun h => ⟨star_of_endpoint nn sym h,uniform_of_endpoint nn sym pos h⟩,
    fun h => endpoint_of_star (fun _ => nn _ _) h.1 (.inr h.2)⟩

theorem weights_finite [Finite X] {w : Table X} (nn : ∀ x y, 0 ≤ w x y)
    (sym : ∀ x y, w x y = w y x) : EndpointTest w ↔ Star w :=
  ⟨star_of_endpoint nn sym,fun h => endpoint_of_star (fun _ => nn _ _) h (.inl inferInstance)⟩

namespace Pattern
variable {P : Spec X} {r : ℝ}

theorem budget [Finite X] : Works P ↔ Criterion P := ⟨necessary,sufficient⟩

theorem uniform (hr : 0 ≤ r) (b : Constant P r) :
    Works P ↔ ∀ a ∈ pathSums P, a ≤ r := by
  rw [←criterion_uniform hr b]
  exact ⟨necessary,fun h => sufficient_uniform h hr b⟩

theorem condition_number [Finite X] (hr : 0 ≤ r) (b : Constant P r) :
    Works P ↔ maxPath P ≤ r := budget.trans (criterion_maxPath hr b)

end Pattern

end
end CompletionSets
