import R013Strict
import R013Asymptotic
namespace P14
open Filter Topology
theorem main :
    (∀ n : ℕ, 0 < n →
      (∃ M A : Finset Pt, M.card = n ∧ (∀ p, p ∈ A ↔ four M p) ∧ A.card = optimal n) ∧
      (∀ M A : Finset Pt, M.card = n → (∀ p ∈ A, four M p) → A.card ≤ optimal n) ∧
      2 * optimal n < 3 * n) ∧
    (IsLUB ratios (3/2) ∧ ¬ ∃ a, IsGreatest ratios a) ∧
    Tendsto (fun n : ℕ => (optimal n : ℝ) / n) atTop (𝓝 (3/2)) :=
  ⟨fun n hn => ⟨optimal_attained strictAll n hn, optimal_least strictAll n hn,
    optimal_lt strictAll n hn⟩, ⟨ratio_sup strictAll, ratio_no_max strictAll⟩, optimal_limit strictAll⟩
#print axioms main
end P14
