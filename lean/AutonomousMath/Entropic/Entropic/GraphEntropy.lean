import Entropic.Adjacency
import Entropic.Bound
import Entropic.Variational

namespace Entropic
open Finset Real Classical
noncomputable section

/-- Theorem 1.2, with a one-sided adjacency eigenvalue assumption. -/
theorem graph_entropy (d : ℕ) (hd : 3 ≤ d) :
    let q := (d : ℝ) - 1
    ∃ C : ℝ, 0 < C ∧
      ∀ (X : Type) [Fintype X] [Nonempty X] (G : SimpleGraph X) [DecidableRel G.Adj]
        (hG : G.IsRegularOfDegree d),
      ∀ δ : ℝ, 0 ≤ δ → AdjacencyBound G d (fun μ => μ ≤ tree q + δ) →
      ∀ (α : X → ℝ) (k : ℝ), 1 ≤ k → Law α →
        ((univ.filter fun x => α x ≠ 0).card : ℝ) ≤ k →
        (∀ x, α x ≤ d/k) → ∀ j : ℕ, k*q^j ≤ Fintype.card X →
        log k + j*log q - C*(1 + j*δ) ≤ entropy ((ofGraph G hd hG).K α j) := by
  let q := (d : ℝ) - 1
  have hq : 2 ≤ q := by unfold q; linarith [show (3 : ℝ) ≤ d by exact_mod_cast hd]
  obtain ⟨C, D, hC, hD, h⟩ := constants q hq
  refine ⟨C + D, by positivity, ?_⟩
  intro X _ _ G _ hG δ hδ hb α k hk ha hs hm j hj
  have hu : Upper (ofGraph G hd hG).kernel (tree q + δ) :=
    Kernel.upper_of_eigenvalues (graph_bound G hd hG hb)
  have hp : 0 < q := by linarith
  apply le_trans _ (h X (ofGraph G hd hG) rfl δ hδ
    (hu.rayleigh (by unfold tree; positivity)) α k hk ha hs hm j hj)
  apply sub_le_sub_left
  nlinarith only [hC, show 0 ≤ D * j * δ by positivity]

end
end Entropic
