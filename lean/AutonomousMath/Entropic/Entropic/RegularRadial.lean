import Entropic.Radial
import Entropic.RegularBounds

namespace Entropic.Regular
open Finset Real

theorem occupation {X : Type} [Fintype X] (G : Regular X) (α : X → ℝ) (k : ℝ)
    (hk : 1 ≤ k) (ha : Law α) (hs : ((univ.filter fun x => α x ≠ 0).card : ℝ) ≤ k)
    (j : ℕ) :
    ∃ V, Flow G.kernel α (G.K α j) V ∧
      |mass (V + G.K α j) - j*(2*(G.q+1)/(G.q-1))| ≤ 20 ∧
      (mass (sqrt ∘ (V + G.K α j)))^2 ≤ 10000*k*G.q^j :=
  radial G.kernel G.q k G.q_two hk (G.K α) (G.law α ha)
    (G.first α) (G.step α) (G.size α k hk hs) j

end Entropic.Regular
