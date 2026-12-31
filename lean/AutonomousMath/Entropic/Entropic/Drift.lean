import Entropic.Bound
import Entropic.EdgeSource
import Entropic.Space

namespace Entropic
open Real Finset
noncomputable section

theorem directed_constants (q : ℝ) (hq : 2 ≤ q) :
    ∃ C D : ℝ, 0 < C ∧ 0 ≤ D ∧
      ∀ (X : Type) [Fintype X] (G : Regular X), G.q = q →
      ∀ (δ : ℝ), 0 ≤ δ → Rayleigh G.kernel (tree q + δ) →
      ∀ (E : Finset (X × X)), E.Nonempty → (∀ p ∈ E, p.2 ∈ G.N p.1) →
      ∀ j s : ℕ, j ≤ s → E.card*q^j ≤ Fintype.card X →
      (Fintype.card X : ℝ) ≤ E.card*q^(j+1) →
      log G.space.card - entropy (G.directed E s) ≤ D + C*j*δ := by
  obtain ⟨C,D,hC,hD,h⟩ := constants q hq
  refine ⟨2*C,log (2*(q+1))+2*(D+log q+1),by positivity,?_,?_⟩
  · have h1 := log_nonneg (show 1 ≤ 2*(q+1) by linarith)
    have h2 := log_nonneg (show 1 ≤ q by linarith)
    linarith
  intro X _ G hG δ hδ hR E he hv j s js lo hi
  have hd : (G.d : ℝ) = q+1 := by unfold Regular.q at hG; linarith
  rw [G.space_card,Nat.cast_mul]
  apply le_trans (G.edge_source E he hv j s js (by rwa [hG]) (D+C*j*δ) ?_)
  · rw [hG,hd]; exact le_of_eq (by ring)
  intro α hα hm hk
  rw [hG]
  exact h X G hG δ hδ hR α E.card (by exact_mod_cast card_pos.mpr he)
    hα (by exact_mod_cast hk) hm j lo

end
end Entropic
