import Entropic.Endpoint

namespace Entropic
open Real Finset
noncomputable section

theorem constants (q : ℝ) (hq : 2 ≤ q) :
    ∃ C D : ℝ, 0 < C ∧ 0 ≤ D ∧
      ∀ (X : Type) [Fintype X] (G : Regular X), G.q = q →
      ∀ (δ : ℝ), 0 ≤ δ → Rayleigh G.kernel (tree q + δ) →
      ∀ (α : X → ℝ) (k : ℝ), 1 ≤ k → Law α →
      ((univ.filter fun x => α x ≠ 0).card : ℝ) ≤ k →
      (∀ x, α x ≤ G.d/k) → ∀ j : ℕ, k*q^j ≤ Fintype.card X →
      log k + j*log q - (D + C*j*δ) ≤ entropy (G.K α j) := by
  obtain ⟨κ,hκ,ht⟩ := support q hq
  let A := drift q*log q+κ*tree q
  have hl : A < κ := ht.1
  have hs : Supports A κ := ht.2
  have hp : 0 < q := by linarith
  have hr : 0 < tree q := by unfold tree; positivity
  have hv : 0 < drift q := div_pos (by linarith) (by linarith)
  have ha : 0 ≤ A := by
    unfold A
    exact add_nonneg (mul_nonneg hv.le (log_nonneg (by linarith))) (mul_nonneg hκ.le hr.le)
  refine ⟨κ/drift q,error A κ (q+1),div_pos hκ hv,?_,?_⟩
  · exact le_trans (by linarith : (0:ℝ) ≤ q+1)
      (error_ge ha hκ hl (by linarith))
  intro X _ G hG δ hδ hR α k hk hα hsize hm j hj
  have h := G.endpoint α k hk hα hsize hm j (by rwa [hG]) A κ ha hκ hl hs
    (tree q + δ) (by linarith) hR
  have hd : (G.d : ℝ) = q+1 := by unfold Regular.q at hG; linarith
  rw [hG,hd] at h
  apply le_trans _ h
  apply le_of_eq
  unfold A drift
  have e : q-1 ≠ 0 := by linarith
  have f : q+1 ≠ 0 := by linarith
  field_simp
  ring

end
end Entropic
