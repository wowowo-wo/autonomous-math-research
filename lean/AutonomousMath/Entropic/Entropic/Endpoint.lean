import Entropic.Spectral
import Entropic.RegularRadial
import Entropic.Support

namespace Entropic
open Real Finset
noncomputable section
variable {X : Type} [Fintype X]

def tree (q : ℝ) := 2*√q/(q+1)
def drift (q : ℝ) := (q-1)/(2*(q+1))

theorem Regular.endpoint (G : Regular X) (α : X → ℝ) (k : ℝ)
    (hk : 1 ≤ k) (ha : Law α) (hs : ((univ.filter fun x => α x ≠ 0).card : ℝ) ≤ k)
    (hm : ∀ x, α x ≤ G.d/k) (j : ℕ) (hj : k*G.q^j ≤ Fintype.card X)
    (A κ : ℝ) (hA : 0 ≤ A) (hk' : 0 < κ) (hlt : A < κ) (sup : Supports A κ)
    (ρ : ℝ) (hρ : 0 ≤ ρ) (hr : Rayleigh G.kernel ρ) :
    log k + (A-κ*ρ)*(j*(2*(G.q+1)/(G.q-1))) - error A κ G.d ≤
      entropy (G.K α j) := by
  have hp : 0 < k := by linarith
  have hq := G.q_two
  by_cases e : A ≤ κ*ρ
  · have hz : 0 ≤ (j:ℝ)*(2*(G.q+1)/(G.q-1)) :=
      mul_nonneg (Nat.cast_nonneg _) (div_nonneg (by linarith) (by linarith))
    linarith only [mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr e) hz,
      error_ge hA hk' hlt G.dp.le,(G.law α ha j).basic k G.d hp (G.maximum α k hk hm j)]
  have hg : 0 < 1-A/κ := sub_pos.mpr ((div_lt_one hk').mpr hlt)
  have hr' : ρ ≤ 1-(1-A/κ) := by
    rw [sub_sub_cancel]
    apply (le_div_iff₀ hk').mpr
    rw [mul_comm]
    exact (lt_of_not_ge e).le
  obtain ⟨V,h,ht,hroot⟩ := G.occupation α k hk ha hs j
  have hu := h.initial ρ _ hr hr' hg k G.d hp hm (h.radius G.q k hq hk j hj ht)
  have hc := lt_of_lt_of_le (show 0 < k*G.q^j from mul_pos hp (pow_pos G.qp _)) hj
  have hv := h.spectral A κ hA hk'.le sup ρ hr (by linarith only [hroot,hj]) hc
  have hw := mul_le_mul_of_nonneg_left (abs_le.mp ht).1 (by linarith : 0 ≤ A-κ*ρ)
  unfold error
  dsimp only
  linarith only [hu,hv,hw,mul_nonneg hk'.le hρ]

end
end Entropic
