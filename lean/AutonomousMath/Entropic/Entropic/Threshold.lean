import Entropic.Drift
import Entropic.Mix
import Entropic.Variational
import Entropic.Lower

namespace Entropic
open Real Finset
noncomputable section

theorem threshold (q γ B ε : ℝ) (hq : 2 ≤ q) (hγ : 0 < γ) (hu : γ ≤ 1)
    (hB : 0 ≤ B) (he : 0 < ε) :
    ∃ b : ℕ, ∀ (X : Type) [Fintype X] (G : Regular X), G.q = q →
    ∀ (δ : ℝ), 0 ≤ δ → Upper G.kernel (tree q + δ) →
    (∀ a : X → ℝ, mass a = 0 →
      ip (G.kernel.act a) (G.kernel.act a) ≤ (1-γ)*ip a a) →
    ∀ (E : Finset (X × X)), E.Nonempty → (∀ p ∈ E, p.2 ∈ G.N p.1) →
    ∀ j : ℕ, j*δ ≤ B → E.card*q^j ≤ Fintype.card X →
    (Fintype.card X : ℝ) ≤ E.card*q^(j+1) →
    (∀ t : ℕ, 1 - E.card*q^t / (G.space.card:ℝ) ≤ G.tv (G.directed E t)) ∧
    (∀ t : ℕ, j+b ≤ t → G.tv (G.directed E t) ≤ ε) := by
  obtain ⟨C,D,hC,hD,h⟩ := directed_constants q hq
  let M := 2*(D+C*B+1)/ε
  have hm : 0 < M := by unfold M; positivity
  have hs : √(1-γ/8) < 1 := by
    rw [sqrt_lt' (by norm_num : (0:ℝ) < 1)]
    linarith
  obtain ⟨b,hb⟩ := exists_pow_lt_of_lt_one (div_pos he (exp_pos (M/2))) hs
  refine ⟨2*b,?_⟩
  intro X _ G hG δ hδ hR gap E hn hv j hj lo hi
  have ne : Nonempty X := ⟨hn.choose.1⟩
  have hq' : 0 < q := by linarith
  have hp : 0 ≤ tree q + δ := by unfold tree; positivity
  constructor
  · rw [← hG]; exact G.lower E hn hv
  intro t ht
  obtain ⟨s,js,rfl⟩ : ∃ s : ℕ, j ≤ s ∧ t = s+2*b := ⟨t-2*b,by omega,by omega⟩
  have kd := h X G hG δ hδ (hR.rayleigh hp) E hn hv j s js lo hi
  apply (G.mix γ hγ hu gap E hn hv s b M (D+C*B) hm (kd.trans ?_)).trans
  · have ha : (D+C*B+1)/M = ε/2 := by
      rw [div_eq_iff hm.ne']
      unfold M
      field_simp
    rw [ha]
    linarith only [(lt_div_iff₀ (exp_pos (M/2))).mp hb]
  rw [mul_assoc]
  exact add_le_add_right (mul_le_mul_of_nonneg_left hj hC.le) _

end
end Entropic
