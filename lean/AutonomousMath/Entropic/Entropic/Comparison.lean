import Entropic.Selection
import Entropic.Early
import Entropic.UpperTail
import Entropic.AllEdges

namespace Entropic
open Real Finset
noncomputable section

theorem comparison (q γ : ℝ) (hq : 2 ≤ q) (hg : 0 < γ) (hu : γ ≤ 1) :
    ∃ B : ℝ, 0 < B ∧
    ∀ (X : Type) [Fintype X] (G : Regular X), G.q = q →
    ∀ δ : ℝ, 0 ≤ δ → Upper G.kernel (tree q + δ) →
    (∀ a : X → ℝ, mass a = 0 →
      ip (G.kernel.act a) (G.kernel.act a) ≤ (1-γ)*ip a a) →
    ∀ f : X × X → ℝ, G.Legal f → Law f → ∀ (t : ℕ) (ε : ℝ), 0 < ε → ε ≤ 1 →
    let n := (G.space.card:ℝ)
    let A := B * ((1+horizon q n t * δ)/ε)
    G.tail f (q^t / (n*ε)) - ε ≤ G.tv (G.walk f t) ∧
    G.tv (G.walk f t) ≤ G.tail f (exp ((t-A)*log q)/n) + ε := by
  obtain ⟨C,D,hc,hd,hkl⟩ := uniform_kl q hq
  let L := lag C D γ
  have hp : 0 < q := by linarith
  have hl : 0 < log q := log_pos (by linarith)
  refine ⟨2*L+2+2/log q,by unfold L lag; positivity,?_⟩
  intro X _ G hG δ hδ hR gap f legal hf t ε he he' n A
  have hn : 0 < n := G.space_pos legal hf
  constructor
  · have lo := G.lower_tail f legal hf t (q^t/(n*ε)) (by positivity)
    rw [hG] at lo
    have eq : q^t / (G.space.card * (q^t/(n*ε))) = ε := by
      change q^t / (n * (q^t/(n*ε))) = ε
      field_simp
    rwa [eq] at lo
  let x := horizon q n t * δ
  have hx : 0 ≤ x := by
    have nn : 1 ≤ n := by
      change (1:ℝ) ≤ (G.space.card:ℝ)
      exact_mod_cast (Nat.cast_pos.mp hn)
    exact mul_nonneg (horizon_nn hq nn t) hδ
  obtain ⟨b,hb,M,hm,hmix⟩ := delay C D γ hc hd hg hu x ε hx he
  have sh : exp (((2*b:ℕ)-A)*log q) ≤ ε/2 := shift q L x ε hq hx he he' b hb
  let u := exp ((t-A)*log q)/n
  have up : 0 < u := by unfold u; positivity
  have eq : n*u = exp ((t-A)*log q) := mul_div_cancel₀ _ hn.ne'
  by_cases htime : 2*b ≤ t
  · let s := t-2*b
    have et : s+2*b = t := Nat.sub_add_cancel htime
    have bd : n*u ≤ q^s*(ε/2) := by
      rw [eq,show (t:ℝ) = s + ((2*b:ℕ):ℝ) by exact_mod_cast et.symm,
        add_sub_assoc,add_mul,exp_add,exp_nat_mul,exp_log hp]
      exact mul_le_mul_of_nonneg_left sh (pow_pos hp s).le
    obtain ⟨k,hk,hs,hku,hw⟩ := selection G.space.card q ε u s hn hq up bd
    apply G.upper_tail f legal hf t u ε he k hk hs hku
    intro E hv hE
    have hne : E.Nonempty := card_pos.mp (by omega)
    have hD := hkl X G hG δ hδ hR E hne hv s t (by omega) (by rw [hE]; exact hw)
    rw [mul_assoc C] at hD
    rw [← et]
    exact (G.mix γ hg hu gap E hne hv s b M (D+C*x) hm hD).trans hmix
  apply G.early f legal hf t u ε up.le
  rw [eq]
  apply le_trans _ (sh.trans (half_le_self he.le))
  apply exp_le_exp.mpr
  exact mul_le_mul_of_nonneg_right
    (sub_le_sub (by exact_mod_cast (le_of_not_ge htime)) le_rfl) hl.le

end
end Entropic
