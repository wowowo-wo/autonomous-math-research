import Entropic.AllKL
namespace Entropic
open Real Finset
noncomputable section

theorem all_edges (q ε : ℝ) (hq : 2 ≤ q) (he : 0 < ε) :
    ∃ b : ℕ, ∀ (X : Type) [Fintype X] (G : Regular X), G.q = q →
    (∀ a : X → ℝ, mass a = 0 →
      ip (G.kernel.act a) (G.kernel.act a) ≤ (tree q)^2 * ip a a) →
    ∀ (E : Finset (X × X)), E.Nonempty → (∀ p ∈ E, p.2 ∈ G.N p.1) →
    ∀ j : ℕ, E.card*q^j ≤ G.space.card →
    (G.space.card : ℝ) ≤ E.card*q^(j+1) →
    (∀ t : ℕ, t+b ≤ j → 1-ε ≤ G.tv (G.directed E t)) ∧
    (∀ t : ℕ, j+b ≤ t → G.tv (G.directed E t) ≤ ε) := by
  have hq' : 1 < q := by linarith
  have hp : 0 < q := by linarith
  have ht : 0 < tree q := by unfold tree; positivity
  have hu : tree q ^ 2 < 1 := by
    rw [tree,div_pow,mul_pow,sq_sqrt hp.le,div_lt_iff₀ (by positivity)]
    nlinarith

  let γ := 1-tree q^2
  have hγ : 0 < γ := by unfold γ; linarith
  have hg : γ ≤ 1 := by unfold γ; linarith [sq_nonneg (tree q)]
  obtain ⟨D,hD,hkl⟩ := all_kl q hq
  let M := 2*(D+1)/ε
  have hm : 0 < M := by unfold M; positivity
  have hs : √(1-γ/8) < 1 := by
    rw [sqrt_lt' (by norm_num : (0:ℝ) < 1)]
    linarith
  obtain ⟨b,hb⟩ := exists_pow_lt_of_lt_one (div_pos he (exp_pos (M/2))) hs
  obtain ⟨c,hc⟩ := exists_pow_lt_of_lt_one he (inv_lt_one_of_one_lt₀ hq')
  refine ⟨2*b+c,?_⟩
  intro X _ G hG abs E hn hv j lo hi

  have low := G.lower E hn hv
  rw [hG] at low
  constructor
  case right =>
    intro t h
    obtain ⟨s,js,rfl⟩ : ∃ s : ℕ, j ≤ s ∧ t = s+2*b := ⟨t-2*b,by omega,by omega⟩
    have kd := hkl X G hG (upper_of_absolute ht abs) E hn hv s (hi.trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hq'.le (by omega : j+1 ≤ s+1)) (by positivity)))
    have gap : ∀ a : X → ℝ, mass a = 0 →
        ip (G.kernel.act a) (G.kernel.act a) ≤ (1-γ)*ip a a := by
      unfold γ
      rw [sub_sub_cancel]
      exact abs
    apply (G.mix γ hγ hg gap E hn hv s b M D hm kd).trans
    have ha : (D+1)/M = ε/2 := by
      rw [div_eq_iff hm.ne']
      unfold M
      field_simp
    rw [ha]
    linarith only [(lt_div_iff₀ (exp_pos (M/2))).mp hb]
  intro t h
  have ne : Nonempty X := ⟨hn.choose.1⟩
  have ns : 0 < (G.space.card:ℝ) := by
    rw [G.space_card,Nat.cast_mul]
    exact mul_pos G.dp (Nat.cast_pos.mpr Fintype.card_pos)
  apply le_trans _ (low t)
  apply sub_le_sub_left
  apply le_trans _ hc.le
  rw [inv_pow,← one_div,div_le_div_iff₀ ns (pow_pos hp _),one_mul,mul_assoc,← pow_add]
  apply le_trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ hq'.le (by omega : t+c ≤ j)) (by positivity))
  exact lo

end
end Entropic
