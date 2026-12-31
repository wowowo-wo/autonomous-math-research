import Entropic.Threshold
namespace Entropic
open Real Finset
noncomputable section

theorem bounded_window (q ε : ℝ) (hq : 2 ≤ q) (he : 0 < ε) :
    ∃ b : ℕ, ∀ (X : Type) [Fintype X] (G : Regular X), G.q = q →
    (∀ a : X → ℝ, mass a = 0 →
      ip (G.kernel.act a) (G.kernel.act a) ≤ (tree q)^2 * ip a a) →
    ∀ (E : Finset (X × X)), E.Nonempty → (∀ p ∈ E, p.2 ∈ G.N p.1) →
    ∀ j : ℕ, E.card*q^j ≤ Fintype.card X →
    (Fintype.card X : ℝ) ≤ E.card*q^(j+1) →
    (∀ t : ℕ, t+b ≤ j → 1-ε ≤ G.tv (G.directed E t)) ∧
    (∀ t : ℕ, j+b ≤ t → G.tv (G.directed E t) ≤ ε) := by
  have hq' : 1 < q := by linarith
  have hp : 0 < q := by linarith
  have ht : 0 < tree q := by unfold tree; positivity
  have hu : tree q ^ 2 < 1 := by
    rw [tree,div_pow,mul_pow,sq_sqrt hp.le,div_lt_iff₀ (by positivity)]
    nlinarith
  obtain ⟨b,hb⟩ := threshold q (1-tree q^2) 0 ε hq (by linarith)
    (by linarith [sq_nonneg (tree q)]) le_rfl he
  obtain ⟨c,hc⟩ := exists_pow_lt_of_lt_one he (inv_lt_one_of_one_lt₀ hq')
  refine ⟨b+c,?_⟩
  intro X _ G hG abs E hn hv j lo hi
  obtain ⟨low,up⟩ := hb X G hG 0 le_rfl (by rw [add_zero]; exact upper_of_absolute ht abs)
    (by rw [sub_sub_cancel]; exact abs) E hn hv j (by simp) lo hi
  refine ⟨?_,fun t h => up t (by omega)⟩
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
  apply lo.trans
  rw [G.space_card,Nat.cast_mul]
  exact le_mul_of_one_le_left (by positivity) (by linarith [G.big])

end
end Entropic
