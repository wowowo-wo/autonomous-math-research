import Entropic.Window
namespace Entropic
open Real Finset Classical
noncomputable section

theorem Regular.initial {X : Type} [Fintype X] (G : Regular X) (E : Finset (X × X))
    (he : E.Nonempty) : entropy (G.directed E 0) = log E.card := by
  have hk : 0 < (E.card:ℝ) := by exact_mod_cast card_pos.mpr he
  simp only [entropy,ip,Function.comp_apply,Regular.directed]
  rw [← sum_subset (subset_univ E) (fun p _ hp => by simp [hp])]
  rw [sum_congr rfl (g := fun _ => (1/(E.card:ℝ)) * log (1/(E.card:ℝ)))
    (fun p hp => by simp [hp]),sum_const,nsmul_eq_mul,← mul_assoc,
    mul_one_div_cancel hk.ne',one_mul,one_div,log_inv,neg_neg]


def horizon (q n : ℝ) (t : ℕ) := min (t:ℝ) (log n / log q)

theorem horizon_nn {q n : ℝ} (hq : 2 ≤ q) (hn : 1 ≤ n) (t : ℕ) :
    0 ≤ horizon q n t :=
  le_min (by positivity) (div_nonneg (log_nonneg hn) (log_nonneg (by linarith)))

theorem uniform_kl (q : ℝ) (hq : 2 ≤ q) :
    ∃ C D : ℝ, 0 < C ∧ 0 ≤ D ∧
    ∀ (X : Type) [Fintype X] (G : Regular X), G.q = q →
    ∀ δ : ℝ, 0 ≤ δ → Upper G.kernel (tree q + δ) →
    ∀ (E : Finset (X × X)), E.Nonempty → (∀ p ∈ E, p.2 ∈ G.N p.1) →
    ∀ s t : ℕ, s ≤ t → (G.space.card:ℝ) ≤ E.card*q^(s+1) →
    log G.space.card - entropy (G.directed E s) ≤ D + C*horizon q G.space.card t*δ := by
  obtain ⟨C,D,hc,hD,h⟩ := directed_constants q hq
  refine ⟨C,max D (log (q+1)),hc,hD.trans (le_max_left _ _),?_⟩
  intro X _ G hG δ hδ hR E he hv s t st hi
  have ne : Nonempty X := ⟨he.choose.1⟩
  have hn : 0 < (Fintype.card X:ℝ) := by exact_mod_cast Fintype.card_pos
  have hk : 0 < (E.card:ℝ) := by exact_mod_cast card_pos.mpr he
  have hd : (G.d:ℝ) = q+1 := by unfold Regular.q at hG; linarith
  have hp : 0 < q := by linarith
  have nn : 1 ≤ (G.space.card:ℝ) := by
    rw [G.space_card,Nat.cast_mul]
    exact one_le_mul_of_one_le_of_one_le (by linarith) (by exact_mod_cast Fintype.card_pos)
  by_cases hsize : (E.card:ℝ) ≤ Fintype.card X
  · let S := (range (s+1)).filter fun i => E.card*q^i ≤ Fintype.card X
    have h0 : S.Nonempty := ⟨0,by simp [S,hsize]⟩
    let m := S.max' h0
    obtain ⟨hm,lo⟩ := mem_filter.mp (S.max'_mem h0)
    have ms : m ≤ s := Nat.le_of_lt_succ (mem_range.mp hm)
    have u : (Fintype.card X:ℝ) ≤ E.card*q^(m+1) := by
      rcases ms.eq_or_lt with e|e
      · rw [e]
        rw [G.space_card,Nat.cast_mul] at hi
        exact le_trans (le_mul_of_one_le_left hn.le (by linarith : 1 ≤ (G.d:ℝ))) hi
      by_contra! hh
      have : m+1 ≤ m := le_max' S _ (mem_filter.mpr ⟨mem_range.mpr (by omega),hh.le⟩)
      omega

    have mh : (m:ℝ) ≤ horizon q G.space.card t := by
      apply le_min (by exact_mod_cast ms.trans st)
      rw [le_div_iff₀ (log_pos (by linarith : 1 < q)),← log_pow]
      apply log_le_log (pow_pos hp _)
      apply le_trans (le_mul_of_one_le_left (pow_pos hp _).le
        (by exact_mod_cast card_pos.mpr he : 1 ≤ (E.card:ℝ)))
      apply lo.trans
      rw [G.space_card,Nat.cast_mul]
      exact le_mul_of_one_le_left hn.le (by linarith)
    exact (h X G hG δ hδ (hR.rayleigh (by unfold tree; positivity)) E he hv m s ms lo u).trans
      (add_le_add (le_max_left _ _) (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left mh hc.le) hδ))
  apply le_trans _ (le_add_of_le_of_nonneg (le_max_right _ _)
    (mul_nonneg (mul_nonneg hc.le (horizon_nn hq nn t)) hδ))
  have tt : log E.card ≤ entropy (G.directed E s) := by
    rw [← G.initial E he]
    exact G.directed_mono E he hv (Nat.zero_le _)
  rw [G.space_card,Nat.cast_mul,log_mul G.dp.ne' hn.ne',hd]
  linarith [log_le_log hn (le_of_not_ge hsize)]

theorem all_kl (q : ℝ) (hq : 2 ≤ q) :
    ∃ D : ℝ, 0 ≤ D ∧
    ∀ (X : Type) [Fintype X] (G : Regular X), G.q = q →
    Upper G.kernel (tree q) →
    ∀ (E : Finset (X × X)), E.Nonempty → (∀ p ∈ E, p.2 ∈ G.N p.1) →
    ∀ s : ℕ, (G.space.card:ℝ) ≤ E.card*q^(s+1) →
    log G.space.card - entropy (G.directed E s) ≤ D := by
  obtain ⟨C,D,_,hD,h⟩ := uniform_kl q hq
  refine ⟨D,hD,?_⟩
  intro X _ G hG hR E he hv s hi
  simpa only [mul_zero,add_zero] using h X G hG 0 le_rfl (by simpa using hR) E he hv s s le_rfl hi

end
end Entropic
