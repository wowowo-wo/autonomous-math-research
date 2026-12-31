import Entropic.EdgeCount
import Entropic.Space

namespace Entropic.Regular
open Finset Classical
noncomputable section
variable {X : Type} [Fintype X] (G : Regular X) (E : Finset (X × X))

theorem lower (hne : E.Nonempty) (valid : ∀ p ∈ E, p.2 ∈ G.N p.1) (t : ℕ) :
    1 - E.card * G.q^t / (G.space.card:ℝ) ≤ G.tv (G.directed E t) := by
  let f := G.directed E t
  let N : ℝ := G.space.card
  have ns : G.space.Nonempty :=
    ⟨hne.choose,(G.mem_space _).mpr (valid _ hne.choose_spec)⟩
  have hn : 0 < N := Nat.cast_pos.mpr (card_pos.mpr ns)
  have zero (p : X × X) (h : p ∉ G.space) : f p = 0 :=
    G.legal E valid t p.1 p.2 (mt (G.mem_space p).mpr h)
  have sf : ∑ p ∈ G.space, f p = 1 :=
    (sum_subset (subset_univ _) (fun p _ hp => zero p hp)).trans (G.directed_law E hne valid t).total
  have count : (∑ p ∈ G.space, if f p ≠ 0 then 2/N else 0) ≤ E.card*G.q^t * (2/N) := by
    have sub : (G.space.filter fun p => f p ≠ 0) ⊆ G.reached E t :=
      filter_subset_filter _ (subset_univ _)
    rw [← sum_filter,sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right
      ((Nat.cast_le.mpr (card_le_card sub)).trans (G.reach_size E valid t)) (by positivity)
  have point (p : X × X) : f p + 1/N - (if f p ≠ 0 then 2/N else 0) ≤ |f p - 1/N| := by
    split
    · apply le_trans _ (le_abs_self _)
      simp only [div_eq_mul_inv]
      linarith
    rename_i h
    rw [not_not.mp h]
    linarith [neg_le_abs (0 - 1/N)]
  have bound := sum_le_sum (s := G.space) fun p _ => point p
  rw [sum_sub_distrib,sum_add_distrib,sf,sum_const,nsmul_eq_mul,mul_div_cancel₀ _ hn.ne'] at bound
  change 1 - E.card*G.q^t/N ≤ (∑ p ∈ G.space, |f p - 1/N|)/2
  rw [show E.card*G.q^t*(2/N) = 2*(E.card*G.q^t/N) by ring] at count
  linarith only [bound,count]

end
end Entropic.Regular
