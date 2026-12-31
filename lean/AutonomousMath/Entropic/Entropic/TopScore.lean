import Entropic.Head
import Entropic.Space
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset

namespace Entropic.Regular
open Finset Classical
noncomputable section
variable {X : Type} [Fintype X] (G : Regular X)

private theorem top_set {Y : Type} (S : Finset Y) (k : ℕ) (hk : 1 ≤ k)
    (hs : k ≤ S.card) (a : Y → ℝ) :
    ∃ E ⊆ S, E.card = k ∧ ∃ c, (∀ x ∈ E, c ≤ a x) ∧ (∀ x ∈ S, x ∉ E → a x ≤ c) := by
  obtain ⟨E,hE,hm⟩ := (S.powersetCard k).exists_max_image
    (fun T => ∑ x ∈ T, a x) (powersetCard_nonempty.mpr hs)
  obtain ⟨sub,hc⟩ := mem_powersetCard.mp hE
  obtain ⟨x,hx,hmin⟩ := E.exists_min_image a (card_pos.mp (by omega))
  refine ⟨E,sub,hc,a x,hmin,?_⟩
  intro y hy hn
  have he : y ∉ E.erase x := fun h => hn (mem_erase.mp h).2
  have ht : insert y (E.erase x) ∈ S.powersetCard k := by
    apply mem_powersetCard.mpr
    refine ⟨insert_subset hy ((erase_subset _ _).trans sub),?_⟩
    rw [card_insert_of_notMem he,card_erase_of_mem hx]
    omega
  have t := hm _ ht
  rw [sum_insert he] at t
  linarith only [t,sum_erase_add E a hx]

theorem top_score (k : ℕ) (hk : 1 ≤ k) (hs : k ≤ G.space.card)
    (f : X × X → ℝ) (legal : G.Legal f) (hf : Law f)
    (cap : ∀ x, f x ≤ 1/(k:ℝ)) (a : X × X → ℝ) :
    ∃ E : Finset (X × X), (∀ p ∈ E, p.2 ∈ G.N p.1) ∧ E.card = k ∧
      ip f a ≤ ip (G.directed E 0) a := by
  obtain ⟨E,sub,hc,c,hi,lo⟩ := top_set G.space k hk hs a
  have valid (p) (h : p ∈ E) := (G.mem_space p).mp (sub h)
  have ne := card_pos.mp (show 0 < E.card by omega)
  refine ⟨E,valid,hc,?_⟩
  have pt (x : X × X) : f x*(a x-c) ≤ G.directed E 0 x*(a x-c) := by
    simp only [directed]
    by_cases h : x ∈ E
    · rw [ite_eq_left h,hc]
      exact mul_le_mul_of_nonneg_right (cap x) (sub_nonneg.mpr (hi x h))
    rw [ite_eq_right h,zero_mul]
    by_cases e : x ∈ G.space
    · exact mul_nonpos_of_nonneg_of_nonpos (hf.pos _) (sub_nonpos.mpr (lo x e h))
    rw [show f x = 0 from legal x.1 x.2 (mt (G.mem_space x).mpr e),zero_mul]
  have t := sum_le_sum (s := univ) fun x _ => pt x
  simp only [mul_sub,sum_sub_distrib,← sum_mul] at t
  have ef : ∑ x, f x = 1 := hf.total
  have eg : ∑ x, G.directed E 0 x = 1 := (G.directed_law E ne valid 0).total
  rw [ef,eg] at t
  unfold ip; linarith only [t]

end
end Entropic.Regular
