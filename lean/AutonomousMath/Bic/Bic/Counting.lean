import Bic.Grid
import Mathlib.Order.Interval.Finset.Nat

/-! # Finite counting lemmas for scales, centers and integer parameters -/
noncomputable section
open Finset
namespace Bic.Rank.Grid

variable {α : Type*}

lemma index_width (S : Finset α) (f : α → ℕ) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : ∀ i ∈ S, ∀ j ∈ S, ((f i:ℝ)-f j)*a ≤ b) :
    ((S.image f).card:ℝ)*a ≤ b+a := by
  rcases S.eq_empty_or_nonempty with hS|hS
  · simp [hS]; positivity
  obtain ⟨i,hi,hu⟩ := exists_max_image S f hS
  obtain ⟨j,hj,hl⟩ := exists_min_image S f hS
  have hs : S.image f ⊆ Icc (f j) (f i) := by
    intro k hk
    obtain ⟨u,hu',rfl⟩ := mem_image.mp hk
    exact mem_Icc.mpr ⟨hl u hu',hu u hu'⟩
  have hn := card_le_card hs
  rw [Nat.card_Icc] at hn
  have ht : ((S.image f).card:ℝ) ≤ (f i:ℝ)+1-f j := by
    have hw : ((S.image f).card:ℝ) ≤ ((f i+1-f j:ℕ):ℝ) := by exact_mod_cast hn
    rw [Nat.cast_sub (by have := hl i hi; omega),Nat.cast_add,Nat.cast_one] at hw
    exact hw
  linarith only [mul_le_mul_of_nonneg_right ht ha,h i hi j hj]

lemma count_by {β : Type*} [DecidableEq β] {S : Finset α} {T : Finset β}
    (f : α → β) (hm : ∀ i ∈ S, f i ∈ T) (g : β → ℝ)
    (hg : ∀ j ∈ T, ((S.filter (fun i => f i = j)).card:ℝ) ≤ g j) :
    (S.card:ℝ) ≤ ∑ j ∈ T, g j := by
  have ht := sum_fiberwise_of_maps_to hm (fun _ => (1:ℝ))
  simp only [sum_const,nsmul_eq_mul,mul_one] at ht
  exact ht.symm.le.trans (sum_le_sum hg)

lemma separate (S : Finset α) (f : α → ℝ) (r B : ℝ) (hb : 0 ≤ B)
    (h : ∀ u : ℝ, ((S.filter (fun i => u ≤ f i ∧ f i < u+r)).card:ℝ) ≤ B)
    (n : ℕ) (hn : (n:ℝ)*B < S.card) :
    ∃ g : Fin (n+1) → α, (∀ i, g i ∈ S) ∧ ∀ i j, i < j → f (g i)+r ≤ f (g j) := by
  classical
  induction n generalizing S with
  | zero =>
    have hp : 0 < S.card := by exact_mod_cast (by simpa using hn : (0:ℝ) < S.card)
    obtain ⟨i,hi⟩ := card_pos.mp hp
    exact ⟨fun _ => i,fun _ => hi,by intro u v huv; omega⟩
  | succ n ih =>
    have hp : 0 < S.card := by
      exact_mod_cast (lt_of_le_of_lt (by positivity) hn : (0:ℝ) < S.card)
    obtain ⟨i,hi,hl⟩ := exists_min_image S f (card_pos.mp hp)
    let p := fun j => f i ≤ f j ∧ f j < f i+r
    let A := S.filter (fun j => ¬p j)
    have ha (u : ℝ) : ((A.filter (fun j => u ≤ f j ∧ f j < u+r)).card:ℝ) ≤ B := by
      refine le_trans ?_ (h u)
      exact Nat.cast_le.mpr (card_le_card (filter_subset_filter _ (filter_subset _ _)))
    have hc : ((S.filter p).card:ℝ)+A.card = S.card := by
      exact_mod_cast (card_filter_add_card_filter_not (s := S) p)
    have hsmall : ((S.filter p).card:ℝ) ≤ B := h (f i)
    push_cast at hn
    obtain ⟨g,hg,hs⟩ := ih A ha (by linarith only [hn,hc,hsmall])
    refine ⟨Fin.cons i g,?_,?_⟩
    · intro k
      cases k using Fin.cases with
      | zero => simpa using hi
      | succ k => simpa using (mem_filter.mp (hg k)).1
    · intro j k hjk
      cases j using Fin.cases <;> cases k using Fin.cases <;> simp at hjk ⊢
      · rename_i k
        obtain ⟨hk,hk'⟩ := mem_filter.mp (hg k)
        exact le_of_not_gt fun hlt => hk' ⟨hl _ hk,hlt⟩
      · exact hs _ _ hjk

end Bic.Rank.Grid
