import SumRank.Swap
import SumRank.TournamentOrder
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! # Restricting a strict assignment

Simultaneously deleting matched rows and columns preserves the gap.
This also bounds the number of matched pairs in any scaled copy of a
matrix of bounded tropical rank.
-/

namespace SumRank
noncomputable section
open Finset
open scoped Classical

variable {m n r : ℕ} {M : Fin m → Fin m → ℝ} {B : ℝ}

theorem Gap.restrict (h : Gap M B) {f : Fin n → Fin m} (inj : Function.Injective f) :
    Gap (fun i j => M (f i) (f j)) B := by
  intro p ne
  let g := Equiv.ofInjective f inj
  let q := p.extendDomain g
  have act (i) : q (f i) = f (p i) := p.extendDomain_apply_image g i
  have diff : q ≠ 1 := by
    intro eq
    apply ne
    apply Equiv.ext
    intro i
    apply inj
    rw [← act,eq]
    rfl
  have rest (i) (hi : i ∉ univ.image f) : q i = i := by
    refine p.extendDomain_apply_not_subtype g ?_
    rintro ⟨j,rfl⟩
    exact hi (mem_image_of_mem _ (mem_univ _))
  have over : ∑ i ∈ univ.image f, (M i i - M i (q i)) = ∑ i, (M i i - M i (q i)) := by
    refine sum_subset (subset_univ _) ?_
    intro i _ hi
    rw [rest i hi,sub_self]
  have test := h q diff
  rw [← sum_sub_distrib,← over,sum_image inj.injOn] at test
  simpa only [act,sum_sub_distrib] using test

theorem Gap.flip (h : Gap M B) : Gap (fun i j => M j i) B := by
  intro p ne
  have inv : p.symm ≠ 1 := by
    intro eq
    apply ne
    apply Equiv.ext
    intro i
    have e := p.apply_symm_apply i
    rw [eq] at e
    exact e
  have reindex : (∑ i, M (p i) i) = ∑ i, M i (p.symm i) := by
    simpa only [Equiv.symm_apply_apply] using Equiv.sum_comp p (fun i => M i (p.symm i))
  rw [reindex]
  exact h p.symm inv

theorem Gap.block {X : Type*} {A : X → X → ℝ} (h : Gap M 0)
    (rank : ¬ Minor A (r+1) 0) (S : Finset (Fin m)) (a b : Fin m → X)
    {u c : ℝ} (pos : 0 < c) (eq : ∀ i ∈ S, ∀ j ∈ S, M i j = u + c * A (a i) (b j)) :
    S.card ≤ r := by
  by_contra! large
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin (r+1)) ≤ Fintype.card S by rw [Fintype.card_fin,Fintype.card_coe]; omega)
  let g : Fin (r+1) → Fin m := fun i => (f i).1
  have inj : Function.Injective g := fun _ _ e => f.injective (Subtype.ext e)
  have val (i j) : M (g i) (g j) = u + c * A (a (g i)) (b (g j)) :=
    eq _ (f i).property _ (f j).property
  apply rank
  refine ⟨a ∘ g,b ∘ g,?_⟩
  intro p ne
  have diff := h.restrict inj p ne
  simp only [val,sum_add_distrib,← mul_sum,add_sub_add_left_eq_sub,← mul_sub] at diff
  exact (mul_pos_iff_of_pos_left pos).mp diff

theorem Gap.distinct_columns (h : Gap M 0) {i j : Fin m} (same : ∀ s, M s i = M s j) :
    i = j := by
  by_contra diff
  have e := h.swap diff
  unfold loss at e
  linarith only [e,same i,same j]

end
end SumRank
