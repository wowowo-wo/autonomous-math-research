import Bic.ThickMatching
import Mathlib.Data.Finset.Max

/-! # Lower bounds on all unmatched pairs from ordered rectangular exchanges -/
noncomputable section
open Finset
namespace Bic.Rank

/-- Eliminate the first row and column. The two later indices need not coincide. -/
theorem ordered_split {n : ℕ} (M : Fin n → Fin n → ℝ) (c : ℝ) (hc : 0 ≤ c)
    (h : ∀ i j k, i < j → i < k → M i j + M k i + 2*c ≤ M i i + M k j) :
    ∃ p q : Fin n → ℝ, (∀ i, M i i = p i + q i) ∧
      ∀ i j, i ≠ j → M i j + c ≤ p i + q j := by
  induction n with
  | zero => exact ⟨0,0,fun i => Fin.elim0 i,fun i => Fin.elim0 i⟩
  | succ n ih =>
    obtain ⟨p,q,he,ha⟩ := ih (fun i j => M i.succ j.succ)
      (fun i j k hij hik => h _ _ _ (Fin.succ_lt_succ_iff.mpr hij) (Fin.succ_lt_succ_iff.mpr hik))
    have hu : ∃ u : ℝ, (∀ j : Fin n, M 0 j.succ + c ≤ u + q j) ∧
        ∀ k : Fin n, M k.succ 0 + c ≤ p k + (M 0 0-u) := by
      by_cases hn : n = 0
      · subst n
        exact ⟨0,fun j => Fin.elim0 j,fun k => Fin.elim0 k⟩
      let f := fun j : Fin n => M 0 j.succ+c-q j
      have hne : (univ : Finset (Fin n)).Nonempty := ⟨⟨0, by omega⟩, mem_univ _⟩
      obtain ⟨j,_,hj⟩ := exists_max_image univ f hne
      refine ⟨f j,fun k => ?_,fun k => ?_⟩
      · have hk := hj k (mem_univ k)
        unfold f at *
        linarith only [hk]
      · have hk : M k.succ j.succ ≤ p k + q j := by
          by_cases hkj : k = j
          · subst k; exact (he j).le
          exact (le_add_of_nonneg_right hc).trans (ha k j hkj)
        unfold f
        linarith only [hk,h 0 j.succ k.succ (Fin.succ_pos j) (Fin.succ_pos k)]
    obtain ⟨u,hu,hv⟩ := hu
    refine ⟨Fin.cons u p,Fin.cons (M 0 0-u) q,?_,?_⟩
    · intro i
      cases i using Fin.cases with
      | zero => simp
      | succ i => simpa using he i
    · intro i j hij
      cases i using Fin.cases <;> cases j using Fin.cases <;> simp at hij ⊢
      · apply hu
      · apply hv
      · exact ha _ _ hij

end Bic.Rank

namespace Bic.Rank
variable {X : Type*} [PseudoMetricSpace X] {n : ℕ}

/-- Uniform control also on the two families separately. -/
theorem ordered_block (x y : Fin (n+1) → X) {c d : ℝ} (hc : 0 ≤ c)
    (h : ∀ i j k, i < j → i < k →
      dist (x i) (y j) + dist (x k) (y i) + 2*c ≤ dist (x i) (y i) + dist (x k) (y j))
    (hx : ∀ i j, dist (x i) (x j) ≤ d)
    (hy : ∀ i j, dist (y i) (y j) ≤ d)
    (hbig : 3*d+c ≤ dist (x 0) (y 0)) : ∃ B : Block (x 0) (y 0) c n, B.left = x ∧ B.right = y := by
  obtain ⟨p,q,he,ha⟩ := ordered_split (fun i j => dist (x i) (y j)) c hc h
  have hu (i j) : dist (x i) (y j) ≤ p i + q j := by
    by_cases hij : i = j
    · subst j; exact (he i).le
    exact (le_add_of_nonneg_right hc).trans (ha i j hij)
  let t := (p 0 - q 0) / 2
  have hl (i) : dist (x 0) (y 0) ≤ 2*(p i-t+d) := by
    unfold t
    linarith only [he 0,hu i 0,dist_triangle (x 0) (x i) (y 0),hx 0 i]
  have hr (i) : dist (x 0) (y 0) ≤ 2*(q i+t+d) := by
    unfold t
    linarith only [he 0,hu 0 i,dist_triangle (x 0) (y i) (y 0),hy i 0]
  refine ⟨⟨x,y,fun i => p i - t,fun i => q i+t,rfl,rfl,?_,?_,?_,?_⟩,rfl,rfl⟩
  · intro i; linarith only [he i]
  · intro i j hij; linarith only [ha i j hij]
  · intro i j; linarith only [hl i,hl j,hbig,hx i j]
  · intro i j; linarith only [hr i,hr j,hbig,hy i j]

end Bic.Rank
