import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Linarith

namespace Rips
open Finset

private theorem greedy_events (S : Finset ℝ) (pos : ∀ d ∈ S, 0 < d) :
    ∃ m : ℕ, m ≤ S.card ∧ ∃ r : Fin m → ℝ,
      (∀ i, ∃ d ∈ S, r i = 2*d) ∧
      (∀ i j, i < j → 2*r i ≤ r j) ∧
      (∀ d ∈ S, ∃ j, d ≤ r j ∧ (∀ i, d ≤ r i → j ≤ i) ∧ r j ≤ 2*d) := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases h : S.Nonempty
    · let a := S.min' h
      have ha : a ∈ S := S.min'_mem h
      let T := S.filter (fun d => 2*a < d)
      have sub : T ⊂ S := by
        refine ⟨filter_subset _ _,fun back => ?_⟩
        have bad : 2*a < a := (mem_filter.mp (back ha)).2
        linarith [pos a ha]
      obtain ⟨m,hm,r,hr,sep,cov⟩ := ih T sub (fun d hd => pos d (sub.1 hd))
      let R : Fin (m+1) → ℝ := Fin.cons (2*a) r
      have first : R 0 = 2*a := by simp [R]
      have step (i : Fin m) : R i.succ = r i := by simp [R]
      refine ⟨m+1,Nat.lt_of_le_of_lt hm (card_lt_card sub),R,?_,?_,?_⟩
      · intro i
        cases i using Fin.cases with
        | zero => exact ⟨a,ha,first⟩
        | succ i =>
          obtain ⟨d,hd,eq⟩ := hr i
          exact ⟨d,sub.1 hd,(step i).trans eq⟩
      · intro i j hij
        cases j using Fin.cases with
        | zero => exact False.elim ((Fin.not_lt_zero i) hij)
        | succ j =>
          rw [step]
          cases i using Fin.cases with
          | zero =>
            obtain ⟨d,hd,eq⟩ := hr j
            rw [first,eq]
            linarith [(mem_filter.mp hd).2]
          | succ i =>
            rw [step]
            exact sep i j (Fin.succ_lt_succ_iff.mp hij)
      · intro d hd
        by_cases small : d ≤ 2*a
        · have low : a ≤ d := S.min'_le d hd
          exact ⟨0,by rw [first]; exact small,fun i _ => Fin.zero_le i,by rw [first]; linarith⟩
        obtain ⟨j,hj,least,upper⟩ := cov d (mem_filter.mpr ⟨hd,lt_of_not_ge small⟩)
        refine ⟨j.succ,by rw [step]; exact hj,?_,by rw [step]; exact upper⟩
        intro i hi
        cases i using Fin.cases with
        | zero => exact False.elim (small (first ▸ hi))
        | succ i =>
          rw [step] at hi
          exact Fin.succ_le_succ_iff.mpr (least i hi)
    · exact ⟨0,Nat.zero_le _,Fin.elim0,fun i => Fin.elim0 i,fun i => Fin.elim0 i,
        fun d hd => False.elim (h ⟨d,hd⟩)⟩

theorem events (X : Type) [Fintype X] [MetricSpace X] :
    ∃ m : ℕ, m ≤ (Fintype.card X)^2 ∧ ∃ r : Fin m → ℝ,
      (∀ i, 0 < r i) ∧ (∀ i j, i < j → 2*r i ≤ r j) ∧
      (∀ x y : X, x ≠ y → ∃ j, dist y x ≤ r j ∧
        (∀ i, dist y x ≤ r i → j ≤ i) ∧ r j ≤ 2*dist y x) := by
  let S := (univ.image (fun p : X × X => dist p.2 p.1)).filter (fun d => 0 < d)
  have pos : ∀ d ∈ S, 0 < d := fun _ hd => (mem_filter.mp hd).2
  have size : S.card ≤ (Fintype.card X)^2 := by
    apply le_trans (card_filter_le _ _)
    apply le_trans card_image_le
    rw [card_univ,Fintype.card_prod,pow_two]
  obtain ⟨m,hm,r,hr,sep,cov⟩ := greedy_events S pos
  refine ⟨m,hm.trans size,r,?_,sep,?_⟩
  · intro i
    obtain ⟨d,hd,eq⟩ := hr i
    rw [eq]
    linarith [pos d hd]
  · intro x y h
    exact cov _ (mem_filter.mpr ⟨mem_image.mpr ⟨(x,y),mem_univ _,rfl⟩,dist_pos.mpr h.symm⟩)

end Rips
