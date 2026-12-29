import SumRank.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.EquivFin

/-! # Ordering a uniquely optimal assignment -/

namespace SumRank
open Finset
open scoped Classical
noncomputable section

variable {k : ℕ} {M : Fin k → Fin k → ℝ}

/-- A map of a nonempty finite set to itself permutes some nonempty
subset. Choose a minimal nonempty invariant subset and take its image. -/
private theorem invariant_part (S : Finset (Fin k)) (ne : S.Nonempty)
    (f : Fin k → Fin k) (step : ∀ i ∈ S, f i ∈ S) :
    ∃ T ⊆ S, T.Nonempty ∧ T.image f = T := by
  let F := S.powerset.filter fun T => T.Nonempty ∧ ∀ i ∈ T, f i ∈ T
  have mem : S ∈ F := mem_filter.mpr ⟨mem_powerset.mpr Subset.rfl,ne,step⟩
  obtain ⟨T,h,best⟩ := F.exists_min_image Finset.card ⟨S,mem⟩
  obtain ⟨s,a,c⟩ := mem_filter.mp h
  have sub : T.image f ⊆ T := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    exact c i hi
  have closed : T.image f ∈ F :=
    mem_filter.mpr ⟨mem_powerset.mpr (sub.trans (mem_powerset.mp s)),
      a.image f,fun i hi => mem_image_of_mem f (sub hi)⟩
  exact ⟨T,mem_powerset.mp s,a,eq_of_subset_of_card_le sub (best _ closed)⟩

/-- There is a row whose diagonal entry beats every other selected
entry. Otherwise weak improvements contain a nonempty permutation cycle. -/
theorem Gap.sink (h : Gap M 0) (S : Finset (Fin k)) (ne : S.Nonempty) :
    ∃ i ∈ S, ∀ j ∈ S, j ≠ i → M i j < M i i := by
  by_contra! bad
  have ex (i) : ∃ j, i ∈ S → j ∈ S ∧ j ≠ i ∧ M i i ≤ M i j := by
    by_cases hi : i ∈ S
    · obtain ⟨j,hj,lt⟩ := bad i hi
      exact ⟨j,fun _ => ⟨hj,lt⟩⟩
    exact ⟨i,fun h => (hi h).elim⟩
  choose f step using ex
  obtain ⟨T,sub,non,onto⟩ := invariant_part S ne f (fun i hi => (step i hi).1)
  let g (i) := if i ∈ T then f i else i
  have sur : Function.Surjective g := by
    intro i
    by_cases hi : i ∈ T
    · obtain ⟨j,hj,eq⟩ := mem_image.mp (show i ∈ T.image f by rwa [onto])
      exact ⟨j,by simp [g,hj,eq]⟩
    exact ⟨i,ite_eq_right hi⟩
  let p : Equiv.Perm (Fin k) :=
    Equiv.ofBijective g ((Fintype.bijective_iff_surjective_and_card _).mpr ⟨sur,rfl⟩)
  have move (i) (hi : i ∈ T) : p i = f i := ite_eq_left hi
  have notId : p ≠ 1 := by
    obtain ⟨i,hi⟩ := non
    intro eq
    have e := move _ hi
    rw [eq,Equiv.Perm.one_apply] at e
    exact (step i (sub hi)).2.1 e.symm
  have gain (i) : M i i ≤ M i (p i) := by
    by_cases hi : i ∈ T
    · rw [move i hi]
      exact (step i (sub hi)).2.2
    rw [show p i = i from ite_eq_right hi]
  exact (sub_pos.mp (h p notId)).not_ge (sum_le_sum fun i _ => gain i)

private theorem sink_order (h : Gap M 0) (s : ℕ) (S : Finset (Fin k)) (size : S.card = s) :
    ∃ a : Fin s → Fin k, Function.Injective a ∧ (∀ i, a i ∈ S) ∧
      ∀ i j, i < j → M (a i) (a j) < M (a i) (a i) := by
  induction s generalizing S with
  | zero =>
    exact ⟨Fin.elim0,fun i => Fin.elim0 i,fun i => Fin.elim0 i,fun i => Fin.elim0 i⟩
  | succ s ih =>
    obtain ⟨x,hx,sink⟩ := h.sink S (card_pos.mp (by omega))
    obtain ⟨a,inj,mem,lt⟩ := ih (S.erase x) (by rw [card_erase_of_mem hx,size]; omega)
    have fresh : x ∉ Set.range a := by
      rintro ⟨i,eq⟩
      exact (mem_erase.mp (mem i)).1 eq
    refine ⟨Fin.cons x a,Fin.cons_injective_iff.mpr ⟨fresh,inj⟩,?_,?_⟩
    · intro i
      cases i using Fin.cases with
      | zero => simpa only [Fin.cons_zero] using hx
      | succ i => simpa only [Fin.cons_succ] using (mem_erase.mp (mem i)).2
    intro i j ij
    cases j using Fin.cases with
    | zero => exact ((Fin.zero_le i).not_gt ij).elim
    | succ j =>
      cases i using Fin.cases with
      | zero =>
        have pair := mem_erase.mp (mem j)
        simp only [Fin.cons_zero,Fin.cons_succ]
        exact sink _ pair.2 pair.1
      | succ i =>
        simp only [Fin.cons_succ]
        exact lt i j (Fin.succ_lt_succ_iff.mp ij)

/-- Simultaneous reordering places only strictly inferior entries above
the diagonal. -/
theorem Gap.triangular (h : Gap M 0) :
    ∃ a : Fin k → Fin k, Function.Injective a ∧
      ∀ i j, i < j → M (a i) (a j) < M (a i) (a i) := by
  obtain ⟨a,inj,_,lt⟩ := sink_order h k univ (by simp)
  exact ⟨a,inj,lt⟩

end
end SumRank
