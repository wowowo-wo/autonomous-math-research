import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Linarith
namespace Rips
open Classical Finset
noncomputable section
variable {X : Type} [Fintype X] [MetricSpace X] {m : ℕ}

def Far (s : ℝ) (A : Finset X) :=
  ∀ x ∈ A, ∀ y ∈ A, x ≠ y → s < 8 * dist x y

private theorem extend_net (s : ℝ) (hs : 0 < s) (A : Finset X) (ha : Far s A) :
    ∃ B : Finset X, A ⊆ B ∧ Far s B ∧ ∀ x, ∃ y ∈ B, 8 * dist x y ≤ s := by
  let F := (univ : Finset X).powerset.filter fun B => A ⊆ B ∧ Far s B
  have ae : A ∈ F := mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _),Subset.rfl,ha⟩
  obtain ⟨B,hB,hmax⟩ := F.exists_max_image card ⟨A,ae⟩
  obtain ⟨ab,fb⟩ := (mem_filter.mp hB).2
  refine ⟨B,ab,fb,?_⟩
  intro x
  by_contra! h
  have hx : x ∉ B := fun e => by simpa using (h x e).trans_le (by simp : 8 * dist x x ≤ 0) |>.not_ge hs.le
  have ins : insert x B ∈ F := by
    refine mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _),ab.trans (subset_insert _ _),?_⟩
    intro y hy z hz ne
    rcases mem_insert.mp hy with rfl | hyy <;> rcases mem_insert.mp hz with rfl | hz
    · exact False.elim (ne rfl)
    · exact h z hz
    · rw [dist_comm]; exact h y hyy
    · exact fb y hyy z hz ne
  have he := hmax _ ins
  rw [card_insert_of_notMem hx] at he
  omega

structure NetFamily (X : Type) [MetricSpace X] (r : Fin m → ℝ) where
  N : Fin m → Finset X
  far : ∀ i, Far (r i) (N i)
  cover : ∀ i (x : X), ∃ y ∈ N i, 8 * dist x y ≤ r i
  nested : ∀ i j, i ≤ j → N j ⊆ N i

theorem net_exists (r : Fin m → ℝ) (pos : ∀ i, 0 < r i)
    (grow : ∀ i j, i < j → 2 * r i ≤ r j) : Nonempty (NetFamily X r) := by
  induction m with
  | zero => exact ⟨⟨Fin.elim0,fun i => i.elim0,fun i => i.elim0,fun i => i.elim0⟩⟩
  | succ m ih =>
    obtain ⟨D⟩ := ih (fun i => r i.succ) (fun i => pos _) (fun i j h =>
      grow _ _ (Fin.succ_lt_succ_iff.mpr h))
    let A := if hm : 0 < m then D.N ⟨0,hm⟩ else ∅
    have fa : Far (r 0) A := by
      unfold A
      split
      · rename_i hm
        intro x hx y hy ne
        have e : r (Fin.succ (⟨0,hm⟩ : Fin m)) < 8 * dist x y := D.far _ x hx y hy ne
        linarith [grow 0 (Fin.succ (⟨0,hm⟩ : Fin m)) (Fin.succ_pos _),pos 0]
      · simp [Far]
    obtain ⟨B,ab,fb,cb⟩ := extend_net _ (pos 0) A fa
    refine ⟨⟨Fin.cases B D.N,?_,?_,?_⟩⟩
    · intro i; induction i using Fin.cases with
      | zero => simpa using fb
      | succ i => simpa using D.far i
    · intro i; induction i using Fin.cases with
      | zero => simpa using cb
      | succ i => simpa using D.cover i
    intro i j
    refine Fin.cases ?_ (fun a => ?_) i <;> refine Fin.cases ?_ (fun b => ?_) j
    · exact fun _ => Subset.rfl
    · intro _
      apply Subset.trans _ ab
      have hm : 0 < m := Nat.zero_lt_of_lt b.isLt
      unfold A; rw [dite_eq_left hm]
      exact D.nested _ b (Nat.zero_le _)
    · intro h; exact False.elim ((Fin.succ_pos a).not_ge h)
    · exact fun h => D.nested a b (Fin.succ_le_succ_iff.mp h)
end
end Rips
