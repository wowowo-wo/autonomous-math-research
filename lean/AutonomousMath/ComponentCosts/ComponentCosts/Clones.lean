import ComponentCosts.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Data.Fintype.Sets
import Mathlib.Tactic.DeriveFintype

/-! A directed single-unicast gadget forcing each receiver's copy to agree
with its base message at ambient dimension three times the block length. -/

namespace ComponentCosts

open Module

inductive Clone (ι : Type) where
  | base (i : ι)
  | copy (i : ι) (T : Set ι)
  | aux (i : ι) (T : Set ι)
  | last (i : ι) (T : Set ι)
  deriving Fintype

open Clone

variable {ι : Type}

instance [Finite ι] : Finite (Clone ι) := by
  let := Fintype.ofFinite ι
  infer_instance

noncomputable def cloneUnknown (R : ι → Set ι → Prop) : Clone ι → Set (Clone ι) := by
  classical
  exact fun
    | base _ => ∅
    | copy i T => if R i T then base '' T else ∅
    | aux i T => {copy i T, base i}
    | last i T => {aux i T, copy i T, base i}

theorem cloneUnknown_irrefl (R : ι → Set ι → Prop) (x : Clone ι) :
    x ∉ cloneUnknown R x := by
  cases x <;> simp [cloneUnknown]

variable {K W : Type} [Field K] [AddCommGroup W] [Module K W] [FiniteDimensional K W]
    {R : ι → Set ι → Prop} {d : ℕ}

private theorem extra (P : Submodule K W) (h : d + finrank K P ≤ finrank K W) :
    ∃ Q : Submodule K W, finrank K Q = d ∧ Disjoint Q P := by
  obtain ⟨C, hc⟩ := P.exists_isCompl
  have := Submodule.finrank_add_eq_of_isCompl hc
  obtain ⟨f, hf⟩ := exists_linearIndependent_of_le_finrank (show d ≤ finrank K C by omega)
  refine ⟨Submodule.span K (Set.range (C.subtype ∘ f)), ?_, hc.disjoint.symm.mono_left ?_⟩
  · rw [finrank_span_eq_card (hf.map' C.subtype C.ker_subtype), Fintype.card_fin]
  · apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    exact (f i).property

theorem liftFits {V : ι → Submodule K W} (hd : 3 * d ≤ finrank K W) (h : Fits R d V) :
    ∃ F : Clone ι → Submodule K W, Fits (Single (cloneUnknown R)) d F := by
  choose A ha da using fun i => extra (d := d) (V i) (by rw [h.1]; omega)
  have room (i : ι) : d + finrank K ↥(A i ⊔ V i) ≤ finrank K W := by
    have := Submodule.finrank_add_le_finrank_add_finrank (A i) (V i)
    rw [ha, h.1] at this
    omega
  choose Z hz dz using fun i => extra _ (room i)
  let F : Clone ι → Submodule K W
    | base i | copy i _ => V i
    | aux i _ => A i
    | last i _ => Z i
  refine ⟨F, ?_, ?_⟩
  · intro x
    cases x <;> simp [F, h.1, ha, hz]
  · rintro x _ (rfl : Single _ _ _)
    cases x with
    | base i => simp [cloneUnknown]
    | copy i T =>
      by_cases hr : R i T
      · simpa only [cloneUnknown, ite_eq_left hr, iSup_image, F] using h.2 i T hr
      · simp [cloneUnknown, hr]
    | aux i T => simpa only [cloneUnknown, iSup_insert, iSup_singleton, F, sup_idem] using da i
    | last i T => simpa only [cloneUnknown, iSup_insert, iSup_singleton, F, sup_idem] using dz i

variable {F : Clone ι → Submodule K W}

private theorem clone_bound (h : Fits (Single (cloneUnknown R)) d F) (i : ι) (T : Set ι) :
    2 * d + finrank K ↥(F (copy i T) ⊔ F (base i)) ≤ finrank K W := by
  have a := h.2 (aux i T) _ rfl
  have z := h.2 (last i T) _ rfl
  simp only [cloneUnknown, iSup_insert, iSup_singleton] at a z
  have bound := Submodule.finrank_add_finrank_le_of_disjoint z
  have eq := Submodule.finrank_sup_add_finrank_inf_eq (F (aux i T)) (F (copy i T) ⊔ F (base i))
  rw [a.eq_bot, finrank_bot, add_zero, h.1] at eq
  rw [eq, h.1] at bound
  omega

theorem clone_min [Nonempty ι] (h : Fits (Single (cloneUnknown R)) d F) :
    3 * d ≤ finrank K W := by
  obtain ⟨i⟩ := ‹Nonempty ι›
  have := clone_bound h i ∅
  have m := Submodule.finrank_mono (show F (base i) ≤ F (copy i ∅) ⊔ F (base i) from le_sup_right)
  rw [h.1] at m
  omega

theorem lowerFits (hd : finrank K W = 3 * d) (h : Fits (Single (cloneUnknown R)) d F) :
    ∃ V : ι → Submodule K W, Fits R d V := by
  refine ⟨fun i => F (base i), fun i => h.1 _, ?_⟩
  intro i T hr
  have b := clone_bound h i T
  let P := F (copy i T) ⊔ F (base i)
  have eq (x : Clone ι) (hx : F x ≤ P) : F x = P := by
    apply Submodule.eq_of_le_of_finrank_eq hx
    have m := Submodule.finrank_mono hx
    change 2 * d + finrank K P ≤ finrank K W at b
    rw [h.1] at m ⊢
    omega
  have a := h.2 (copy i T) _ rfl
  rw [eq _ le_sup_left, ← eq (base i) le_sup_right] at a
  simpa only [cloneUnknown, ite_eq_left hr, iSup_image] using a

end ComponentCosts
