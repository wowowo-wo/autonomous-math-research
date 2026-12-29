import ComponentCosts.Circuit
import Mathlib.NumberTheory.FrobeniusNumber
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! Exact dimension spectra over arbitrary fields. We only impose the matrix
unit identities needed to split the space and compare the dimensions of summands. -/

namespace ComponentCosts

open Module
namespace Blocks

variable {K E : Type} [Field K] [AddCommGroup E] [Module K E]

private theorem split_dimension {I : Type} [Fintype I] [DecidableEq I]
    [FiniteDimensional K E] (p : I → End K E) (hs : ∑ i, p i = 1)
    (hm : ∀ i j, p i * p j = if i = j then p i else 0) :
    finrank K E = ∑ i, finrank K (LinearMap.range (p i)) := by
  let equiv : E ≃ₗ[K] (∀ i, LinearMap.range (p i)) :=
    { toFun := fun x i => (p i).rangeRestrict x
      map_add' := by intro x y; funext i; exact map_add _ _ _
      map_smul' := by intro c x; funext i; exact map_smul _ _ _
      invFun := fun x => ∑ i, (x i).val
      left_inv := by
        intro x
        change ∑ i, p i x = x
        rw [← LinearMap.sum_apply, hs]
        rfl
      right_inv := by
        intro x
        funext i
        apply Subtype.ext
        change p i (∑ j, (x j).val) = (x i).val
        rw [map_sum, Finset.sum_eq_single i]
        · obtain ⟨y, hy⟩ := (x i).property
          rw [← hy]
          change (p i * p i) y = _
          rw [hm, ite_eq_left rfl]
        · intro j _ hji
          obtain ⟨y, hy⟩ := (x j).property
          rw [← hy]
          change (p i * p j) y = _
          rw [hm, ite_eq_right (Ne.symm hji)]
          rfl
        · simp }
  rw [equiv.finrank_eq, finrank_pi_fintype]

private theorem factor_le [FiniteDimensional K E] (a b c : End K E) :
    finrank K (LinearMap.range (a * b * c)) ≤ finrank K (LinearMap.range b) := by
  refine (Submodule.finrank_mono (LinearMap.range_comp_le_range c (a * b))).trans ?_
  change finrank K (LinearMap.range (a.comp b)) ≤ _
  rw [LinearMap.range_comp]
  exact Submodule.finrank_map_le _ _

variable {s : Finset ℕ}

abbrev Slot (s : Finset ℕ) := Σ i : s, Fin i.val
abbrev Pair (s : Finset ℕ) := Σ i : s, Fin i.val × Fin i.val
abbrev Var (s : Finset ℕ) := Option (Pair s)
abbrev Eqn (s : Finset ℕ) := Unit ⊕ Unit ⊕ Slot s × Slot s ⊕ Pair s

def diag (a : Slot s) : Var s := some ⟨a.1, a.2, a.2⟩

def total : List (Slot s) → Term (Var s)
  | [] => .var none
  | a :: l => .add (.var (diag a)) (total l)

noncomputable def lhs : Eqn s → Term (Var s)
  | .inl _ => .add (.var none) (.var none)
  | .inr (.inl _) => total Finset.univ.toList
  | .inr (.inr (.inl (a,b))) => .mul (.var (diag a)) (.var (diag b))
  | .inr (.inr (.inr ⟨i,a,b⟩)) =>
    .mul (.mul (.var (some ⟨i,a,b⟩)) (.var (diag ⟨i,b⟩))) (.var (some ⟨i,b,a⟩))

def rhs : Eqn s → Term (Var s)
  | .inl _ => .var none
  | .inr (.inl _) => .one
  | .inr (.inr (.inl (a,b))) => if a = b then .var (diag a) else .var none
  | .inr (.inr (.inr ⟨i,a,_⟩)) => .var (diag ⟨i,a⟩)

private theorem eval_total (v : Var s → End K E) (h : v none = 0) :
    (total Finset.univ.toList).eval v = ∑ a, v (diag a) := by
  have aux (l : List (Slot s)) : (total l).eval v = (l.map (fun a => v (diag a))).sum := by
    induction l <;> simp_all [total, Term.eval]
  rw [aux, ← List.sum_toFinset _ (Finset.nodup_toList _), Finset.toList_toFinset]

private theorem exact_iff [FiniteDimensional K E] (v : Var s → End K E) :
    Realizes lhs rhs 0 v ↔ ∀ b, (lhs b).eval v = (rhs b).eval v := by
  simp only [Realizes, Nat.le_zero, Submodule.finrank_eq_zero, LinearMap.range_eq_bot,
    sub_eq_zero]

private theorem necessary [FiniteDimensional K E] (v : Var s → End K E)
    (hv : Realizes lhs rhs 0 v) : finrank K E ∈ AddSubmonoid.closure (s : Set ℕ) := by
  have h := (exact_iff v).mp hv
  have z : v none = 0 := by
    have zz : v none + v none = v none := h (.inl ())
    exact add_left_cancel (zz.trans (add_zero _).symm)
  let p := fun a : Slot s => v (diag a)
  have hs : ∑ a, p a = 1 := (eval_total v z).symm.trans (h (.inr (.inl ())))
  have hm (a b : Slot s) : p a * p b = if a = b then p a else 0 := by
    have eq := h (.inr (.inr (.inl (a,b))))
    by_cases hab : a = b <;> simpa [lhs, rhs, Term.eval, hab, p, z] using eq
  have le (i : s) (a b : Fin i.val) :
      finrank K (LinearMap.range (p ⟨i,a⟩)) ≤ finrank K (LinearMap.range (p ⟨i,b⟩)) := by
    have eq : v (some ⟨i,a,b⟩) * p ⟨i,b⟩ * v (some ⟨i,b,a⟩) = p ⟨i,a⟩ :=
      h (.inr (.inr (.inr ⟨i,a,b⟩)))
    rw [← eq]
    exact factor_le _ _ _
  rw [split_dimension p hs hm, Fintype.sum_sigma]
  apply AddSubmonoid.sum_mem
  intro i _
  by_cases hi : 0 < i.val
  · let b : Fin i.val := ⟨0,hi⟩
    have eq (a : Fin i.val) :
        finrank K (LinearMap.range (p ⟨i,a⟩)) = finrank K (LinearMap.range (p ⟨i,b⟩)) :=
      le_antisymm (le i a b) (le i b a)
    simp_rw [eq]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_comm,
      ← smul_eq_mul]
    exact AddSubmonoid.nsmul_mem _ (AddSubmonoid.subset_closure i.property) _
  · let : IsEmpty (Fin i.val) := ⟨fun x => hi (Nat.zero_lt_of_lt x.isLt)⟩
    simp

private abbrev Fiber (K : Type) (h : ℕ → ℕ) (a : Slot s) := Fin (h a.1.val) → K

private abbrev Space (K : Type) (s : Finset ℕ) (h : ℕ → ℕ) :=
  ∀ a : Slot s, Fiber K h a

private def units (K : Type) [Field K] (h : ℕ → ℕ) : Var s → End K (Space K s h)
  | none => 0
  | some ⟨i, a, b⟩ =>
    (LinearMap.single K (Fiber (s := s) K h) ⟨i,a⟩).comp
      (LinearMap.proj (φ := Fiber (s := s) K h) ⟨i,b⟩)

private theorem standard (K : Type) [Field K] (h : ℕ → ℕ) :
    Realizes lhs rhs 0 (units (s := s) K h) := by
  apply (exact_iff _).mpr
  rintro (_ | _ | ⟨a,b⟩ | ⟨i,a,b⟩)
  · simp [lhs, rhs, Term.eval, units]
  · rw [lhs, rhs, eval_total _ rfl]
    apply LinearMap.ext
    intro x
    funext a
    rw [LinearMap.sum_apply, Finset.sum_apply, Finset.sum_eq_single a]
    · simp [diag, units, Term.eval]
    · intro b _ hba
      exact Pi.single_eq_of_ne (Ne.symm hba) (x b)
    · simp
  · apply LinearMap.ext
    intro x
    by_cases hab : a = b
    · subst b
      simp [lhs, rhs, diag, Term.eval, units]
    · simp [lhs, rhs, diag, Term.eval, units, hab]
  · apply LinearMap.ext
    intro x
    simp [lhs, rhs, diag, Term.eval, units]

private theorem sufficient [FiniteDimensional K E]
    (hd : finrank K E ∈ AddSubmonoid.closure (s : Set ℕ)) :
    ∃ v : Var s → End K E, Realizes lhs rhs 0 v := by
  obtain ⟨h, _, eq⟩ := AddSubmonoid.mem_closure_finset.mp hd
  have dim : finrank K (Space K s h) = finrank K E := by
    unfold Space
    rw [finrank_pi_fintype, Fintype.sum_sigma]
    simp only [Fiber, finrank_pi, Fintype.card_fin, Finset.sum_const, Finset.card_univ,
      smul_eq_mul]
    rw [← eq, ← Finset.sum_coe_sort s (fun n => h n • n)]
    simp only [smul_eq_mul, mul_comm]
  let e := (LinearEquiv.ofFinrankEq _ _ dim).conjRingEquiv
  let v := units (s := s) K h
  have ev (t : Term (Var s)) : t.eval (e ∘ v) = e (t.eval v) := by
    induction t <;> simp_all only [Term.eval, Function.comp_apply, map_one, map_mul, map_add]
  refine ⟨e ∘ v, (exact_iff _).mpr fun b => ?_⟩
  rw [ev, ev, (exact_iff v).mp (standard K h) b]

end Blocks

open Blocks in
theorem spectrum (M : AddSubmonoid ℕ) :
    ∃ (α β : Type) (_ : Finite α) (_ : Finite β) (L R : β → Term α),
      ∀ (K : Type) [Field K] (d : ℕ) [NeZero d],
        (∃ v : α → Module.End K (Fin d → K), Realizes L R 0 v) ↔ d ∈ M := by
  obtain ⟨S, hS, hf⟩ := (M.fg_iff).mp (Nat.addSubmonoid_fg M)
  let s := hf.toFinset
  have eq : AddSubmonoid.closure (s : Set ℕ) = M := by simpa [s] using hS
  refine ⟨Var s, Eqn s, inferInstance, inferInstance, lhs, rhs, ?_⟩
  intro K _ d _
  rw [← eq]
  constructor
  · rintro ⟨v, hv⟩
    simpa using necessary v hv
  · intro hd
    apply sufficient
    simpa using hd

end ComponentCosts
