import ComponentCosts.TestSystems

/-! A full system of matrix units at its own width detects scalar solutions. -/
namespace ComponentCosts.Systems

open Module Slots
open scoped Classical

variable {α β K L : Type} [Field K] [Field L] {d : ℕ}

def UnitsAt (u : Fin d → Fin d → Rep K d) : Prop :=
  (∑ i, u i i) = 1 ∧ ∀ i j k l, u i j * u k l = if j = k then u i l else 0

noncomputable def standard (K : Type) [Field K] (d : ℕ) (i j : Fin d) : Rep K d :=
  Matrix.toLinAlgEquiv' (Matrix.single i j 1)

theorem standard_units (K : Type) [Field K] (d : ℕ) : UnitsAt (standard K d) := by
  unfold UnitsAt standard
  constructor
  · rw [← map_sum, Matrix.sum_single_one, map_one]
  intro i j k l
  rw [← map_mul]
  by_cases eq : j = k
  · subst k
    rw [Matrix.single_mul_single_same, one_mul, ite_eq_left rfl]
  · rw [Matrix.single_mul_single_of_ne _ _ _ _ eq, map_zero, ite_eq_right eq]

theorem scalar_of_commuting (hd : 0 < d) {u : Fin d → Fin d → Rep K d}
    (hu : UnitsAt u) (f : Rep K d) (h : ∀ i j, f * u i j = u i j * f) :
    ∃ r : K, f = algebraMap K (Rep K d) r := by
  let : NeZero d := ⟨hd.ne'⟩
  obtain ⟨i,x,hx⟩ : ∃ i x, u i i x ≠ 0 := by
    by_contra! none
    have zero : ∀ i, u i i = 0 := fun j => LinearMap.ext (none j)
    exact one_ne_zero (hu.1.symm.trans (by simp [zero]))
  let w : Fin d → (Fin d → K) := fun j => u j i x
  have act (j k : Fin d) : u i j (w k) = if j = k then w i else 0 := by
    change (u i j * u k i) x = _
    rw [hu.2]
    split <;> rfl
  have independent : LinearIndependent K w := by
    apply Fintype.linearIndependent_iff.mpr
    intro g eq j
    have p := congrArg (fun y => u i j y) eq
    change u i j (∑ k, g k • w k) = u i j 0 at p
    rw [map_sum, Finset.sum_eq_single j, map_zero, map_smul, act, ite_eq_left rfl] at p
    · exact (smul_eq_zero.mp p).resolve_right hx
    · intro k _ ne
      rw [map_smul, act, ite_eq_right ne.symm, smul_zero]
    · simp
  let b := Basis.mk independent (independent.span_eq_top_of_card_eq_finrank (by simp)).ge
  have bw (j : Fin d) : b j = w j := Basis.mk_apply _ _ j
  have row (y : Fin d → K) : u i i y = b.repr y i • w i := by
    refine (congrArg (u i i) (b.sum_repr y).symm).trans ?_
    rw [map_sum, Finset.sum_eq_single i, map_smul, bw, act, ite_eq_left rfl]
    · intro k _ ne
      rw [map_smul, bw, act, ite_eq_right ne.symm, smul_zero]
    · simp
  have comm (j k : Fin d) (y : Fin d → K) : f (u j k y) = u j k (f y) :=
    LinearMap.congr_fun (h j k) y
  refine ⟨b.repr (f x) i, b.ext fun j => ?_⟩
  have back : u j i (w i) = w j := by
    change (u j i * u i i) x = _
    rw [hu.2, ite_eq_left rfl]
  rw [bw, Algebra.algebraMap_eq_smul_one, LinearMap.smul_apply, one_apply_eq_self,
    ← back, comm, show f (w i) = b.repr (f x) i • w i from
      (comm i i x).trans (row (f x)), map_smul]

end ComponentCosts.Systems
