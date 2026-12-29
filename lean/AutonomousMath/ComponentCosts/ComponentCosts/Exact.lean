import Mathlib.LinearAlgebra.Trace

namespace ComponentCosts

variable {K E : Type} [Field K] [AddCommGroup E] [Module K E] [FiniteDimensional K E]

theorem traceObstruction (A B : Module.End K E) (h : A * B = 1 + B * A) :
    (Module.finrank K E : K) = 0 := by
  have t := congrArg (LinearMap.trace K E) h
  rw [map_add, LinearMap.trace_one, LinearMap.trace_mul_comm K A B] at t
  exact add_right_cancel (t.symm.trans (zero_add _).symm)

private def central (B : Module.End K E) : Submodule K (Module.End K E) where
  carrier := { X | X * B = B * X }
  zero_mem' := by simp
  add_mem' := by
    intro X Y (hx : X * B = B * X) (hy : Y * B = B * Y)
    change (X + Y) * B = B * (X + Y)
    rw [add_mul, mul_add, hx, hy]
  smul_mem' := by
    intro a X (hx : X * B = B * X)
    change (a • X) * B = B * (a • X)
    rw [smul_mul_assoc, mul_smul_comm, hx]

theorem commuteOfSquareConjugate (A A' B C : Module.End K E)
    (h₁ : A' * A = 1) (h₂ : A * (B * B) = B * A)
    (h₃ : C * (B * B) = (B * B) * C) : C * B = B * C := by
  have ha : A * A' = 1 := mul_eq_one_comm.mp h₁
  have hb : A' * B = (B * B) * A' := by
    calc
      _ = A' * (B * A) * A' := by rw [mul_assoc, mul_assoc, ha, mul_one]
      _ = _ := by rw [← h₂, ← mul_assoc, h₁, one_mul]
  let f : central (B * B) →ₗ[K] central B :=
    { toFun := fun X => ⟨A * X.val * A', by
        have hx : X.val * (B * B) = (B * B) * X.val := X.property
        change A * X.val * A' * B = B * (A * X.val * A')
        rw [mul_assoc, hb, ← mul_assoc, mul_assoc A, hx, ← mul_assoc A, h₂,
          mul_assoc B, mul_assoc B]⟩
      map_add' := by intros; apply Subtype.ext; simp [mul_add, add_mul]
      map_smul' := by intros; apply Subtype.ext; simp }
  have inj : Function.Injective f := by
    intro X Y h
    have hh : A * X.val * A' = A * Y.val * A' := congrArg Subtype.val h
    apply Subtype.ext
    have t := congrArg (fun Z => A' * (Z * A)) hh
    simpa only [mul_assoc, h₁, mul_one, ← mul_assoc A' A, one_mul] using t
  have le : central B ≤ central (B * B) := by
    intro X hx
    exact (show Commute X B from hx).mul_right hx
  have eq := Submodule.eq_of_le_of_finrank_le le
    (LinearMap.finrank_le_finrank_of_injective inj)
  show C ∈ central B
  rw [eq]
  exact h₃

theorem noExact [Nontrivial E] (A A' B C D : Module.End K E)
    (h₁ : A' * A = 1) (h₂ : A * (B * B) = B * A)
    (h₃ : C * (B * B) = (B * B) * C) (h₄ : D * (C * B) = 1 + D * (B * C)) :
    False := by
  rw [commuteOfSquareConjugate A A' B C h₁ h₂ h₃] at h₄
  exact one_ne_zero (add_right_cancel (h₄.symm.trans (zero_add _).symm))

/-- A cyclic shift and a weighted reverse shift realize the trace obstruction
on just the final basis vector. -/
theorem weylApproximation (K E : Type) [Field K] [AddCommGroup E] [Module K E]
    [FiniteDimensional K E] :
    ∃ A B : Module.End K E,
      Module.finrank K (LinearMap.range (A * B - (1 + B * A))) ≤ 1 ∧
      (A * B = 1 + B * A ↔ (Module.finrank K E : K) = 0) := by
  cases hd : Module.finrank K E with
  | zero =>
    have : Subsingleton E := Module.finrank_zero_iff.mp hd
    refine ⟨0, 0, ?_, ?_⟩
    · rw [Module.finrank_zero_iff.mpr (by infer_instance)]
      exact Nat.zero_le _
    · simp [Subsingleton.elim (1 : Module.End K E) 0]
  | succ n =>
    let b := Module.finBasisOfFinrankEq K E hd
    let A : Module.End K E := b.constr K fun i => (i.val : K) • b (i - 1)
    let B : Module.End K E := b.constr K fun i => b (i + 1)
    let v := -((n + 1 : ℕ) : K) • b (Fin.last n)
    have eq : A * B - (1 + B * A) = (b.coord (Fin.last n)).smulRight v := by
      apply b.ext
      intro i
      simp only [A, B, LinearMap.sub_apply, mul_apply_eq_comp, LinearMap.add_apply,
        one_apply_eq_self, Module.Basis.constr_basis, map_smul, add_sub_cancel_right,
        sub_add_cancel, Fin.val_add_one, LinearMap.smulRight_apply, Module.Basis.coord_apply,
        Module.Basis.repr_self, Finsupp.single_apply]
      by_cases h : i = Fin.last n
      · subst i
        simp [v, add_smul, add_comm]
      · simp [h, add_smul, add_comm]
    refine ⟨A, B, ?_, ?_⟩
    · rw [eq]
      have le : LinearMap.range ((b.coord (Fin.last n)).smulRight v) ≤
          Submodule.span K {v} := by
        rintro _ ⟨x, rfl⟩
        exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton v))
      exact (Submodule.finrank_mono le).trans (by simpa using finrank_span_le_card (R := K) ({v} : Set E))
    · constructor
      · intro h
        rw [← hd]
        exact traceObstruction A B h
      · intro h
        rw [← sub_eq_zero, eq]
        ext x
        simp [v, h]

end ComponentCosts
