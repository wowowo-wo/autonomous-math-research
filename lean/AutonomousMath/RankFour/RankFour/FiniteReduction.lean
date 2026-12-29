import Mathlib.RingTheory.Jacobson.Ring
import Mathlib.RingTheory.Ideal.Quotient.HasFiniteQuotients.Basic

/-! Reduction modulo a finite residue field, preserving a prescribed
nonzero element of a finitely generated integral domain. -/

namespace RankFour.Visible

private theorem int_jacobson : IsJacobsonRing ℤ := by
  apply isJacobsonRing_iff_prime_eq.mpr
  intro I hI
  by_cases h : I = ⊥
  · subst I
    rw [Ideal.jacobson_bot]
    apply eq_bot_iff.mpr
    intro x hx
    have := Int.isUnit_iff.mp (Ring.mem_jacobson_iff.mp hx 3)
    rw [Ideal.mem_bot]
    omega
  · have := Ring.HasFiniteQuotients.maximalOfPrime h
    exact Ideal.jacobson_eq_self_of_isMaximal

private theorem finite_residue {R : Type} [CommRing R] [Algebra.FiniteType ℤ R]
    (P : Ideal R) [P.IsMaximal] : Finite (R ⧸ P) := by
  let := Ideal.Quotient.field P
  have := int_jacobson
  have : Algebra.FiniteType ℤ (R ⧸ P) :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ ℤ P) Ideal.Quotient.mk_surjective
  have := finite_of_finite_type_of_isJacobsonRing ℤ (R ⧸ P)
  have nz : P.under ℤ ≠ ⊥ := by
    intro h
    apply Int.not_isField
    apply isField_of_isIntegral_of_isField _ (Field.toIsField (R ⧸ P))
    rw [RingHom.injective_iff_ker_eq_bot]
    refine Eq.trans ?_ h
    ext x
    rw [RingHom.mem_ker, Ideal.mem_under, ← Ideal.Quotient.mk_algebraMap,
      Ideal.Quotient.eq_zero_iff_mem]
  have := Ring.HasFiniteQuotients.finiteQuotient nz
  have : Module.Finite (ℤ ⧸ P.under ℤ) (R ⧸ P) :=
    Module.Finite.of_restrictScalars_finite ℤ _ _
  exact Module.finite_of_finite (ℤ ⧸ P.under ℤ)

theorem finite_reduction {R : Type} [CommRing R] [IsDomain R] [Algebra.FiniteType ℤ R]
    {x : R} (hx : x ≠ 0) :
    ∃ (k : Type) (_ : Field k) (_ : Finite k) (f : R →+* k), f x ≠ 0 := by
  classical
  have := int_jacobson
  have : IsJacobsonRing R := isJacobsonRing_of_finiteType (A := ℤ)
  have h : x ∉ Ideal.jacobson (⊥ : Ideal R) := by
    rw [isJacobsonRing_iff_prime_eq.mp ‹IsJacobsonRing R› ⊥ inferInstance, Ideal.mem_bot]
    exact hx
  rw [Ideal.jacobson, Ideal.mem_sInf] at h
  push Not at h
  obtain ⟨P, ⟨_,hP⟩, hxP⟩ := h
  exact ⟨R ⧸ P, Ideal.Quotient.field P, finite_residue P, Ideal.Quotient.mk P,
    fun z => hxP (Ideal.Quotient.eq_zero_iff_mem.mp z)⟩

end RankFour.Visible
