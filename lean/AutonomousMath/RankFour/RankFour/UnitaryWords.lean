import RankFour.SignedShift
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! The finite-dimensional signed shift is an isometry for the usual
Euclidean or Hermitian product. -/

namespace RankFour.Signed

open Module
open scoped InnerProductSpace

variable (K E : Type) [RCLike K] [NormedAddCommGroup E] [InnerProductSpace K E]

def isometries : Subgroup (End K E)ˣ where
  carrier := {U | ∀ x y, ⟪U.val x, U.val y⟫_K = ⟪x, y⟫_K}
  one_mem' := fun _ _ => rfl
  mul_mem' := by
    intro U V hu hv x y
    exact (hu (V.val x) (V.val y)).trans (hv x y)
  inv_mem' := by
    intro U hu x y
    have h := hu (U⁻¹.val x) (U⁻¹.val y)
    rw [← mul_apply_eq_comp, ← mul_apply_eq_comp U.val, Units.mul_inv, one_apply_eq_self,
      one_apply_eq_self] at h
    exact h.symm

theorem neg_one_mem : (-1 : (End K E)ˣ) ∈ isometries K E := by
  intro x y
  change ⟪-x,-y⟫_K = _
  rw [inner_neg_left, inner_neg_right, neg_neg]

/-- Use the ℓ² norm on the same coordinate space as the algebraic compiler. -/
noncomputable abbrev euclid (d : ℕ) :
    (Fin d → K) ≃ₗ[K] EuclideanSpace K (Fin d) :=
  (WithLp.linearEquiv 2 K (Fin d → K)).symm

noncomputable def unitary (d : ℕ) : Subgroup (End K (Fin d → K))ˣ :=
  let f := euclid K d
  letI := NormedAddCommGroup.induced _ _ f f.injective
  letI := InnerProductSpace.induced f
  isometries K (Fin d → K)

theorem unitary_iff {d : ℕ} (T : (End K (Fin d → K))ˣ) :
    T ∈ unitary K d ↔ ∀ x y, ∑ i, ⟪T.val x i, T.val y i⟫_K = ∑ i, ⟪x i, y i⟫_K :=
  Iff.rfl

variable (d : ℕ)

theorem unitary_neg : (-1 : (End K (Fin d → K))ˣ) ∈ unitary K d := by
  rw [unitary_iff]
  intro x y
  change ∑ i, ⟪-x i,-y i⟫_K = _
  simp only [inner_neg_left, inner_neg_right, neg_neg]

theorem perm_mem (p q : Fin d → Fin d) (h : ∀ i, q (p i) = i) :
    perm p q h ∈ unitary K d := by
  rw [unitary_iff]
  intro x y
  have inj : Function.Injective p := Function.LeftInverse.injective (g := q) h
  exact Fintype.sum_bijective p (Finite.injective_iff_bijective.mp inj)
    _ _ (fun _ => rfl)

theorem cycle_mem : cycle ∈ unitary K d := perm_mem K d _ _ _

theorem reorder_mem : reorder ∈ unitary K d := perm_mem K d _ _ _

theorem signs_mem : signs ∈ unitary K d := by
  rw [unitary_iff]
  intro x y
  apply Finset.sum_congr rfl
  intro i _
  change ⟪alt x i,alt y i⟫_K = _
  rw [alt_apply, alt_apply]
  split <;> simp only [inner_neg_left, inner_neg_right, neg_neg]

end RankFour.Signed
