import RankFour.UnitaryWords

/-! Signed permutation matrices over all fields and for both projective models. -/

namespace RankFour.Visible

open Module
open scoped InnerProductSpace

variable (K : Type) [Field K]

def permRep (d : ℕ) : Equiv.Perm (Fin d) →* (End K (Fin d → K))ˣ where
  toFun σ := Signed.perm σ.symm σ (fun x => σ.apply_symm_apply x)
  map_one' := by
    apply Units.ext
    ext x i
    rfl
  map_mul' := by
    intro a b
    apply Units.ext
    ext x i
    rfl

variable {d : ℕ}

theorem permRep_apply (σ : Equiv.Perm (Fin d)) (x : Fin d → K) (i : Fin d) :
    (permRep K d σ).val x i = x (σ⁻¹ i) := rfl

private def diag (A : Finset (Fin d)) : End K (Fin d → K) :=
  LinearMap.pi fun i => if i ∈ A then -LinearMap.proj i else LinearMap.proj i

private theorem diag_apply (A : Finset (Fin d)) (x : Fin d → K) (i : Fin d) :
    diag K A x i = if i ∈ A then -x i else x i := by
  simp only [diag, LinearMap.pi_apply]
  split <;> rfl

def flip (A : Finset (Fin d)) : (End K (Fin d → K))ˣ :=
  have e : diag K A * diag K A = 1 := by
    apply LinearMap.ext
    intro x
    funext i
    change diag K A (diag K A x) i = x i
    rw [diag_apply, diag_apply]
    split <;> simp
  ⟨diag K A, diag K A, e, e⟩

theorem flip_apply (A : Finset (Fin d)) (x : Fin d → K) (i : Fin d) :
    (flip K A).val x i = if i ∈ A then -x i else x i := diag_apply K _ _ _

theorem flip_inv (A : Finset (Fin d)) : (flip K A)⁻¹ = flip K A := rfl

theorem permRep_mem (k : Type) [RCLike k] (σ : Equiv.Perm (Fin d)) :
    permRep k d σ ∈ Signed.unitary k d :=
  Signed.perm_mem k d σ.symm σ (fun x => σ.apply_symm_apply x)

theorem flip_mem (k : Type) [RCLike k] (A : Finset (Fin d)) :
    flip k A ∈ Signed.unitary k d := by
  rw [Signed.unitary_iff]
  intro x y
  apply Finset.sum_congr rfl
  intro i _
  rw [flip_apply, flip_apply]
  split <;> simp only [inner_neg_left, inner_neg_right, neg_neg]

end RankFour.Visible
