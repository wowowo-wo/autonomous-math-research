import Multicoloring.Minrank
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Orthogonal

namespace Multicoloring.Signed
noncomputable abbrev euclid (K : Type) [RCLike K] (d : ℕ) :
    (Fin d → K) ≃ₗ[K] EuclideanSpace K (Fin d) :=
  (WithLp.linearEquiv 2 K (Fin d → K)).symm
end Multicoloring.Signed

namespace Multicoloring.Wiring
open Module
open scoped InnerProductSpace

variable {ι : Type} {U : ι → Set ι}
  {K V : Type} [RCLike K] [NormedAddCommGroup V] [InnerProductSpace K V]
  {d : ℕ}

def Ortho (K : Type) [RCLike K] {J : Type} (U : J → Set J) (d n : ℕ) : Prop :=
  ∃ (V : Type) (_ : NormedAddCommGroup V) (_ : InnerProductSpace K V)
    (_ : FiniteDimensional K V) (S : J → Submodule K V),
    finrank K V = n ∧ (∀ i, finrank K (S i) = d) ∧
    ∀ i j, j ∈ U i → ∀ x ∈ S i, ∀ y ∈ S j, ⟪x,y⟫_K = 0

theorem of_orthogonality {S : ι → Submodule K V}
    (rank : ∀ i, finrank K (S i) = d)
    (orth : ∀ i j, j ∈ U i → ∀ x ∈ S i, ∀ y ∈ S j, ⟪x,y⟫_K = 0) :
    Fits (Single U) d S := by
  refine ⟨rank,?_⟩
  rintro i W (rfl : W = U i)
  have sub : (⨆ j ∈ U i, S j) ≤ (S i).orthogonal := by
    refine iSup_le fun j => iSup_le fun hj => ?_
    exact fun y hy => (Submodule.mem_orthogonal _ _).mpr
      fun x hx => orth _ _ hj x hx y hy
  apply Submodule.disjoint_def.mpr
  exact fun x hx hy => (inner_self_eq_zero (𝕜 := K)).mp
    ((Submodule.mem_orthogonal _ _).mp (sub hy) x hx)

end Multicoloring.Wiring
