import Entropic.Diagonal
import Entropic.Kernel

namespace Entropic.Kernel
open Finset
open scoped RealInnerProductSpace
noncomputable section

variable {X : Type} [Fintype X] (Q : Kernel X)

/-- The orthogonal complement of constants, in Euclidean coordinates. -/
def centered (X : Type) [Fintype X] : Submodule ℝ (EuclideanSpace ℝ X) where
  carrier := {f | Entropic.mass f.ofLp = 0}
  zero_mem' := by simp [Entropic.mass]
  add_mem' := by
    intro f g hf hg
    change Entropic.mass f.ofLp = 0 at hf
    change Entropic.mass g.ofLp = 0 at hg
    simp [Entropic.mass, sum_add_distrib] at hf hg ⊢
    exact add_eq_zero_iff_eq_neg.mpr (by simp [hf, hg])
  smul_mem' := by
    intro c f hf
    change Entropic.mass f.ofLp = 0 at hf
    simp [Entropic.mass, ← mul_sum] at hf ⊢
    simp [hf]

def restricted : centered X →ₗ[ℝ] centered X where
  toFun f := ⟨WithLp.toLp 2 (Q.act f.val.ofLp), (Q.mass _).trans f.property⟩
  map_add' f g := by
    apply Subtype.ext
    ext x
    simp [act, mul_add, sum_add_distrib]
  map_smul' c f := by
    apply Subtype.ext
    ext x
    simp [act, mul_sum, mul_left_comm c]

theorem centered_inner (x y : centered X) : ⟪x, y⟫ = ip x.val.ofLp y.val.ofLp := by
  change ⟪x.val, y.val⟫ = _
  simp [PiLp.inner_apply, mul_comm, ip]

theorem symmetric_restricted : Q.restricted.IsSymmetric := by
  intro f g
  rw [centered_inner, centered_inner]
  change ip (Q.act f.val.ofLp) g.val.ofLp = ip f.val.ofLp (Q.act g.val.ofLp)
  simp only [ip, act, sum_mul, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by rw [Q.sym]; ring

/-- Test the eigenvalue predicate only on nonzero mean-zero eigenvectors. -/
def EigenBound (P : ℝ → Prop) : Prop :=
  ∀ μ : ℝ, ∀ f : X → ℝ, f ≠ 0 → Entropic.mass f = 0 → Q.act f = μ • f → P μ

theorem restricted_bound {Q : Kernel X} {P : ℝ → Prop} (h : Q.EigenBound P)
    (μ : ℝ) (f : centered X) (hne : f ≠ 0) (heq : Q.restricted f = μ • f) : P μ := by
  apply h μ f.val.ofLp _ f.property
  · exact congrArg (fun g : centered X => g.val.ofLp) heq
  intro hf
  apply hne
  apply Subtype.ext
  exact congrArg (WithLp.toLp 2) hf

theorem absolute_of_eigenvalues {Q : Kernel X} {r : ℝ}
    (h : Q.EigenBound (fun μ => |μ| ≤ r)) (f : X → ℝ) (hf : Entropic.mass f = 0) :
    ip (Q.act f) (Q.act f) ≤ r ^ 2 * ip f f := by
  have a := diagonal_absolute Q.symmetric_restricted (restricted_bound h) ⟨WithLp.toLp 2 f, hf⟩
  rw [centered_inner, centered_inner] at a
  exact a

theorem upper_of_eigenvalues {Q : Kernel X} {r : ℝ}
    (h : Q.EigenBound (fun μ => μ ≤ r)) (f : X → ℝ) (hf : Entropic.mass f = 0) :
    ip f (Q.act f) ≤ r * ip f f := by
  have a := diagonal_upper Q.symmetric_restricted (restricted_bound h) ⟨WithLp.toLp 2 f, hf⟩
  rw [centered_inner, centered_inner] at a
  exact a

end
end Entropic.Kernel
