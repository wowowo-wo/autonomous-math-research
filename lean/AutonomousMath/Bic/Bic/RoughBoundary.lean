import Bic.BoundaryMap

/-! # A one-sided rank hypothesis for the visual boundary -/
noncomputable section
open Finset
namespace Bic.Rank

variable {X Y : Type*} [MetricSpace X] [MetricSpace Y]
variable {o : X} {p : Y} {F : X → Y} {e δ : ℝ} {k n : ℕ}

theorem JL.pullback (h : JL Y k δ) (hf : Rough F e) :
    JL X k (δ + Fintype.card (Label k) * e) := by
  intro x
  obtain ⟨π,hπ,h₁⟩ := h (F ∘ x)
  refine ⟨π,hπ,?_⟩
  simp only [Function.comp_apply] at h₁
  have h₂ := sum_le_sum (s := univ) fun i _ => hf.ge (x i) (x (flip k i))
  have h₃ := sum_le_sum (s := univ) fun i _ => hf.le (x i) (x (π i))
  simp only [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul] at h₂ h₃
  linarith only [h₁,h₂,h₃]

namespace Radial
variable [CompleteSpace X] [CompleteSpace Y]

/-- It is enough that one space, here the codomain, satisfy the rank hypothesis.
The characterized map is independent of changes in F by a bounded distance. -/
theorem boundary_equivalence (A : Radial X o) (B : Radial Y p)
    (h : JL Y (n+1) δ) (hd : 0 ≤ δ) (hf : Rough F e) :
    ∃ φ : A.Boundary ≃ᵤ B.Boundary, ∀ v : A.Boundary, ∀ w : B.Boundary,
      φ v = w ↔ Follows F v.val w.val :=
  rough_boundary A B (h.pullback hf) (add_nonneg hd (mul_nonneg (Nat.cast_nonneg _) hf.nonneg))
    h hd hf

variable {A : Radial X o} {B : Radial Y p}

omit [CompleteSpace X] [CompleteSpace Y] in
theorem boundary_close {G : X → Y} {c : ℝ} {φ ψ : A.Boundary ≃ᵤ B.Boundary}
    (hφ : ∀ v, Follows F v.val (φ v).val) (hψ : ∀ v, Follows G v.val (ψ v).val)
    (hc : ∀ x, dist (F x) (G x) ≤ c) : φ = ψ := by
  apply UniformEquiv.ext
  intro v
  exact Subtype.ext ((hφ v).unique ((hψ v).close hc) (φ v).property (ψ v).property)

end Radial
end Bic.Rank
