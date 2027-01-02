import Bic.Identity

/-! # The boundary and the map on the whole visual closure -/
noncomputable section
namespace Bic.Rank
variable {X Y : Type*} [MetricSpace X] [MetricSpace Y] {o : X} {p : Y} {F : X → Y} {e : ℝ}

/-- The growth branch needs only equilateral sets and ball intersections. -/
def Controlled (X : Type*) [MetricSpace X] : Prop :=
  (∃ n : ℕ, ∃ δ : ℝ, 0 ≤ δ ∧ JL X (n+1) δ) ∨
    (Hyperconvex X ∧ ∃ z : X, Sparse z)

theorem Controlled.tracks (h : Controlled Y) (hf : Rough F e) (A : Radial X o) (B : Radial Y p) :
    A.Tracks B F := by
  rcases h with ⟨n,δ,hd,hh⟩|⟨hc,z,hs⟩
  · exact A.tracks B hh hd hf
  · exact A.sparse_tracks B hs hc hf

open Radial

/-- Continuous at every boundary point, including with respect to sequences
from the interior. The rough isometry itself need not be continuous. -/
theorem boundary_invariance [CompleteSpace X] [CompleteSpace Y]
    (A : Radial X o) (B : Radial Y p) (hf : Rough F e) (hh : Controlled X ∨ Controlled Y) :
    ∃ (φ : A.Boundary ≃ᵤ B.Boundary) (f : A.Visual → B.Visual),
      (∀ x, f (A.point x) = B.point (F x)) ∧
      (∀ v : A.Boundary, ContinuousAt f v.val ∧ f v.val = (φ v).val) ∧
      (∀ v : A.Boundary, ∀ w : B.Boundary, φ v = w ↔ Follows F v.val w.val) ∧
      ∀ v w, asymptotic (φ v) (φ w) = asymptotic v w := by
  obtain ⟨G,hg,hfg,hgf⟩ := hf.inverse
  have h : A.Tracks B F := by
    rcases hh with hx|hy
    · exact (hx.tracks hg B A).inverse hg hf hgf
    · exact hy.tracks hf A B
  have k := h.inverse hf hg hfg
  let φ : A.Boundary ≃ᵤ B.Boundary :=
    { toFun := h.boundary hf
      invFun := k.boundary hg
      left_inv := h.boundary_inverse k hf hg hgf
      right_inv := k.boundary_inverse h hg hf hfg
      uniformContinuous_toFun := h.boundary_uniform hf
      uniformContinuous_invFun := k.boundary_uniform hg }
  refine ⟨φ,(h.compatible hf).lift,(h.compatible hf).point,
    fun v => ⟨(h.compatible hf).atInfinity hf v.property,rfl⟩,?_,?_⟩
  · intro v w
    exact ⟨fun hw => hw ▸ h.follows hf v.val,h.boundary_unique hf v⟩
  · intro v w
    exact (asymptotic_preserved (v := v) (w := w) (v' := φ v) (w' := φ w)
      hf (h.follows hf v.val) (h.follows hf w.val)).symm

end Bic.Rank
