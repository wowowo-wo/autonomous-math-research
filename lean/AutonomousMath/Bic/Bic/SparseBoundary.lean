import Bic.PackingTracks
import Bic.RoughBoundary

/-! # Boundary invariance and the full visual closure under the growth hypothesis -/
noncomputable section
namespace Bic.Rank.Radial
variable {X Y : Type*} [MetricSpace X] [MetricSpace Y]
  {o : X} {p z : Y} {F : X → Y} {G : Y → X} {e d c : ℝ}
  {A : Radial X o} {B : Radial Y p}

lemma Tracks.inverse (h : A.Tracks B F) (hf : Rough F e) (_hg : Rough G d)
    (hc : ∀ y, dist (F (G y)) y ≤ c) :
    B.Tracks A G := by
  intro ε hε
  obtain ⟨R,hR,ht⟩ := h (ε/2) (by linarith)
  refine ⟨max R (2*(e+3*c)/ε),by positivity,?_⟩
  intro t h₀ y
  obtain ⟨hs,hu⟩ := max_le_iff.mp h₀
  have hv := hf.ge (G (B.path y t)) (A.path (G y) t)
  have hw := ht t hs (G y)
  rw [dist_comm] at hw
  have hx := B.projection t (F (G y)) y
  rw [dist_comm] at hx
  linarith only [hv,hw,hx,hc y,hc (B.path y t),(div_le_iff₀ hε).mp hu,
    dist_triangle4 (F (G (B.path y t))) (B.path y t) (B.path (F (G y)) t) (F (A.path (G y) t))]

variable [CompleteSpace X] [CompleteSpace Y]

theorem sparse_boundary (A : Radial X o) (B : Radial Y p) (hf : Rough F e)
    (hs : (∃ w : X, Sparse w ∧ Hyperconvex X) ∨ (∃ w : Y, Sparse w ∧ Hyperconvex Y)) :
    ∃ φ : A.Boundary ≃ᵤ B.Boundary, ∀ v : A.Boundary, ∀ w : B.Boundary,
      φ v = w ↔ Follows F v.val w.val := by
  obtain ⟨G,hg,hfg,hgf⟩ := hf.inverse
  have h : A.Tracks B F := by
    rcases hs with ⟨w,hw,hx⟩|⟨w,hw,hy⟩
    · exact (B.sparse_tracks A hw hx hg).inverse hg hf hgf
    · exact A.sparse_tracks B hw hy hf
  have k := h.inverse hf hg hfg
  refine ⟨{ toFun := h.boundary hf
            invFun := k.boundary hg
            left_inv := h.boundary_inverse k hf hg hgf
            right_inv := k.boundary_inverse h hg hf hfg
            uniformContinuous_toFun := h.boundary_uniform hf
            uniformContinuous_invFun := k.boundary_uniform hg },?_⟩
  intro v w
  exact ⟨fun hw => hw ▸ h.follows hf v.val,h.boundary_unique hf v⟩

variable {o' u : X}

/-- The identity extends uniquely between the visual closures, with any
choice of basepoints. The packing hypothesis is required at only one center. -/
theorem sparse_closure (hc : Hyperconvex X) (hs : Sparse u) (A : Radial X o)
    (D : Radial X o') :
    ∃ φ : A.Visual ≃ᵤ D.Visual, (∀ x, φ (A.point x) = D.point x) ∧
      ∀ f : A.Visual → D.Visual, Continuous f → (∀ x, f (A.point x) = D.point x) → f = φ := by
  have h := (A.sparse_tracks D hs hc (Rough.id X)).compatible (Rough.id X)
  have k := (D.sparse_tracks A hs hc (Rough.id X)).compatible (Rough.id X)
  let φ := h.equiv k uniformContinuous_id uniformContinuous_id (fun _ => rfl) (fun _ => rfl)
  exact ⟨φ,h.point,fun _ hf hp => h.unique uniformContinuous_id hf hp⟩

end Bic.Rank.Radial
