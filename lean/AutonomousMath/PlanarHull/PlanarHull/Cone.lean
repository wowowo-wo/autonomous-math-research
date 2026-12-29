import PlanarHull.ConeCoordinates
import Mathlib.Topology.MetricSpace.Isometry
import Mathlib.Topology.MetricSpace.Pseudo.Constructions

/-! # Every cone of the original grid vertices is the maximum-norm plane -/

namespace PlanarHull
noncomputable section
open Filter Topology

variable {ω : ℕ → ℝ} {w : ℤ → ℕ} {D : ConeData Pt}

namespace Coordinates

def rotate (x y : ℝ) : ℝ × ℝ := (x + y, x - y)

theorem rotate_dist (x y u v : ℝ) :
    Dist.dist (rotate x y) (rotate u v) = |x-u| + |y-v| := by
  rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
  simp only [rotate]
  apply le_antisymm
  · rw [max_le_iff,abs_le,abs_le]
    have hx := abs_le.mp (le_refl |x-u|)
    have hy := abs_le.mp (le_refl |y-v|)
    exact ⟨⟨by linarith, by linarith⟩,⟨by linarith, by linarith⟩⟩
  · have a := le_max_left |(x+y) - (u+v)| |(x-y) - (u-v)|
    have b := le_max_right |(x+y) - (u+v)| |(x-y) - (u-v)|
    rw [abs_le] at a b
    rcases abs_choice (x-u) with hx|hx <;>
      rcases abs_choice (y-v) with hy|hy <;> rw [hx,hy] <;> linarith

def image (p : Point w D) : ℝ × ℝ := rotate (coord p Prod.fst) (coord p Prod.snd)

theorem image_isometry
    (sub : Tendsto (fun k : ℕ => ω k / (k:ℝ)) atTop (𝓝 0))
    (upper : ∀ p q : Pt, dist w p q ≤ (man p q : ℝ) + 1 + ω (man p q)) (D : ConeData Pt) :
    Isometry (image : Point w D → ℝ × ℝ) := by
  refine isometry_iff_dist_eq.mpr fun p q => ?_
  rw [image,image,rotate_dist]
  exact tendsto_nhds_unique ((located p).limit (located q) sub upper) (p.dist_limit q)

theorem image_onto
    (sub : Tendsto (fun k : ℕ => ω k / (k:ℝ)) atTop (𝓝 0))
    (upper : ∀ p q : Pt, dist w p q ≤ (man p q : ℝ) + 1 + ω (man p q)) (D : ConeData Pt) :
    Function.Surjective (image : Point w D → ℝ × ℝ) := by
  rintro ⟨a,b⟩
  obtain ⟨p,hp⟩ := realize sub upper D ((a+b)/2) ((a-b)/2)
  refine ⟨p,?_⟩
  unfold image coord
  rw [hp.fst.limUnder_eq,hp.snd.limUnder_eq]
  exact Prod.ext (by dsimp [rotate]; linarith) (by dsimp [rotate]; linarith)

end Coordinates

/-- The limit of the two rescaled displacements, followed by sum and
difference, realizes an isometric bijection. Basepoints may move arbitrarily. -/
theorem cone_plane
    (sub : Tendsto (fun k : ℕ => ω k / (k:ℝ)) atTop (𝓝 0))
    (upper : ∀ p q : Pt, dist w p q ≤ (man p q : ℝ) + 1 + ω (man p q))
    (D : ConeData Pt) : Nonempty (AsymptoticCone (gridMetric w) D ≃ᵢ (ℝ × ℝ)) := by
  have iso := Coordinates.image_isometry sub upper D
  let f : AsymptoticCone (gridMetric w) D → ℝ × ℝ :=
    SeparationQuotient.lift Coordinates.image fun p q h =>
      dist_eq_zero.mp ((iso.dist_eq p q).trans h.dist_eq_zero)
  have hi : Isometry f := isometry_iff_dist_eq.mpr
    (SeparationQuotient.surjective_mk.forall₂.2 fun p q => iso.dist_eq p q)
  have onto : Function.Surjective f := by
    intro z
    obtain ⟨p,hp⟩ := Coordinates.image_onto sub upper D z
    exact ⟨SeparationQuotient.mk p,hp⟩
  exact ⟨⟨Equiv.ofBijective f ⟨hi.injective,onto⟩,hi⟩⟩

end
end PlanarHull
