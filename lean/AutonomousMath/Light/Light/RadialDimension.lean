import Light.RadialCriterion
import Mathlib.Analysis.InnerProductSpace.PiL2

namespace Light
open Filter

def AdmitsLightMap (X : Type*) [MetricSpace X] (n : ℕ) : Prop :=
  ∃ f : X → EuclideanSpace ℝ (Fin n), (∃ K, LipschitzWith K f) ∧ ∃ C, Controls f C

variable {X : Type*} [MetricSpace X] [Nontrivial X]

theorem lipschitz_dimension_one (g : Interpolates X) (h : UniformRadial X) :
    IsLeast {n | AdmitsLightMap X n} 1 := by
  constructor
  · obtain ⟨C,_,hc⟩ := h
    obtain ⟨o⟩ := (inferInstance : Nonempty X)
    let e := (OrthonormalBasis.singleton (Fin 1) ℝ).repr
    refine ⟨e ∘ dist o, ⟨1, ?_⟩, C, ?_⟩
    · apply LipschitzWith.of_dist_le_mul
      intro x y
      exact (e.isometry.dist_eq (dist o x) (dist o y)).le.trans ((hc o).1.dist_le_mul x y)
    intro r hr E hE p q ch
    exact (hc o).2 r hr (e ⁻¹' E) (fun x hx y hy => by
      rw [← e.isometry.dist_eq x y]
      exact hE _ hx _ hy) p q ch
  · intro n hn
    cases n with
    | zero =>
      obtain ⟨f,_,C,hf⟩ := hn
      exact (no_zero_dimensional_target g f C hf).elim
    | succ n => exact Nat.succ_pos _

theorem radial_dimension (g : Interpolates X)
    (hg : liminf (coverRatio X) atTop = 0) :
    IsLeast {n | AdmitsLightMap X n} 1 :=
  lipschitz_dimension_one g (radial_criterion g hg)

end Light
