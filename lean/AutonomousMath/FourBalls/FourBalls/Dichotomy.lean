import FourBalls.Retract
import FourBalls.Cone

/-! # The cone criterion for the four-ball error -/


namespace FourBalls
noncomputable section


open scoped ENNReal
variable {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]

/-- One extreme tetrahedron already obstructs exact four-ball intersection. -/
theorem no_tetrahedron (hit : Four Y 0) (F : ℝ → ℝ → ℝ → Y)
    (iso : ∀ x y z u v w, dist (F x y z) (F u v w) = |x-u| + |y-v| + |z-w|) :
    radius (F (-1) (-1) (-1)) (F (-1) 1 1) (F 1 (-1) 1) (F 1 1 (-1)) ≤ 2 := by
  obtain ⟨x,m⟩ := hit (F (-1) (-1) (-1)) (F (-1) 1 1) (F 1 (-1) 1) (F 1 1 (-1))
    2 2 2 2 (by constructor <;> norm_num [iso])
  exact defect_le (x := x) (by norm_num) (by
    constructor <;> linarith only [m.xa,m.xb,m.xc,m.xd])

theorem cone_iff (fin : D₃ X ≠ ⊤) :
    D₄ X = ⊤ ↔ ∃ D : ConeData X, Nonempty (Flat (AsymptoticCone D)) := by
  refine ⟨flat_in_cone fin,?_⟩
  rintro ⟨D,⟨A⟩⟩
  by_contra h
  have q := no_tetrahedron (four_in_cone h D) A.F A.iso
  have e := A.even 0 0 0 1 (by norm_num)
  norm_num at e
  linarith

end
end FourBalls
