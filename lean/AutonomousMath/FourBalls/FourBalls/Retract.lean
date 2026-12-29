import FourBalls.ConeSpace
import FourBalls.Diameter

/-! # Projecting four distance coordinates and measuring even corners -/


namespace FourBalls
noncomputable section


namespace Flat
variable {Y : Type*} [PseudoMetricSpace Y] (A : Flat Y)

def retract (p : Y) := A.F
    ((A.w₁ p + A.w₂ p - A.w₃ p - A.w₄ p)/4)
    ((A.w₁ p + A.w₃ p - A.w₂ p - A.w₄ p)/4)
    ((A.w₁ p + A.w₄ p - A.w₂ p - A.w₃ p)/4)

theorem fixed (x y z : ℝ) : A.retract (A.F x y z) = A.F x y z := by
  simp only [retract,A.val₁,A.val₂,A.val₃,A.val₄]
  congr 1 <;> linarith

theorem lipschitz (p q : Y) : dist (A.retract p) (A.retract q) ≤ 3/2 * dist p q := by
  obtain ⟨l₁,r₁⟩ := abs_le.mp (A.lip₁ p q)
  obtain ⟨l₂,r₂⟩ := abs_le.mp (A.lip₂ p q)
  obtain ⟨l₃,r₃⟩ := abs_le.mp (A.lip₃ p q)
  obtain ⟨l₄,r₄⟩ := abs_le.mp (A.lip₄ p q)
  rw [retract,retract,A.iso]
  simp only [abs_eq_max_neg, ← max_add_add_left, ← max_add_add_right, max_le_iff]
  repeat' apply And.intro
  all_goals linarith

theorem rectangle (x y z r s t : ℝ) (nn : 0 ≤ r) (ns : 0 ≤ s) (nt : 0 ≤ t) :
    radius (A.F (x-r) (y-s) (z-t)) (A.F (x-r) (y+s) (z+t))
      (A.F (x+r) (y-s) (z+t)) (A.F (x+r) (y+s) (z-t)) = r+s+t := by
  apply le_antisymm
  · refine defect_le (x := A.F x y z) (by linarith) ?_
    constructor <;> rw [A.iso] <;>
      simp only [sub_sub_cancel,sub_add_cancel_left,abs_neg,abs_of_nonneg nn,abs_of_nonneg ns,abs_of_nonneg nt] <;> linarith
  · suffices q : ∀ p, 4*(r+s+t) ≤ sumDist (A.F (x-r) (y-s) (z-t)) (A.F (x-r) (y+s) (z+t))
        (A.F (x+r) (y-s) (z+t)) (A.F (x+r) (y+s) (z-t)) p from by
      linarith only [diameter_sum q]
    intro p
    have a := (abs_le.mp (A.lip₁ p (A.F (x-r) (y-s) (z-t)))).2
    have b := (abs_le.mp (A.lip₂ p (A.F (x-r) (y+s) (z+t)))).2
    have c := (abs_le.mp (A.lip₃ p (A.F (x+r) (y-s) (z+t)))).2
    have d := (abs_le.mp (A.lip₄ p (A.F (x+r) (y+s) (z-t)))).2
    rw [A.val₁] at a
    rw [A.val₂] at b
    rw [A.val₃] at c
    rw [A.val₄] at d
    unfold sumDist
    linarith [A.sum p]
theorem even (x y z r : ℝ) (nn : 0 ≤ r) :
    radius (A.F (x-r) (y-r) (z-r)) (A.F (x-r) (y+r) (z+r))
      (A.F (x+r) (y-r) (z+r)) (A.F (x+r) (y+r) (z-r)) = 3*r := by
  have h := A.rectangle x y z r r r nn nn nn
  linarith
end Flat

end
end FourBalls
