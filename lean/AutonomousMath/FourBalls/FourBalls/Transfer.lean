import FourBalls.TransferStep

/-! # Compatible radii with the same total require nearly the same error -/

namespace FourBalls
open Transfer

variable {X : Type*} [PseudoMetricSpace X] {a b c d x : X}
  {p q r s p' q' r' s' h e : ℝ}

/-- Change the three sums at the first center, one at a time. Each step
leaves the other two sums fixed, as well as the total. -/
theorem transfer (tri : Triple X h) (hh : 0 ≤ h) (he : 0 ≤ e)
    (v : Compatible a b c d p q r s) (w : Compatible a b c d p' q' r' s')
    (eq : p + q + r + s = p' + q' + r' + s') (hit : Meets a b c d p q r s x e) :
    ∃ y, Meets a b c d p' q' r' s' y (e + 3 * h) := by
  have start : Stage a b c d p q r s e :=
    ⟨v.ab, v.ac, v.ad, v.bc, v.bd, v.cd, fun _ _ _ _ => ⟨x,hit⟩⟩
  let u := (p + q - p' - q') / 2
  let z := (p + r - p' - r') / 2
  let t := (p + s - p' - s') / 2
  have first := step tri he start u rfl rfl rfl rfl
    (by unfold u; linarith [w.ab]) (by unfold u; linarith [w.cd])
  have second := step tri (add_nonneg he hh) first.swap23 z rfl rfl rfl rfl
    (by unfold z; linarith [w.ac]) (by unfold z; linarith [w.bd])
  have cb : dist c b ≤ r' + q' := by rw [dist_comm, add_comm]; exact w.bc
  have last := step tri (add_nonneg (add_nonneg he hh) hh) second.swap23.swap24 t
    (P := p') (Q := s') (R := r') (S := q')
    (by unfold u z t; linarith) (by unfold u z t; linarith)
    (by unfold u z t; linarith) (by unfold u z t; linarith) w.ad cb
  rw [show e + 3 * h = e + h + h + h by linarith]
  exact last.swap24.center w.p0 w.q0 w.r0 w.s0

end FourBalls
