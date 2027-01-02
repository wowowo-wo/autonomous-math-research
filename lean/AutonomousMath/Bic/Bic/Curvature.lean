import Bic.Quadratic
import Bic.Support

/-! # Tangent estimate for two parabolas with small slopes -/
noncomputable section
namespace Bic.Sector

set_option maxHeartbeats 1500000
theorem active_support {a b r s : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hr : 0 ≤ r) (hs : 0 ≤ s)
    (ha' : 100*(a*r) ≤ 1) (hb' : 100*(b*s) ≤ 1)
    (hz : 0 < a*r^2-b*s^2)
    (hv : |r-s| < cost (r-s) (a*r^2-b*s^2)) (p k : ℝ) (hne : p ≠ 0 ∨ k ≠ 0) :
    ∃ m δ : ℝ, 0 < δ ∧ ∀ u : ℝ, |u| < δ →
      cost (r-s) (a*r^2-b*s^2) + m*u ≤
        cost ((r+u*p)-(s+u*k)) (a*(r+u*p)^2-b*(s+u*k)^2) := by
  let z := a*r^2-b*s^2
  let d := r-s
  let g := ell d z
  have hact : |d| < g := lt_of_not_ge (fun h => hv.not_ge (max_le le_rfl h))
  have hg := (abs_nonneg d).trans_lt hact
  let U := z-2*a*r*d
  let V := z-2*b*s*d
  obtain ⟨hd,hap⟩ := det_bound ha hb hr hs ha' hb' rfl hz (ell_sq d z) hact
  have eid : a*V^2-b*U^2 = (a-b)*z^2 := by dsimp [U,V,d,z]; ring
  have hp := pos_matrix hap (show 0 < 8*z*g^2 by have : 0 < z := hz; positivity)
    (show 8*z*g^2*a*b < a*V^2-b*U^2 by rw [eid]; exact hd) p k hne
  have eq : U*p - V*k = z*(p-k)-d*(2*a*r*p-2*b*s*k) := by unfold U V; ring
  rw [eq] at hp
  obtain ⟨m,δ,hδ,hm⟩ := support hg hp
  refine ⟨m,δ,hδ,?_⟩
  intro u hu
  have ht := hm u hu
  change cost d z + _ ≤ _
  rw [show cost d z = ell d z from max_eq_right hact.le]
  rw [show d+u*(p-k) = (r+u*p)-(s+u*k) by unfold d; ring,
    show z+u*(2*a*r*p-2*b*s*k)+u^2*(a*p^2-b*k^2) =
      a*(r+u*p)^2-b*(s+u*k)^2 by unfold z; ring] at ht
  exact ht

end Bic.Sector
