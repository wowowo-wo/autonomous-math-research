import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

namespace Entropic
open Real Set
noncomputable section

private def slope (x : ℝ) := x * cosh x / sinh x

private theorem slope_strict : StrictMonoOn slope (Ioi 0) := by
  have hd (x : ℝ) (hx : 0 < x) :
      HasDerivAt slope ((cosh x * sinh x - x) / sinh x ^ 2) x := by
    have h := ((hasDerivAt_id' x).mul (hasDerivAt_cosh x)).div
      (hasDerivAt_sinh x) (sinh_pos_iff.mpr hx).ne'
    convert h using 1
    · rfl
    apply congrArg (fun z : ℝ => z / sinh x ^ 2)
    simp only [Pi.mul_apply]
    linarith only [congrArg (fun z : ℝ => x*z) (cosh_sq_sub_sinh_sq x)]
  apply strictMonoOn_of_deriv_pos (convex_Ioi 0) (fun x hx => (hd x hx).continuousAt.continuousWithinAt)
  intro x hx
  have h : 0 < x := interior_subset hx
  rw [(hd x h).deriv]
  have hs := sinh_pos_iff.mpr h
  apply div_pos _ (sq_pos_of_pos hs)
  have hc := one_lt_cosh.mpr h.ne'
  linarith [self_lt_sinh_iff.mpr h,mul_lt_mul_of_pos_right hc hs]

private def F (A x : ℝ) := x * sinh x - A * cosh x

theorem curve_min (c : ℝ) (hc : 0 < c) :
    ∃ A κ : ℝ, 0 < κ ∧ A < κ ∧ κ = A * cosh c - c * sinh c ∧
      ∀ x, A * cosh x - κ ≤ x * sinh x := by
  let A := 1 + slope c
  have hd (x : ℝ) : HasDerivAt (F A) (sinh x + x * cosh x - A * sinh x) x := by
    convert ((hasDerivAt_id' x).mul (hasDerivAt_sinh x)).sub
      ((hasDerivAt_cosh x).const_mul A) using 1
    · rfl
    rw [one_mul]
  have eq (x : ℝ) (hx : 0 < x) :
      deriv (F A) x = (slope x - slope c) * sinh x := by
    rw [(hd x).deriv,sub_mul]
    change _ = x * cosh x / sinh x * sinh x - _
    rw [div_mul_cancel₀ _ (sinh_pos_iff.mpr hx).ne']
    unfold A
    ring
  have cont : Continuous (F A) := continuous_iff_continuousAt.mpr fun x => (hd x).continuousAt
  have left : StrictAntiOn (F A) (Icc 0 c) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc _ _) cont.continuousOn
    rw [interior_Icc]
    intro x hx
    rw [eq x hx.1]
    exact mul_neg_of_neg_of_pos (sub_neg.mpr (slope_strict hx.1 hc hx.2)) (sinh_pos_iff.mpr hx.1)
  have right : StrictMonoOn (F A) (Ici c) := by
    apply strictMonoOn_of_deriv_pos (convex_Ici _) cont.continuousOn
    rw [interior_Ici]
    intro x hx
    have hx' := hc.trans (show c < x from hx)
    rw [eq x hx']
    exact mul_pos (sub_pos.mpr (slope_strict hc hx' hx)) (sinh_pos_iff.mpr hx')
  have low (x : ℝ) (hx : 0 ≤ x) : F A c ≤ F A x := by
    rcases le_total x c with h|h
    · exact left.antitoneOn ⟨hx,h⟩ ⟨hc.le,le_rfl⟩ h
    exact right.monotoneOn (mem_Ici.mpr le_rfl) h h
  have gap := left ⟨le_rfl,hc.le⟩ ⟨hc.le,le_rfl⟩ hc
  simp only [F,zero_mul,cosh_zero,mul_one] at gap
  have ha : 0 < A := add_pos one_pos (div_pos (mul_pos hc (cosh_pos _)) (sinh_pos_iff.mpr hc))
  refine ⟨A,A * cosh c - c * sinh c,by linarith,by linarith,rfl,?_⟩
  intro x
  have h := low |x| (abs_nonneg _)
  unfold F at h
  rcases le_total 0 x with e|e
  · rw [abs_of_nonneg e] at h
    linarith
  rw [abs_of_nonpos e,cosh_neg,sinh_neg] at h
  linarith

end
end Entropic
