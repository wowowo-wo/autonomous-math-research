import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # A cubic bound from a local second difference estimate -/
namespace Bic.Rank

/-- A quadratic upper bound for the two-thirds power, expressed using cubes. -/
private lemma barrier_poly (x : ℝ) (hl : -(1/4) ≤ x) (hr : x ≤ 1/4) :
    (1+x)^2 ≤ (1+2*x/3-x^2/32)^3 := by
  let z := 2/3-x/32
  have lo : 13/20 ≤ z := by unfold z; linarith
  have hi : z ≤ 1 := by unfold z; linarith
  have hz : 0 ≤ z := by linarith
  have h₁ : 11/4 ≤ 3+x*z := by
    linarith only [hi, mul_le_mul_of_nonneg_right hl hz]
  have h₂ : (13/20 : ℝ)^2 ≤ z^2 := pow_le_pow_left₀ (by norm_num) lo 2
  have h₃ : 0 ≤ (3+x*z)*z^2-35/32 := by
    linarith only [mul_le_mul h₁ h₂ (sq_nonneg _) (by linarith only [h₁])]
  apply sub_nonneg.mp
  rw [show (1+2*x/3-x^2/32)^3-(1+x)^2 = x^2*((3+x*z)*z^2-35/32) by
    unfold z; ring]
  exact mul_nonneg (sq_nonneg _) h₃

/-- Compare the value at a relative displacement with the quadratic bound. -/
private lemma barrier_shift {D V U W x : ℝ} (hD : 0 < D) (hU : 0 < U) (hW : 0 < W)
    (h : V^3/W^2 ≤ D^3/U^2) (he : W = (1+x)*U)
    (hl : -(1/4) ≤ x) (hr : x ≤ 1/4) :
    V ≤ D * (1+2*x/3-x^2/32) := by
  have hh := (div_le_div_iff₀ (pow_pos hW 2) (pow_pos hU 2)).mp h
  rw [he, mul_pow, ← mul_assoc] at hh
  apply (Odd.pow_le_pow (show Odd 3 from ⟨1, rfl⟩)).mp
  rw [mul_pow]
  exact (le_of_mul_le_mul_right hh (pow_pos hU 2)).trans
    (mul_le_mul_of_nonneg_left (barrier_poly x hl hr) (pow_pos hD 3).le)

/-- At a positive maximum of the shifted quotient the local estimate controls its value. -/
private lemma barrier_at_max {F : ℝ → ℝ} {u t L δ : ℝ}
    (ht : 0 < t) (hu : u ∈ Set.Icc 0 L) (hD : 0 < F u)
    (hb : F u ≤ 2*u ∧ F u ≤ 2*(L-u))
    (hl : ∀ r : ℝ, 0 ≤ u-r → u+r ≤ L → 0 < r → 8*r ≤ F u →
      2*F u - F (u-r) - F (u+r) ≤ 16*δ)
    (hm : ∀ v ∈ Set.Icc 0 L, (F v)^3/(v+t)^2 ≤ (F u)^3/(u+t)^2) :
    (F u)^3/(u+t)^2 ≤ 16384*δ := by
  let r := F u/8
  have hr : 0 < r := by unfold r; linarith
  have hleft : u-r ∈ Set.Icc 0 L := by
    exact ⟨by unfold r; linarith only [hb.1, hD], by linarith only [hr, hu.2]⟩
  have hright : u+r ∈ Set.Icc 0 L := by
    exact ⟨add_nonneg hu.1 hr.le, by unfold r; linarith only [hb.2, hD]⟩
  have hdiff := hl r hleft.1 hright.2 hr (by unfold r; linarith)
  let x := r/(u+t)
  have hU := add_pos_of_nonneg_of_pos hu.1 ht
  have hx : 0 < x := div_pos hr hU
  have hsmall : x ≤ 1/4 := by
    apply (div_le_iff₀ hU).mpr
    unfold r
    linarith only [hb.1, ht, hu.1]
  have he : x*(u+t) = r := div_mul_cancel₀ r hU.ne'
  have hl' := barrier_shift (x := -x) hD hU (add_pos_of_nonneg_of_pos hleft.1 ht)
    (hm _ hleft) (by linarith only [he]) (by linarith only [hsmall]) (by linarith only [hx])
  have hr' := barrier_shift (x := x) hD hU (add_pos_of_nonneg_of_pos hright.1 ht)
    (hm _ hright) (by linarith only [he]) (by linarith only [hx]) hsmall
  have hcurv : F u * x^2 ≤ 256*δ := by linarith only [hl', hr', hdiff]
  apply (div_le_iff₀ (pow_pos hU 2)).mpr
  have h := mul_le_mul_of_nonneg_right hcurv (sq_nonneg (u+t))
  rw [mul_assoc, ← mul_pow, he] at h
  unfold r at h
  linarith only [h]

/-- A second difference bound at scales comparable with the height gives cubic decay
from the left endpoint. Shift the denominator by the evaluation point to keep it positive. -/
theorem barrier {F : ℝ → ℝ} {L δ : ℝ} (hL : 0 < L) (hd : 0 ≤ δ)
    (hc : ContinuousOn F (Set.Icc 0 L))
    (hb : ∀ u ∈ Set.Icc 0 L, F u ≤ 2*u ∧ F u ≤ 2*(L-u))
    (hl : ∀ u r : ℝ, 0 ≤ u-r → u+r ≤ L → 0 < r → 8*r ≤ F u →
      2*F u - F (u-r) - F (u+r) ≤ 16*δ)
    (t : ℝ) (ht : t ∈ Set.Icc 0 L) : (F t)^3 ≤ 65536*δ*t^2 := by
  have odd : Odd 3 := ⟨1, rfl⟩
  rcases le_or_gt (F t) 0 with hn | hp
  · exact (odd.pow_nonpos_iff.mpr hn).trans
      (mul_nonneg (mul_nonneg (by norm_num) hd) (sq_nonneg _))
  have ht' : 0 < t := by linarith only [hp, (hb t ht).1]
  have hpos (v : ℝ) (hv : v ∈ Set.Icc 0 L) : 0 < (v+t)^2 :=
    pow_pos (add_pos_of_nonneg_of_pos hv.1 ht') _
  have hq : ContinuousOn (fun v => (F v)^3/(v+t)^2) (Set.Icc 0 L) :=
    (hc.pow 3).div ((continuousOn_id.add continuousOn_const).pow 2)
      (fun v hv => (hpos v hv).ne')
  obtain ⟨u, hu, hm⟩ := isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr hL.le) hq
  have hmax : (F t)^3/(t+t)^2 ≤ (F u)^3/(u+t)^2 := hm ht
  have hD : 0 < F u := by
    have h := (div_pos (pow_pos hp 3) (hpos t ht)).trans_le hmax
    rw [lt_div_iff₀ (hpos u hu), zero_mul] at h
    exact odd.pow_pos_iff.mp h
  have hu' := barrier_at_max ht' hu hD (hb u hu) (hl u) (fun _ hv => hm hv)
  have hh := (div_le_iff₀ (hpos t ht)).mp (hmax.trans hu')
  linarith only [hh]

end Bic.Rank
