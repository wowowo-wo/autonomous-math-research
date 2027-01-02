import Bic.ChooseScale

/-! # Two unequal shifts at one contact -/
noncomputable section
namespace Bic.Rank

private lemma charge {x y E F r ε s : ℝ}
    (hr : 0 < r) (he : 0 < ε) (hx : 2*r ≤ x) (hy : 2*r ≤ y)
    (hs : 0 ≤ s) (hh : 262144*ε ≤ s*r)
    (hE : s*x ≤ 2*E+2*ε) (hF : 0 ≤ F) :
    37*ε*(x+y) ≤ y*E+x*F := by
  have hx' : 0 ≤ x := by linarith
  have hy' : 0 ≤ y := by linarith
  have hb : r*(x+y) ≤ x*y := by
    linarith only [mul_le_mul_of_nonneg_right hx hy',mul_le_mul_of_nonneg_right hy hx']
  linarith only [mul_le_mul_of_nonneg_left hb hs,
    mul_le_mul_of_nonneg_right hh (add_nonneg hx' hy'),mul_le_mul_of_nonneg_right hE hy',
    mul_nonneg hx' hF,mul_nonneg he.le hx',mul_nonneg he.le hy']

variable {X : Type*} [PseudoMetricSpace X] {a b : ℝ → X}
    {L D ε ρ κ p d w r x y : ℝ}

lemma Touch.exchange_cost (H : Regime L D ε ρ κ) (h : Touch a b L D ε κ p d w)
    (ht : Trigger a b L D ε κ p d w r)
    (hr : 0 < r) (hx : 2*r ≤ x) (hy : 2*r ≤ y) (hx' : x ≤ D/16) (hy' : y ≤ D/16) :
    37*ε*(x+y) ≤ κ*x*y*(x+y) + y*err a b L κ p d (w+x) + x*err a b L κ p d (w-y) := by
  have hx₀ : 0 ≤ x := by linarith
  have hy₀ : 0 ≤ y := by linarith
  have hv : |w+x-w| ≤ D/16 := abs_le.mpr ⟨by linarith,by linarith⟩
  have hu : |w-y-w| ≤ D/16 := abs_le.mpr ⟨by linarith,by linarith⟩
  have hE := h.err_ge hv
  have hF := h.err_ge hu
  have hκ := H.curv
  have he := H.eps
  rcases ht with hh|⟨q,z,g,hz,hq⟩
  · have ht' := mul_le_mul hx hy (by linarith) hx₀
    have hb : 37*ε ≤ κ*x*y := by
      linarith only [mul_le_mul_of_nonneg_left ht' hκ.le,hh,he]
    linarith only [mul_le_mul_of_nonneg_right hb (add_nonneg hx₀ hy₀),
      mul_nonneg hy₀ hE,mul_nonneg hx₀ hF]
  have hk : 0 ≤ κ*x*y*(x+y) := by positivity
  obtain ⟨hl,hu'⟩ := abs_le.mp hz
  rcases le_total q p with ha|ha
  · have hs := sub_nonneg.mpr ha
    rw [abs_of_nonneg hs] at hq
    have hh := h.lower g (h.zone h.width hv)
    have hi := charge hr he hx hy hs hq
      (E := err a b L κ p d (w+x))
      (by linarith only [hh,mul_nonneg hs hr.le,mul_le_mul_of_nonneg_left hl hs,mul_le_mul_of_nonneg_left hx hs]) hF
    linarith only [hk,hi]
  · have hs := sub_nonneg.mpr ha
    rw [abs_sub_comm,abs_of_nonneg hs] at hq
    have hh := h.lower g (h.zone h.width hu)
    have hi := charge hr he hy hx hs hq
      (E := err a b L κ p d (w-y))
      (by linarith only [hh,mul_nonneg hs hr.le,mul_le_mul_of_nonneg_left hu' hs,mul_le_mul_of_nonneg_left hy hs]) hE
    linarith only [hk,hi]

end Bic.Rank
