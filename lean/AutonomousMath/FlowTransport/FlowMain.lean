import FlowAssemble
import FlowBound
import FlowConnect
import FlowRound
import FlowSize
import FlowTransport

/-! Existence and size of a flow sparsifier, for arbitrary real capacities.
The exponent uses truncated subtraction in ℕ. The additional running-time
assertion of the manuscript is not a conclusion of this theorem. -/
set_option autoImplicit false
namespace FlowLift

variable {A V E : Type} [Fintype A] [Fintype V] [Fintype E] [DecidableEq E]

theorem flow_sparsification (G : Graph A V E) (hi : Function.Injective G.label)
    (hk : 2 ≤ Fintype.card A) {ε : ℝ} (hε : 0 < ε) (h1 : ε ≤ 1) :
    ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W) (H : Graph A W (W × W)),
      Quality G H ε ∧
      Real.log (Fintype.card W) ≤
        FlowSize.C ^ (Fintype.card A ^ 2) *
        (1 / Real.sqrt ε) ^ ((Fintype.card A).choose 2 - Fintype.card A - 1) *
        Real.log (2 / ε) := by
  have hpos : 0 < Fintype.card A := by omega
  have : Nonempty A := Fintype.card_pos_iff.mp hpos
  have hη : 0 < ε / 3 := by linarith
  have hu : ε / 3 ≤ 1 := by linarith
  obtain ⟨G₀, c, h₀, ⟨hi₀, hc⟩, hcap, he, hglue⟩ := G.exists_connected hi
  obtain ⟨n, ρ, hn, hs, hcost, hsep⟩ :=
    FlowSelection.exists_small_family G₀ hi₀ hc hk hη hu
  obtain ⟨N, hN, ht⟩ := finite_transport hpos hη hu
  obtain ⟨W, fw, dw, H, hq, hw⟩ := construct G G₀ ε hε h1 c h₀ hcap he hglue ρ hs hcost
    (fun a b h => ⟨.inl a, hsep a b h⟩) ht
  refine ⟨W, fw, dw, H, hq, ?_⟩
  have : Nonempty W := ⟨H.label (Classical.arbitrary A)⟩
  refine le_trans (Real.log_le_log (by positivity) ?_) (FlowSize.log_bound hk hε h1 hn)
  have hcast := Nat.cast_le (α := ℝ) |>.mpr hw
  push_cast at hcast
  exact hcast.trans (pow_le_pow_left₀ (by positivity)
    (mul_le_mul_of_nonneg_left hN (by positivity)) _)


/-- Reserve part of the error budget to round the output capacities
upwards. This is a rational existence statement for every real input. -/
theorem rational_sparsification (G : Graph A V E) (hi : Function.Injective G.label)
    (hk : 2 ≤ Fintype.card A) {ε : ℝ} (hε : 0 < ε) (h1 : ε ≤ 1) :
    ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W) (H : Graph A W (W × W)),
      Quality G H ε ∧ (∃ q : W × W → ℚ, ∀ e, H.cap e = (q e : ℝ)) ∧
      Real.log (Fintype.card W) ≤
        (FlowSize.C * 6) ^ (Fintype.card A ^ 2) *
        (1 / Real.sqrt ε) ^ ((Fintype.card A).choose 2 - Fintype.card A - 1) *
        Real.log (2 / ε) := by
  obtain ⟨W, fw, dw, H, hq, hw⟩ := flow_sparsification G hi hk
    (show 0 < ε / 3 by linarith) (by linarith)
  obtain ⟨H', hq', hr⟩ := hq.rationalize hε h1
  refine ⟨W, fw, dw, H', hq', hr, hw.trans ?_⟩
  let k := Fintype.card A
  let m := k.choose 2 - k - 1
  have hkp : 0 < k := by unfold k; omega
  have hm : m ≤ k ^ 2 := le_trans (Nat.sub_le _ _)
    ((Nat.sub_le _ _).trans (Nat.choose_le_pow k 2))
  have hs : Real.sqrt 3 ≤ 2 := Real.sqrt_le_iff.mpr (by norm_num)
  have hd : 1 / Real.sqrt (ε / 3) ≤ 2 * (1 / Real.sqrt ε) := by
    rw [Real.sqrt_div hε.le, one_div_div, ← mul_div_assoc, mul_one]
    exact div_le_div_of_nonneg_right hs (Real.sqrt_nonneg _)
  have hx : 2 ≤ 2 / ε := (le_div_iff₀ hε).mpr (by linarith)
  have ht : Real.log (2 / (ε / 3)) ≤ (3 : ℝ) ^ (k ^ 2) * Real.log (2 / ε) := by
    have h : 2 / (ε / 3) ≤ (2 / ε) ^ 3 := by
      rw [div_div_eq_mul_div, mul_comm (2 : ℝ), mul_div_assoc, pow_succ]
      exact mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
    have hl := Real.log_le_log (by positivity) h
    rw [Real.log_pow] at hl
    norm_num at hl
    exact hl.trans (mul_le_mul_of_nonneg_right (le_self_pow₀ (by norm_num)
      (by positivity)) (Real.log_nonneg (by linarith)))
  have hp : 0 ≤ FlowSize.C := by unfold FlowSize.C; norm_num
  have hpow := (pow_le_pow_left₀ (by positivity) hd m)
  rw [mul_pow] at hpow
  have hp' := hpow.trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (by norm_num) hm) (by positivity))
  refine (mul_le_mul (mul_le_mul_of_nonneg_left hp' (pow_nonneg hp (k ^ 2))) ht
    (Real.log_nonneg ((le_div_iff₀ (by linarith : 0 < ε / 3)).mpr (by linarith)))
    (by positivity)).trans_eq ?_
  change _ = (FlowSize.C * 6) ^ (k ^ 2) * (1 / Real.sqrt ε) ^ m * Real.log (2 / ε)
  rw [show (6 : ℝ) = 2 * 3 by norm_num, mul_pow, mul_pow]
  ring

#print axioms flow_sparsification
#print axioms rational_sparsification
end FlowLift
