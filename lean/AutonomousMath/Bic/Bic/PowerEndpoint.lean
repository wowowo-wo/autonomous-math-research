import Bic.PackingPower
import Bic.Endpoint

/-! # Summing power bounds on prefixes -/
noncomputable section
open Set
namespace Bic.Rank
variable {X : Type*} [MetricSpace X] {a b : ℝ → X}
  {γ L R t C : ℝ}

def multiplier (C γ : ℝ) := C*2^γ/(1-2^γ/2)

lemma multiplier_pos (hC : 0 < C) (hγ : γ < 1) : 0 < multiplier C γ := by
  have hp : (2:ℝ)^γ < 2 := by
    simpa using Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1:ℝ) < 2) hγ
  exact div_pos (by positivity) (by linarith)

lemma multiplier_eq (C : ℝ) (hγ : γ < 1) (ht : 0 < t) :
    multiplier C γ * t^γ = C*(2*t)^γ + multiplier C γ * (2*t)^γ/2 := by
  have hp : (2:ℝ)^γ < 2 := by
    simpa using Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1:ℝ) < 2) hγ
  have he : multiplier C γ * (1-2^γ/2) = C*2^γ :=
    div_mul_cancel₀ _ (by linarith)
  rw [Real.mul_rpow (by norm_num) ht.le]
  linarith only [congrArg (fun z : ℝ => z*t^γ) he]

theorem endpoint_power (ht : 0 < t) (ht' : t ≤ L) (hrt : R ≤ t)
    (hC : 0 < C) (hγ : 0 ≤ γ) (hg : γ < 1)
    (h : ∀ l ∈ Icc R L, ∀ v ∈ Icc 0 l, excess a b l v ≤ C*l^γ) :
    excess a b L t ≤ multiplier C γ * t^γ := by
  obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt (L/t) (by norm_num : (1:ℝ) < 2)
  replace hk := (div_lt_iff₀ ht).mp hk
  induction k generalizing t with
  | zero =>
    rw [pow_zero,one_mul] at hk
    linarith
  | succ k ih =>
    rw [multiplier_eq C hg ht]
    rcases le_total L (2*t) with hl|hl
    · have hi := h L ⟨hrt.trans ht',le_rfl⟩ t ⟨ht.le,ht'⟩
      exact (hi.trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (ht.le.trans ht') hl hγ) hC.le)).trans
        (le_add_of_nonneg_right (by have := multiplier_pos hC hg; positivity))
    rw [excess_split _ _ _ _ ht]
    have h₂ : t ≤ 2*t := by linarith
    have hi := ih (by linarith) hl (hrt.trans h₂)
      (by rw [pow_succ] at hk; linarith only [hk])
    exact add_le_add (h _ ⟨hrt.trans h₂,hl⟩ t ⟨ht.le,h₂⟩)
      (div_le_div_of_nonneg_right hi (by norm_num))

end Bic.Rank
