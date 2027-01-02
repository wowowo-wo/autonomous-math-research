import Bic.LocalPacking
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! # From packing growth to a power bound on the chord excess -/
noncomputable section
open Set
namespace Bic.Rank
variable {X : Type*} [MetricSpace X] {a b : ℝ → X} {o : X} {L K α e R₀ : ℝ}

/-- The number of labels in an equilateral set is 2^n. -/
def PowerBound (o : X) (K α R₀ : ℝ) : Prop :=
  ∀ R ≥ R₀, ∀ s ≥ (1:ℝ), ∀ n, Binary o R s n → (n:ℝ) ≤ K*R^α

def Sparse (o : X) : Prop :=
  ∃ K α R₀, 1 ≤ K ∧ 0 ≤ α ∧ α < 1/2 ∧ PowerBound o K α R₀

def decay (α : ℝ) := (1-2*α)/5
def factor (K α e : ℝ) := 2^76*(K*2^α)^2*(e+1)+8*e+1

lemma factor_ge (K α : ℝ) (he : 0 ≤ e) : 8*e+1 ≤ factor K α e := by
  unfold factor
  linarith only [show (0:ℝ) ≤ 2^76*(K*2^α)^2*(e+1) by positivity]

lemma factor_power (K α : ℝ) (he : 0 ≤ e) :
    2^76*(K*2^α)^2*(e+1) ≤ factor K α e ^ 5 := by
  have hh : 1 ≤ factor K α e := by linarith only [factor_ge K α he,he]
  have h₁ : factor K α e ≤ factor K α e ^ 5 := le_self_pow₀ hh (by decide)
  unfold factor at *
  linarith only [h₁,he]

private lemma scale_power (hL : 0 < L) (α : ℝ) :
    (L^(1-decay α))^5 = (L^α)^2 * L^4 := by
  rw [← Real.rpow_mul_natCast hL.le,← Real.rpow_mul_natCast hL.le,
    ← Real.rpow_natCast L 4,← Real.rpow_add hL]
  congr 1
  unfold decay
  push_cast
  ring

lemma PowerBound.excess_bound (h : PowerBound o K α R₀) (hc : Hyperconvex X)
    (hK : 1 ≤ K) (hα : 0 ≤ α) (hL : 1 ≤ L) (hr : R₀ ≤ 2*L)
    (ha : RoughTest a L e) (hb : RoughTest b L e)
    (h₁ : ∀ u ∈ Icc 0 L, dist o (a u) ≤ 2*L) (h₂ : ∀ u ∈ Icc 0 L, dist o (b u) ≤ 2*L)
    {u : ℝ} (hu : u ∈ Icc 0 L) :
    excess a b L u ≤ factor K α e * L^(1-decay α) := by
  have he : 0 ≤ e := by simpa using ha.speed u hu u hu
  have hp : 0 < L := by linarith
  rcases le_or_gt (excess a b L u) (8*e) with hd|hd
  · exact hd.trans (le_trans (by linarith only [factor_ge K α he] : 8*e ≤ factor K α e)
      (le_mul_of_one_le_right (by linarith only [factor_ge K α he,he])
      (Real.one_le_rpow hL (by unfold decay; linarith))))
  let n := ⌊K*(2*L)^α⌋₊
  have ht : 1 ≤ K*(2*L)^α := one_le_mul_of_one_le_of_one_le hK
    (Real.one_le_rpow (by linarith) hα)
  have hn : 1 ≤ n := Nat.le_floor (by simpa using ht)
  have hnb : ¬ Binary o (2*L) (16*(e+1)) (n+1) := by
    intro hh
    have hv := h _ hr _ (by linarith : 1 ≤ 16*(e+1)) _ hh
    rw [Nat.cast_add,Nat.cast_one] at hv
    exact (Nat.lt_floor_add_one _).not_ge hv
  have hs := fifth_of_packing hc hp ha hb (show 0 < e+1 by linarith) (by linarith)
    hn (by positivity) hnb h₁ h₂ hu hd
  have hnn : (n:ℝ) ≤ (K*2^α)*L^α :=
    (Nat.floor_le (by linarith : 0 ≤ K*(2*L)^α)).trans_eq
      (by rw [Real.mul_rpow (by norm_num) hp.le,mul_assoc])
  apply (Odd.pow_le_pow (show Odd 5 from ⟨2,rfl⟩)).mp
  rw [mul_pow,scale_power hp]
  have hm := mul_le_mul_of_nonneg_right (factor_power K α he)
    (show 0 ≤ (L^α)^2*L^4 by positivity)
  have hn' := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) hnn 2)
    (show 0 ≤ (e+1)*L^4 by positivity)
  linarith only [hs,hm,hn']

end Bic.Rank
