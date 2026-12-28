import FlowPositive
import Mathlib.Data.Fintype.Sum

/-! Finite Kantorovich–Rubinstein duality, in the direction needed
to recover couplings from scalar test estimates. -/
noncomputable section
namespace FlowLift
open Finset
variable {S : Type} [Fintype S] [Nonempty S]

def estimate (r : PM S) (μ ν : S → ℝ) (B : ℝ) : Prop :=
  ∀ f : S → ℝ, (∀ i j, |f i - f j| ≤ r.d i j) →
    (∑ i, ν i * f i) ≤ (∑ i, μ i * f i) + B

theorem estimate.scaled {r : PM S} {μ ν : S → ℝ} {B : ℝ}
    (h : estimate r μ ν B) (hm : ∑ i, μ i = 1) (hn : ∑ i, ν i = 1)
    (c : ℝ) (hc : 0 ≤ c) (f : S → ℝ) (hf : ∀ i j, |f i - f j| ≤ c * r.d i j) :
    (∑ i, ν i * f i) ≤ (∑ i, μ i * f i) + c * B := by
  rcases hc.eq_or_lt with hc|hc
  · subst c
    obtain ⟨a⟩ := ‹Nonempty S›
    have he (i : S) : f i = f a := by
      have h' := hf i a
      rw [zero_mul, abs_nonpos_iff, sub_eq_zero] at h'
      exact h'
    simp_rw [he]
    rw [← sum_mul, ← sum_mul, hm, hn, zero_mul, add_zero]
  have h0 := h (fun i => c⁻¹ * f i) (by
    intro i j
    rw [← mul_sub, abs_mul, abs_of_pos (inv_pos.mpr hc), inv_mul_le_iff₀ hc]
    exact hf i j)
  have hs (p : S → ℝ) : (∑ i, p i * (c⁻¹ * f i)) = c⁻¹ * ∑ i, p i * f i := by
    simp only [mul_sum, mul_left_comm]
  rw [hs, hs, inv_mul_le_iff₀ hc, mul_add, mul_inv_cancel_left₀ hc.ne'] at h0
  exact h0

abbrev Potential (S : Type) := ℝ × (S → ℝ) × (S → ℝ)

def inequalities (r : PM S) : Potential S →ₗ[ℝ] (Unit ⊕ (S × S) → ℝ) where
  toFun x := Sum.elim (fun _ => x.1) fun z =>
    x.2.1 z.1 - x.2.2 z.2 + x.1 * r.d z.1 z.2
  map_add' x y := by
    ext j
    cases j <;> simp [add_mul]
    ring
  map_smul' c x := by
    ext j
    cases j <;> simp
    ring

def objective (μ ν : S → ℝ) (B : ℝ) : Potential S →ₗ[ℝ] ℝ where
  toFun x := ((∑ i, μ i * x.2.1 i) + x.1 * B) - (∑ i, ν i * x.2.2 i)
  map_add' x y := by
    simp [mul_add, add_mul, sum_add_distrib]
    ring
  map_smul' c x := by
    simp [mul_sub, mul_add, mul_sum, mul_left_comm, mul_assoc]

theorem positive_objective (r : PM S) (μ ν : S → ℝ) (B : ℝ)
    (hm : ∑ i, μ i = 1) (hn : ∑ i, ν i = 1) (hp : ∀ i, 0 ≤ μ i) (hq : ∀ i, 0 ≤ ν i)
    (h : estimate r μ ν B) (x : Potential S) (hx : ∀ j, 0 ≤ inequalities r x j) :
    0 ≤ objective μ ν B x := by
  obtain ⟨c,u,v⟩ := x
  have hc : 0 ≤ c := hx (.inl ())
  have ht (i j : S) : 0 ≤ u i - v j + c * r.d i j := hx (.inr (i,j))
  let f := fun i => univ.sup' univ_nonempty (fun j => v j - c * r.d i j)
  have low (i j) : v j - c * r.d i j ≤ f i :=
    le_sup' (fun z => v z - c * r.d i z) (mem_univ j)
  have top (i) : f i ≤ u i := by
    refine sup'_le univ_nonempty _ fun j _ => ?_
    linarith [ht i j]
  have bot (i) : v i ≤ f i := by simpa [r.diag] using low i i
  have lip (i j) : f i ≤ f j + c * r.d i j := by
    refine sup'_le univ_nonempty _ fun k _ => ?_
    have htri := r.tri j i k
    rw [r.symm j i] at htri
    linarith [low j k, mul_le_mul_of_nonneg_left htri hc]
  have he := h.scaled hm hn c hc f (by
    intro i j
    have hj := lip j i
    rw [r.symm j i] at hj
    exact abs_le.mpr ⟨by linarith, by linarith [lip i j]⟩)
  change 0 ≤ (∑ i, μ i * u i) + c * B - ∑ i, ν i * v i
  apply sub_nonneg.mpr
  exact (sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (bot i) (hq i)).trans
    (he.trans (add_le_add (sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
      (top i) (hp i)) le_rfl))

theorem coupling_of_estimate (r : PM S) (μ ν : S → ℝ) (B : ℝ)
    (hm : ∑ i, μ i = 1) (hn : ∑ i, ν i = 1) (hp : ∀ i, 0 ≤ μ i) (hq : ∀ i, 0 ≤ ν i)
    (h : estimate r μ ν B) :
    ∃ γ : S → S → ℝ, (∀ i j, 0 ≤ γ i j) ∧ (∀ i, ∑ j, γ i j = μ i) ∧
      (∀ j, ∑ i, γ i j = ν j) ∧ (∑ i, ∑ j, γ i j * r.d i j) ≤ B := by
  classical
  have hs : ∃ x, ∀ j, 1 ≤ inequalities r x j := by
    refine ⟨(1, fun _ => 1, fun _ => 0), ?_⟩
    rintro (_|⟨i,j⟩)
    · exact le_rfl
    change 1 ≤ 1 - 0 + 1 * r.d i j
    simpa using r.nn i j
  obtain ⟨p, hp', he⟩ := positive_representation (inequalities r) (objective μ ν B) hs
    (positive_objective r μ ν B hm hn hp hq h)
  refine ⟨fun i j => p (.inr (i,j)), fun i j => hp' _, ?_, ?_, ?_⟩
  · intro i
    have hx := he (0, (fun t => if t = i then 1 else 0), 0)
    simp [Fintype.sum_sum_type, Fintype.sum_prod_type, inequalities, objective, mul_ite] at hx
    rw [sum_comm] at hx
    simpa using hx
  · intro j
    have hx := he (0, 0, (fun t => if t = j then 1 else 0))
    simpa [Fintype.sum_sum_type, Fintype.sum_prod_type, inequalities, objective, mul_ite] using hx
  · have hx := he (1,0,0)
    simp [Fintype.sum_sum_type, Fintype.sum_prod_type, inequalities, objective] at hx
    rw [← hx]
    exact le_add_of_nonneg_left (hp' _)

#print axioms coupling_of_estimate
end FlowLift
