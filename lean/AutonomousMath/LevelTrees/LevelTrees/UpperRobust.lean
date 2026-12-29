import LevelTrees.UpperLabels

/-! # Robustness to relative errors in the capped tree costs -/

namespace LevelTrees.Upper
open Finset
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V] {d : Table V} {r : V → ℝ} {B : Edges V}
  {D ε : ℝ} {p : ℕ} {a : ℕ → ℝ}

def Approx (d : Table V) (r : V → ℝ) (D : ℝ) (p : ℕ) (ε : ℝ) (a : ℕ → ℝ) : Prop :=
  ∀ i < p, let m := mst (cap d (band D p i)) (level r (band D p (i+1)))
           |a i - m| ≤ ε*m

def adjusted (D : ℝ) (p : ℕ) (ε : ℝ) (a : ℕ → ℝ) :=
  (D + ∑ i ∈ range p, (band D p i + a i))/(1-ε)

theorem Approx.control (h : Approx d r D p ε a) (hD : 0 ≤ D) (lo : 0 ≤ ε) (hi : ε < 1) :
    estimate d r D p ≤ adjusted D p ε a ∧
      adjusted D p ε a ≤ (1+ε)*estimate d r D p/(1-ε) := by
  have pos := sub_pos.mpr hi
  have base := mul_nonneg lo hD
  unfold estimate adjusted
  constructor
  · rw [le_div_iff₀ pos,add_mul,sum_mul]
    apply add_le_add (by linarith only [base])
    apply sum_le_sum
    intro i mem
    have l := (abs_le.mp (h i (mem_range.mp mem))).1
    linarith only [l,mul_nonneg lo (band_nn hD p i)]
  apply div_le_div_of_nonneg_right _ pos.le
  rw [mul_add,mul_sum]
  apply add_le_add (by linarith only [base])
  apply sum_le_sum
  intro i mem
  have l := (abs_le.mp (h i (mem_range.mp mem))).2
  linarith only [l,mul_nonneg lo (band_nn hD p i)]

private theorem factor (p : ℕ) (x : ℝ) :
    (1+1/(4*(p:ℝ)+7))*((2*p+3:ℝ)*x)/(1-1/(4*(p:ℝ)+7)) = (2*(p:ℝ)+4)*x := by
  have h : (0:ℝ) < 4*(p:ℝ)+7 := by positivity
  have pos : (1:ℝ)/(4*(p:ℝ)+7) < 1 := by
    rw [div_lt_iff₀ h]
    linarith only [Nat.cast_nonneg (α := ℝ) p]
  rw [div_eq_iff (sub_pos.mpr pos).ne']
  have e := div_mul_cancel₀ (1:ℝ) h.ne'
  linarith only [congrArg (· * x) e]

theorem Approx.transfer {x : ℝ} (h : Approx d r D p ε a) (hD : 0 ≤ D)
    (lo : 0 ≤ ε) (hi : ε < 1) (l : x ≤ estimate d r D p)
    (u : estimate d r D p ≤ (2*(p:ℝ)+3)*x) :
    x ≤ adjusted D p ε a ∧ adjusted D p ε a ≤ (1+ε)*((2*(p:ℝ)+3)*x)/(1-ε) := by
  obtain ⟨low,high⟩ := h.control hD lo hi
  exact ⟨l.trans low,high.trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left u (by positivity)) (sub_pos.mpr hi).le)⟩

theorem Approx.precision {x : ℝ} (h : Approx d r D p (1/(4*p+7:ℝ)) a) (hD : 0 ≤ D)
    (l : x ≤ estimate d r D p) (u : estimate d r D p ≤ (2*(p:ℝ)+3)*x) :
    x ≤ adjusted D p (1/(4*p+7:ℝ)) a ∧
      adjusted D p (1/(4*p+7:ℝ)) a ≤ (2*(p:ℝ)+4)*x := by
  have hi : (1:ℝ)/(4*(p:ℝ)+7) < 1 := by
    rw [div_lt_iff₀ (by positivity)]
    linarith only [Nat.cast_nonneg (α := ℝ) p]
  rw [← factor p x]
  exact h.transfer hD (by positivity) hi l u

variable [DecidableEq V]

theorem approx_demand_bounds (hd : Metric d) (hp : 2 ≤ p) (lab : Labels d B r)
    (size : (positive r).card ≤ p^p) (h : Approx d r (highest r) p (1/(4*p+7:ℝ)) a) :
    opt d B ≤ adjusted (highest r) p (1/(4*p+7:ℝ)) a ∧
      adjusted (highest r) p (1/(4*p+7:ℝ)) a ≤ (2*(p:ℝ)+4)*opt d B := by
  obtain ⟨l,u⟩ := demand_bounds hd hp lab size
  exact h.precision (highest_nn r) l u

theorem approx_bounds (hd : Metric d) (hp : 2 ≤ p) (hr : ∀ x, 0 ≤ r x)
    (size : (positive r).card ≤ p^p) (h : Approx d r (highest r) p (1/(4*p+7:ℝ)) a) :
    potential d r ≤ adjusted (highest r) p (1/(4*p+7:ℝ)) a ∧
      adjusted (highest r) p (1/(4*p+7:ℝ)) a ≤ (2*(p:ℝ)+4)*potential d r := by
  obtain ⟨l,u⟩ := bounds hd hp hr size
  exact h.precision (highest_nn r) l (u.trans (mul_le_mul_of_nonneg_right
    (by linarith) (potential_nn hd hr)))

end
end LevelTrees.Upper
