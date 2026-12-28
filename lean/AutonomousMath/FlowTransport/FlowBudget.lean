import FlowBasic

/-! Binary magnitude of the LP data, including parallel input edges. -/
namespace FlowLP
open Finset FlowBits FlowLift
variable {A V E : Type} [DecidableEq V] [Fintype E] {L : ℕ}

def rowBits (m L : ℕ) : ℕ := m * L + m + 2

theorem collect_small (q : E → ℚ) (hq : ∀ e, FlowBits.Small L (q e)) (f : E → V × V)
    (j : V × V) : FlowBits.Small (rowBits (Fintype.card E) L) (collect q f j) := by
  classical
  obtain ⟨d, z, hd, hd', hz, he⟩ := clear_row q hq
  let t : E → ℤ := fun e => if f e = j then z e else 0
  have ht (e) : |t e| ≤ 2 ^ (Fintype.card E * L) := by
    unfold t
    split
    · exact hz e
    simp
  have hsum : |∑ e, t e| ≤ 2 ^ rowBits (Fintype.card E) L := by
    calc
      _ ≤ ∑ e, |t e| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ _e : E, (2:ℤ) ^ (Fintype.card E * L) := sum_le_sum fun e _ => ht e
      _ = (Fintype.card E : ℤ) * 2 ^ (Fintype.card E * L) := by simp
      _ ≤ (2:ℤ) ^ Fintype.card E * 2 ^ (Fintype.card E * L) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast (Nat.lt_two_pow_self (n := Fintype.card E)).le)
          (by positivity)
      _ ≤ _ := by
        rw [← pow_add]
        exact pow_le_pow_right₀ (by norm_num) (by unfold rowBits; omega)
  have hden : |(d:ℤ)| ≤ 2 ^ rowBits (Fintype.card E) L := by
    rw [abs_of_nonneg (by positivity)]
    exact_mod_cast hd'.trans (pow_le_pow_right₀ (by decide) (by unfold rowBits; omega))
  have heq : collect q f j = (↑(∑ e, t e) : ℚ) / ((d:ℤ) : ℚ) := by
    rw [eq_div_iff (by positivity), collect, sum_mul, Int.cast_sum]
    refine sum_congr rfl fun e _ => ?_
    by_cases h : f e = j
    · simp [unit, t, h, he e, mul_comm]
    simp [unit, t, h]
  rw [heq]
  exact small_quotient hsum hden (by positivity)

omit [Fintype E] in
theorem row_small (i : Row V) (j : V × V) (hL : 2 ≤ L) : FlowBits.Small L (row i j) := by
  have ha : (4 : ℤ) ≤ 2 ^ L := (show (4 : ℤ) ≤ 2 ^ 2 by norm_num).trans
    (pow_le_pow_right₀ (by decide) hL)
  have hb : (1 : ℕ) ≤ 2 ^ L := Nat.one_le_pow _ _ (by decide)
  rcases i with (p|v|⟨a,b⟩|⟨a,b,c⟩) <;>
    simp only [row, Pi.neg_apply, Pi.sub_apply, unit] <;>
    split_ifs <;> norm_num [FlowBits.Small] <;> omega

theorem matrix_small (G : Graph A V E) (q : E → ℚ) (hq : ∀ e, FlowBits.Small L (q e)) :
    (∀ i j, FlowBits.Small (rowBits (Fintype.card E) L) (matrix G q i j)) ∧
    (∀ i : Row V ⊕ Unit, FlowBits.Small (rowBits (Fintype.card E) L) (rhs i)) := by
  constructor
  · rintro (i|_) j
    · exact row_small i j (by unfold rowBits; omega)
    exact collect_small q hq _ _
  have h₁ : (1:ℤ) ≤ 2 ^ rowBits (Fintype.card E) L := one_le_pow₀ (by decide)
  have h₂ : (1:ℕ) ≤ 2 ^ rowBits (Fintype.card E) L := one_le_pow₀ (by decide)
  rintro (i|_) <;> simp [rhs, FlowBits.Small, h₁, h₂]

variable [Fintype V] (G : Graph A V E) (hi : Function.Injective G.label)
open FlowSelection FlowTrim

theorem compact_unit_ball (hc : ∀ x y, (G.network hi).Linked x y)
    (q : E → ℚ) (hq : ∀ e, G.cap e = (q e : ℝ)) :
    IsCompact {x | ∀ i, dot (matrix G q i) x ≤ rhs i} := by
  let f : DistFn V → V × V → ℝ := fun d p => d p.1 p.2
  have hf : Continuous f := continuous_pi fun p => continuous_apply_apply p.1 p.2
  have he : {x | ∀ i, dot (matrix G q i) x ≤ rhs i} =
      f '' (G.network hi).budget 1 := by
    ext x
    constructor
    · intro h
      obtain ⟨r, hr, hu⟩ := (unit_ball G q hq x).mp h
      exact ⟨r.d, ⟨r.isPseudo, hu⟩, funext fun p => hr _ _⟩
    rintro ⟨d, ⟨hd, hu⟩, rfl⟩
    exact (unit_ball G q hq _).mpr ⟨mkPM hd, fun _ _ => rfl, hu⟩
  rw [he]
  exact ((G.network hi).budget_compact hc 1).image hf

/-- The output bound depends on the input graph and capacity bit lengths.
Neither the iteration number nor the probing objective enters it. -/
theorem bounded_response [Fintype A] (hc : ∀ x y, (G.network hi).Linked x y) (a : A)
    (q : E → ℚ) (hq : ∀ e, G.cap e = (q e : ℝ))
    (hbits : ∀ e, FlowBits.Small L (q e)) (y : A → A → ℚ) (hy : ∀ i j, 0 ≤ y i j)
    {η : ℝ} (hη : 0 < η)
    (hfail : ¬ passes G (fun i j => (1+η)⁻¹ * (y i j : ℝ)))
    (hcuts : ∀ b, pairing (fun i j => (y i j : ℝ)) (fun i j =>
      ((G.network hi).phi (cut b))⁻¹ * cut b i j) ≤ 1) :
    ∃ s : Step G hi η, (∀ i j, s.y i j = (y i j : ℝ)) ∧
      ∃ z : V × V → ℚ, (∀ i j, s.d.d i j = z (i,j)) ∧ Fits (rowBits (Fintype.card E) L) z := by
  let u : A → A → ℝ := fun i j => y i j
  obtain ⟨r, _, _, hv, _, d, hd, he⟩ :=
    G.exists_violating_maximizer hi hc a u (1+η) (by linarith) hfail
  let x := fun z : V × V => d.d z.1 z.2
  have hx := (unit_ball G q hq x).mpr ⟨d, fun _ _ => rfl, he.le⟩
  have heq : dot (objective G y) x = pairing u r := by
    rw [objective_eq G y x d (fun _ _ => rfl)]
    simp only [bill, pairing, u, hd]
  obtain ⟨ha,hb⟩ := matrix_small G q hbits
  obtain ⟨z,hz,hobj,hfit⟩ := dot_optimizer_bits _ _ ha hb
    (compact_unit_ball G hi hc q hq) ⟨x,hx⟩ (objective G y)
  obtain ⟨s,hs,hz'⟩ := greedy_step G q hi hc a hq y hy _ hz hobj hη
    ((hv.trans_eq heq.symm).trans_le (hobj x hx)) hcuts
  exact ⟨s,hs,z,hz',hfit⟩

#print axioms matrix_small
#print axioms bounded_response
end FlowLP
