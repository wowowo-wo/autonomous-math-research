import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.Size
import Mathlib.Data.Rat.Lemmas
import Mathlib.Data.Fintype.Option
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Common denominators for basic solutions

The bound depends only on the number of variables and the entry bound
of a nonsingular subsystem. It does not depend on the optimizing
objective or on the number of previously chosen tests.
-/

namespace FlowBits
open Finset Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {L : ℕ}

/-- The determinant of an n-by-n integer matrix with entries bounded by
2^L in absolute value is bounded by 2^(n(n+L)). This includes n = 0. -/
theorem determinant_bound (A : Matrix ι ι ℤ) (ha : ∀ i j, |A i j| ≤ 2 ^ L) :
    |A.det| ≤ 2 ^ (Fintype.card ι * (Fintype.card ι + L)) := by
  let n := Fintype.card ι
  have hc : Fintype.card (Equiv.Perm ι) ≤ (2 ^ n) ^ n := by
    have h := Fintype.card_le_of_injective
      (fun p : Equiv.Perm ι => (fun i => p i)) (fun _ _ he => Equiv.ext (congrFun he))
    rw [Fintype.card_fun] at h
    exact h.trans (Nat.pow_le_pow_left Nat.lt_two_pow_self.le _)
  have hc' : (Fintype.card (Equiv.Perm ι) : ℤ) ≤ (2 ^ n) ^ n := by exact_mod_cast hc
  rw [Matrix.det_apply']
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _σ : Equiv.Perm ι, ((2 : ℤ) ^ L) ^ n := by
      apply sum_le_sum
      intro σ _
      have hs : |(Equiv.Perm.sign σ : ℤ)| = 1 := by
        rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
      rw [abs_mul, Int.cast_id, hs, one_mul, abs_prod]
      exact (prod_le_prod₀ (fun i _ => abs_nonneg _) (fun i _ => ha (σ i) i)).trans_eq
        (by rw [prod_const, card_univ])
    _ = (Fintype.card (Equiv.Perm ι) : ℤ) * ((2 : ℤ) ^ L) ^ n := by
      rw [sum_const, card_univ, nsmul_eq_mul]
    _ ≤ ((2 : ℤ) ^ n) ^ n * ((2 : ℤ) ^ L) ^ n :=
      mul_le_mul_of_nonneg_right hc' (by positivity)
    _ = 2 ^ (Fintype.card ι * (Fintype.card ι + L)) := by
      rw [← mul_pow, ← pow_add, ← pow_mul, mul_comm (n + L) n]

/-- Cramer's determinants give one common integer denominator over
any field of characteristic zero. -/
theorem cramer_iff (K : Type*) [Field K] [CharZero K]
    (A : Matrix ι ι ℤ) (b : ι → ℤ) (hd : A.det ≠ 0) (x : ι → K) :
    (A.map fun z => (z : K)) *ᵥ x = (fun i => (b i : K)) ↔
      x = fun i => (A.cramer b i : K) / (A.det : K) := by
  let M := A.map (fun z => (z : K))
  let v := fun i => (b i : K)
  have hdet : M.det = (A.det : K) := (Int.cast_det A).symm
  have h0 : M.det ≠ 0 := hdet.symm ▸ Int.cast_ne_zero.mpr hd
  have he (i : ι) : M.cramer v i = (A.cramer b i : K) := by
    rw [Matrix.cramer_apply, Matrix.cramer_apply, Int.cast_det]
    congr 1
    ext j k
    simp only [M, v, Matrix.updateCol_apply, Matrix.map_apply]
    split <;> rfl
  have hr : (fun i => (A.cramer b i : K) / (A.det : K)) = M.det⁻¹ • M.cramer v := by
    funext i
    rw [Pi.smul_apply, smul_eq_mul, he, hdet, inv_mul_eq_div]
  rw [hr]
  change M *ᵥ x = v ↔ x = _
  constructor
  · intro hx
    rw [← hx, Matrix.cramer_eq_adjugate_mulVec, Matrix.mulVec_mulVec,
      Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec, inv_smul_smul₀ h0]
  · rintro rfl
    rw [Matrix.mulVec_smul, Matrix.mulVec_cramer, inv_smul_smul₀ h0]

/-- A single pair of integer data specifies both unique solutions. -/
theorem integer_system (A : Matrix ι ι ℤ) (b : ι → ℤ)
    (ha : ∀ i j, |A i j| ≤ 2 ^ L) (hb : ∀ i, |b i| ≤ 2 ^ L) (hd : A.det ≠ 0) :
    ∃ (d : ℤ) (z : ι → ℤ), d ≠ 0 ∧
      |d| ≤ 2 ^ (Fintype.card ι * (Fintype.card ι + L)) ∧
      (∀ i, |z i| ≤ 2 ^ (Fintype.card ι * (Fintype.card ι + L))) ∧
      (∀ x : ι → ℚ, (A.map fun a => (a : ℚ)) *ᵥ x = (fun i => (b i : ℚ)) ↔
        x = fun i => (z i : ℚ) / d) ∧
      (∀ x : ι → ℝ, (A.map fun a => (a : ℝ)) *ᵥ x = (fun i => (b i : ℝ)) ↔
        x = fun i => (z i : ℝ) / d) := by
  refine ⟨A.det, A.cramer b, hd, determinant_bound A ha, ?_, cramer_iff ℚ A b hd,
    cramer_iff ℝ A b hd⟩
  intro i
  rw [Matrix.cramer_apply]
  apply determinant_bound
  intro j k
  rw [Matrix.updateCol_apply]
  split
  · exact hb j
  · exact ha j k

#print axioms determinant_bound
#print axioms cramer_iff
#print axioms integer_system


/-- A uniform bound on numerators and positive denominators in reduced form. -/
def Small (L : ℕ) (r : ℚ) : Prop := |r.num| ≤ 2 ^ L ∧ r.den ≤ 2 ^ L

/-- Clear one row, including the right hand side. The coefficient of
the j-th position needs only the denominators of the other positions. -/
theorem clear_row (q : ι → ℚ) (hq : ∀ i, Small L (q i)) :
    ∃ (D : ℕ) (z : ι → ℤ), 0 < D ∧ D ≤ 2 ^ (Fintype.card ι * L) ∧
      (∀ i, |z i| ≤ 2 ^ (Fintype.card ι * L)) ∧
      ∀ i, (z i : ℚ) = (D : ℚ) * q i := by
  let d := fun i => (q i).den
  let t (i : ι) := ∏ j ∈ univ.erase i, d j
  let z (i : ι) := (q i).num * (t i : ℤ)
  have hprod (s : Finset ι) : (∏ j ∈ s, d j) ≤ (2 ^ L) ^ s.card :=
    (prod_le_prod (fun j _ => (hq j).2)).trans_eq (prod_const _)
  refine ⟨∏ i, d i, z, prod_pos (fun i _ => (q i).den_pos), ?_, ?_, ?_⟩
  · rw [pow_mul', ← card_univ (α := ι)]
    exact hprod _
  · intro i
    have h : (t i : ℤ) ≤ (2 ^ L) ^ (univ.erase i).card := by
      exact_mod_cast hprod (univ.erase i)
    have hc := card_erase_add_one (mem_univ i)
    rw [card_univ] at hc
    unfold z
    rw [abs_mul, abs_of_nonneg (Int.natCast_nonneg _)]
    apply (mul_le_mul (hq i).1 h (by positivity) (by positivity)).trans_eq
    rw [← pow_succ', hc, pow_mul' 2 (Fintype.card ι)]
  · intro i
    have hd : (d i : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (q i).den_pos.ne'
    have he : (∏ j, d j) = t i * d i := (prod_erase_mul _ _ (mem_univ i)).symm
    rw [he, Nat.cast_mul, mul_assoc]
    have hmul : (d i : ℚ) * q i = ((q i).num : ℚ) := by
      exact (congrArg ((d i : ℚ) * ·) (Rat.num_div_den (q i)).symm).trans
        (mul_div_cancel₀ _ hd)
    rw [hmul]
    simp only [z, Int.cast_mul, Int.cast_natCast, mul_comm]

/-- Integer coefficients for the scaled square system. The row factors
are positive, so the set of solutions is unchanged. -/
theorem clear_system (A : Matrix ι ι ℚ) (b : ι → ℚ)
    (ha : ∀ i j, Small L (A i j)) (hb : ∀ i, Small L (b i)) :
    ∃ (D : ι → ℕ) (B : Matrix ι ι ℤ) (c : ι → ℤ),
      (∀ i, 0 < D i) ∧
      (∀ i j, |B i j| ≤ 2 ^ ((Fintype.card ι + 1) * L)) ∧
      (∀ i, |c i| ≤ 2 ^ ((Fintype.card ι + 1) * L)) ∧
      (∀ i j, (B i j : ℚ) = (D i : ℚ) * A i j) ∧
      (∀ i, (c i : ℚ) = (D i : ℚ) * b i) := by
  let q (i : ι) : Option ι → ℚ := fun j => Option.elim j (b i) (A i)
  have h (i : ι) (j : Option ι) : Small L (q i j) := by
    cases j with
    | none => exact hb i
    | some j => exact ha i j
  choose D z hp _ hd he using fun i => clear_row (q i) (h i)
  simp only [Fintype.card_option] at hd
  exact ⟨D, Matrix.of (fun i j => z i (some j)), (fun i => z i none), hp,
    (fun i j => hd i (some j)), (fun i => hd i none),
    (fun i j => he i (some j)), (fun i => he i none)⟩

#print axioms clear_row
#print axioms clear_system


omit [DecidableEq ι] in
private theorem scale_iff {K : Type*} [Field K] [CharZero K]
    {A : Matrix ι ι K} {b : ι → K} {B : Matrix ι ι ℤ} {c : ι → ℤ} {D : ι → ℕ}
    (hp : ∀ i, 0 < D i)
    (hB : ∀ i j, (B i j : K) = (D i : K) * A i j)
    (hc : ∀ i, (c i : K) = (D i : K) * b i)
    (x : ι → K) :
    A *ᵥ x = b ↔ (B.map fun a => (a : K)) *ᵥ x = (fun i => (c i : K)) := by
  rw [funext_iff, funext_iff]
  apply forall_congr'
  intro i
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, hB, hc, mul_assoc, ← mul_sum]
  exact (mul_right_inj' (Nat.cast_ne_zero.mpr (hp i).ne' : (D i : K) ≠ 0)).symm

/-- For n equations with rational data of height at most 2^L, one
integer denominator and all numerators are bounded by
2^(n(n+(n+1)L)). This applies unchanged to a basis selected from any
number of constraints. -/
theorem rational_system (A : Matrix ι ι ℚ) (b : ι → ℚ)
    (ha : ∀ i j, Small L (A i j)) (hb : ∀ i, Small L (b i)) (hd : A.det ≠ 0) :
    ∃ (d : ℤ) (z : ι → ℤ), d ≠ 0 ∧
      |d| ≤ 2 ^ (Fintype.card ι * (Fintype.card ι + (Fintype.card ι + 1) * L)) ∧
      (∀ i, |z i| ≤ 2 ^ (Fintype.card ι * (Fintype.card ι + (Fintype.card ι + 1) * L))) ∧
      (∀ x : ι → ℚ, A *ᵥ x = b ↔ x = fun i => (z i : ℚ) / d) ∧
      (∀ x : ι → ℝ, (A.map fun a => (a : ℝ)) *ᵥ x = (fun i => (b i : ℝ)) ↔
        x = fun i => (z i : ℝ) / d) := by
  obtain ⟨D,B,c,hp,hB,hc,he,hf⟩ := clear_system A b ha hb
  have hn : B.det ≠ 0 := by
    have hh : (B.map fun a => (a : ℚ)) = Matrix.of (fun i j => (D i : ℚ) * A i j) := by
      ext i j
      exact he i j
    apply (Int.cast_ne_zero (α := ℚ)).mp
    rw [Int.cast_det, hh, Matrix.det_mul_column]
    exact mul_ne_zero (prod_ne_zero_iff.mpr fun i _ => Nat.cast_ne_zero.mpr (hp i).ne') hd
  obtain ⟨d,z,h0,hd',hz,hq,hr⟩ := integer_system B c hB hc hn
  refine ⟨d,z,h0,hd',hz,fun x => (scale_iff hp he hf x).trans (hq x),?_⟩
  intro x
  refine Iff.trans ?_ (hr x)
  apply scale_iff hp
  · intro i j
    simpa using congrArg (fun a : ℚ => (a : ℝ)) (he i j)
  · intro i
    simpa using congrArg (fun a : ℚ => (a : ℝ)) (hf i)

#print axioms rational_system


/-- Reduction to lowest terms never increases the bounds. -/
theorem small_quotient {a d : ℤ} (ha : |a| ≤ 2 ^ L) (hd : |d| ≤ 2 ^ L) (hn : d ≠ 0) :
    Small L ((a : ℚ) / d) := by
  rw [← Rat.divInt_eq_div]
  constructor
  · by_cases h : a = 0
    · simp [h, Rat.divInt_eq_div]
    have hdiv := Int.natAbs_le_of_dvd_ne_zero (Rat.num_dvd a hn) h
    rw [← Int.natCast_natAbs] at ha ⊢
    exact (Int.ofNat_le.mpr hdiv).trans ha
  · have hdiv := Int.natAbs_le_of_dvd_ne_zero (Rat.den_dvd a d) hn
    rw [Int.natAbs_natCast] at hdiv
    rw [← Int.natCast_natAbs] at hd
    exact hdiv.trans (by exact_mod_cast hd)

/-- Bit counts are for the magnitude of the reduced numerator and the
positive denominator. A signed encoding may store a separate sign bit. -/
theorem Small.bits {q : ℚ} (h : Small L q) :
    q.num.natAbs.size ≤ L + 1 ∧ q.den.size ≤ L + 1 := by
  have ht : 2 ^ L < (2 : ℕ) ^ (L + 1) := Nat.pow_lt_pow_right Nat.one_lt_two (Nat.lt_succ_self L)
  have hn := h.1
  rw [← Int.natCast_natAbs] at hn
  have hn' : q.num.natAbs ≤ 2 ^ L := by exact_mod_cast hn
  exact ⟨Nat.size_le.mpr (hn'.trans_lt ht), Nat.size_le.mpr (h.2.trans_lt ht)⟩

/-- Polynomial bit budget for an n-variable basic solution. -/
def solutionBits (n L : ℕ) := n * (n + (n + 1) * L) + 1

/-- Any real point where n independent rational constraints are tight
is rational with a bit bound independent of the number of available
constraints. No assumptions on inactive rows or the objective are needed. -/
theorem basic_solution {J : Type*} (A : Matrix J ι ℚ) (b : J → ℚ)
    (ha : ∀ i j, Small L (A i j)) (hb : ∀ i, Small L (b i))
    (rows : ι → J) (hd : (A.submatrix rows id).det ≠ 0)
    (x : ι → ℝ) (ht : ∀ i, ((A.map fun a => (a : ℝ)) *ᵥ x) (rows i) = (b (rows i) : ℝ)) :
    ∃ q : ι → ℚ, (∀ i, x i = (q i : ℝ)) ∧
      ∀ i, (q i).num.natAbs.size ≤ solutionBits (Fintype.card ι) L ∧
        (q i).den.size ≤ solutionBits (Fintype.card ι) L := by
  obtain ⟨d,z,h0,hd',hz,_,hr⟩ :=
    rational_system (A.submatrix rows id) (b ∘ rows) (fun i j => ha (rows i) j)
      (fun i => hb (rows i)) hd
  have hx := (hr x).mp (funext ht)
  refine ⟨fun i => (z i : ℚ) / d, ?_, fun i => (small_quotient (hz i) hd' h0).bits⟩
  intro i
  simpa using congrFun hx i

#print axioms small_quotient
#print axioms Small.bits
#print axioms basic_solution

end FlowBits
