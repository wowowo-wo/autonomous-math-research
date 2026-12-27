import Definitions.Def_TCS500_D_Analysis
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Data.Fintype.BigOperators
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

section Unit0
-- ryo.Affinity
/-! Finite path sums for TCS500 #347, using the benchmark's list-based pathMass. -/

namespace TCS500.Full.D
noncomputable section
open scoped BigOperators

variable {n t : Nat} {P Q : Chain n}

/-- The vector obtained by applying R to the all-ones vector t times. -/
def rowPower (R : Chain n) : Nat → Fin n → ℝ
  | 0, _ => 1
  | t + 1, s => ∑ j, R s j * rowPower R t j

theorem pathMass_nonneg (hP : symmetricChain P) (s : Fin n) (v : Fin t → Fin n) :
    0 ≤ pathMass P s v := by
  unfold pathMass
  apply Finset.prod_nonneg
  intro i _
  exact (hP.1 _ _).1

/-- Splitting at the first transition also changes the default value of getD.
Both defaults are irrelevant because the predecessor index is in bounds. -/
theorem pathMass_cons (R : Chain n) (s j : Fin n) (v : Fin t → Fin n) :
    pathMass R s (Fin.cons (α := fun _ : Fin (t + 1) => Fin n) j v) =
      R s j * pathMass R j v := by
  unfold pathMass
  rw [Fin.prod_univ_succ]
  simp only [Fin.val_zero, List.getD_cons_zero, Fin.cons_zero, Fin.val_succ,
    List.getD_cons_succ, Fin.cons_succ, List.ofFn_succ]
  apply congrArg (R s j * ·)
  refine Finset.prod_congr rfl ?_
  intro i _
  have hi : i.val < (j :: List.ofFn v).length := by
    rw [List.length_cons, List.length_ofFn]
    exact Nat.lt_succ_of_lt i.isLt
  simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]

/-- Expansion of the row sum for arbitrary real edge weights. -/
theorem sum_pathMass_eq_rowPower (R : Chain n) (t : Nat) (s : Fin n) :
    (∑ v : Fin t → Fin n, pathMass R s v) = rowPower R t s := by
  induction t generalizing s with
  | zero => rw [Fintype.sum_unique, pathMass, Fin.prod_univ_zero, rowPower]
  | succ t ih =>
    rw [← Equiv.sum_comp (Fin.consEquiv fun _ : Fin (t + 1) => Fin n) (pathMass R s),
      Fintype.sum_prod_type, rowPower]
    refine Finset.sum_congr rfl ?_
    intro j _
    rw [← ih j, Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro v _
    exact pathMass_cons R s j v

theorem sum_pathMass (hP : symmetricChain P) (t : Nat) (s : Fin n) :
    (∑ v : Fin t → Fin n, pathMass P s v) = 1 := by
  rw [sum_pathMass_eq_rowPower]
  induction t generalizing s with
  | zero => rw [rowPower]
  | succ t ih =>
    rw [rowPower]
    simp only [ih, mul_one]
    exact hP.2 s

/-- Kazakos' fixed-length affinity identity, with the initial state held fixed. -/
theorem kazakos (hP : symmetricChain P) (hQ : symmetricChain Q) (t : Nat) (s : Fin n) :
    (∑ v : Fin t → Fin n, Real.sqrt (pathMass P s v * pathMass Q s v)) =
      rowPower (fun i j => Real.sqrt (P i j * Q i j)) t s := by
  rw [← sum_pathMass_eq_rowPower]
  refine Finset.sum_congr rfl ?_
  intro v _
  unfold pathMass
  rw [← Finset.prod_mul_distrib]
  apply Real.sqrt_prod
  intro i _
  exact mul_nonneg (hP.1 _ _).1 (hQ.1 _ _).1

end
end TCS500.Full.D
end Unit0

section Unit1
-- ryo.Vote
/-!
# TCS500 347 — finite deterministic vote

The vote is calculated on the observed path, not on newly sampled paths.
The calculation of one uniform program and the error bounds for the
underlying randomized test are explicit mathematical obligations.
-/

open TCS500.Full.D
open scoped BigOperators Classical

namespace ryo.Test
noncomputable section

variable {n m : ℕ}

/-- A fractional rejection or acceptance probability, averaged under the
law of the observed path. The function may ignore a suffix of the path. -/
def mean (P : Chain n) (s : Fin n) (f : (Fin m → Fin n) → ℝ) :=
  ∑ v, pathMass P s v * f v

def vote (x : ℝ) : Bool := decide (1 / 2 ≤ x)

def bit (b : Bool) : ℝ := if b then 1 else 0

theorem vote_accept {x : ℝ} (hx : 0 ≤ x) : bit (vote x) ≤ 2 * x := by
  by_cases h : 1 / 2 ≤ x
  · simp only [vote, bit, decide_eq_true h, if_true]
    linarith
  · simp only [vote, bit, decide_eq_false h, Bool.false_eq_true, if_false]
    linarith

theorem vote_reject {x : ℝ} (hx : x ≤ 1) : 1 - bit (vote x) ≤ 2 * (1 - x) := by
  by_cases h : 1 / 2 ≤ x
  · simp only [vote, bit, decide_eq_true h, if_true]
    linarith
  · simp only [vote, bit, decide_eq_false h, Bool.false_eq_true, if_false]
    linarith

theorem vote_error {P : Chain n} (hP : symmetricChain P) (s : Fin n)
    (f : (Fin m → Fin n) → ℝ) (hf : ∀ v, 0 ≤ f v ∧ f v ≤ 1) :
    (mean P s (fun v => 1 - f v) ≤ 1/6 →
       2/3 ≤ mean P s (fun v => bit (vote (f v)))) ∧
    (mean P s f ≤ 1/6 → mean P s (fun v => bit (vote (f v))) ≤ 1/3) := by
  constructor
  · intro h
    have hle : 1 - mean P s (fun v => bit (vote (f v))) ≤
        2 * mean P s (fun v => 1 - f v) := by
      unfold mean
      conv => lhs; lhs; rw [← sum_pathMass hP m s]
      rw [← Finset.sum_sub_distrib, Finset.mul_sum]
      apply Finset.sum_le_sum
      intro v _
      have h' := mul_le_mul_of_nonneg_left (vote_reject (hf v).2) (pathMass_nonneg hP s v)
      linarith only [h']
    linarith only [h, hle]
  · intro h
    have hle : mean P s (fun v => bit (vote (f v))) ≤ 2 * mean P s f := by
      unfold mean
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro v _
      have h' := mul_le_mul_of_nonneg_left (vote_accept (hf v).1) (pathMass_nonneg hP s v)
      linarith only [h']
    linarith only [h, hle]

/-- Thresholding the likelihood without dividing by the reference mass.
Paths of zero reference mass cause no special case. -/
theorem small_likelihood {p q K : ℝ} (hp : 0 ≤ p) (hK : 0 ≤ K)
    (h : p ≤ K ^ 2 * q) : p ≤ K * Real.sqrt (p * q) := by
  by_cases hz : p = 0
  · simp [hz]
  have hq : 0 ≤ q := by
    by_contra! hneg
    exact hz (le_antisymm (h.trans (mul_nonpos_of_nonneg_of_nonpos
      (sq_nonneg K) hneg.le)) hp)
  have hsq : p ^ 2 ≤ (K * Real.sqrt (p * q)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (mul_nonneg hp hq)]
    nlinarith only [mul_le_mul_of_nonneg_left h hp]
  exact le_of_sq_le_sq hsq (mul_nonneg hK (Real.sqrt_nonneg _))

/-- A quantitative alternative-side estimate at one fixed horizon.
A separate likelihood test must control acceptance on the remaining paths. -/
theorem likelihood_bound {P Q : Chain n} (hP : symmetricChain P) (hQ : symmetricChain Q)
    (s : Fin n) (f : (Fin m → Fin n) → ℝ) (hf : ∀ v, f v ≤ 1)
    (K : ℝ) (hK : 0 ≤ K) :
    mean P s f ≤
      mean P s (fun v => if K ^ 2 * pathMass Q s v < pathMass P s v then f v else 0) +
      K * rowPower (fun i j => Real.sqrt (P i j * Q i j)) m s := by
  rw [← kazakos hP hQ]
  unfold mean
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro v _
  dsimp only
  split
  · exact le_add_of_nonneg_right (mul_nonneg hK (Real.sqrt_nonneg _))
  · rename_i h
    rw [mul_zero, zero_add]
    exact (mul_le_of_le_one_right (pathMass_nonneg hP s v) (hf v)).trans
      (small_likelihood (pathMass_nonneg hP s v) hK (le_of_not_gt h))

/-- Input tape in the order fixed by the benchmark. -/
def tape (ε : ℚ) (Q : Chain n) (s : Fin n) (v : Fin m → Fin n) : List ℝ :=
  [(n : ℝ), (ε.num : ℝ), (ε.den : ℝ)] ++
  (List.ofFn (fun i => List.ofFn (Q i))).flatten ++ [(s.val : ℝ)] ++
  List.ofFn (fun i => ((v i).val : ℝ))

/-- The machine obligation is separate from the two statistical estimates.
There must be common fuel for all observed paths and all coin strings. -/
def ComputesVote (p : List Atlas500.B.ROp) (ε : ℚ) (Q : Chain n) (s : Fin n)
    (f : (Fin m → Fin n) → ℝ) : Prop :=
  ∃ t : ℕ, ∀ v (r : Fin t → Bool),
    fixedRealRun p (tape ε Q s v) t r = some [bit (vote (f v))]

theorem coin_count {t : ℕ} (run : (Fin t → Bool) → Option (List ℝ))
    (b : Bool) (h : ∀ r, run r = some [bit b]) :
    (countTrue (fun r => run r = some [1]) : ℝ) = 2 ^ t * bit b := by
  have eq : (fun r => run r = some [1]) = (fun _ : Fin t → Bool => b = true) := by
    funext r
    rw [h r]
    cases b <;> simp [bit]
  rw [eq]
  cases b <;> simp [countTrue, bit, Fintype.card_bool]

theorem fixed_accept (P Q : Chain n) (ε : ℚ) (s : Fin n)
    (p : List Atlas500.B.ROp) (t : ℕ) (f : (Fin m → Fin n) → ℝ)
    (h : ∀ v (r : Fin t → Bool),
      fixedRealRun p (tape ε Q s v) t r = some [bit (vote (f v))]) :
    (∑ v : Fin m → Fin n, pathMass P s v *
      (countTrue (fun r => fixedRealRun p (tape ε Q s v) t r = some [1]) : ℝ) / 2^t) =
      mean P s (fun v => bit (vote (f v))) := by
  unfold mean
  refine Finset.sum_congr rfl ?_
  intro v _
  rw [coin_count _ _ (h v), mul_comm ((2:ℝ)^t), ← mul_assoc]
  exact mul_div_cancel_right₀ _ (pow_ne_zero t (by norm_num : (2 : ℝ) ≠ 0))

/-- Remaining finite horizon problem. The score depends on the known
reference and observed path only. No decision may use the alternative. -/
def FiniteVote : Prop :=
  ∃ (p : List Atlas500.B.ROp) (C : ℕ), Atlas500.B.ratProg p ∧
    ∀ n ≥ 2, ∀ ε : ℚ, 0 < ε → ε ≤ 1/4 → ∀ Q : Chain n, symmetricChain Q →
    ∀ s : Fin n, let m := ⌈(C*n : ℚ)/ε⌉₊
    ∃ f : (Fin m → Fin n) → ℝ, (∀ v, 0 ≤ f v ∧ f v ≤ 1) ∧
      ComputesVote p ε Q s f ∧ mean Q s (fun v => 1 - f v) ≤ 1/6 ∧
      ∀ P : Chain n, symmetricChain P → ε < discrepancy P Q → mean P s f ≤ 1/6

theorem markovIdentity_of_finiteVote (h : FiniteVote) : markovIdentity := by
  obtain ⟨p, C, hrat, hall⟩ := h
  refine ⟨p, C, hrat, ?_⟩
  intro n hn ε hε hsmall P Q hP hQ s
  obtain ⟨f, hf, ⟨t, ht⟩, hnull, halt⟩ := hall n hn ε hε hsmall Q hQ s
  refine ⟨t, ?_, ?_⟩
  · intro v r
    exact ⟨vote (f v), ht v r⟩
  · have heq := fixed_accept P Q ε s p t f ht
    constructor
    · intro he
      exact le_trans (by
        subst P
        exact (vote_error hQ s f hf).1 hnull) (ge_of_eq heq)
    · intro hsep
      exact le_trans (le_of_eq heq) ((vote_error hP s f hf).2 (halt P hP hsep))

end
end ryo.Test
end Unit1

section Unit2
-- ryo.Horizon
/-!
# Averaging over the internal stopping time of the test

The exceptional probabilities are averaged before using their bound.
An extra horizon of length zero and score one represents automatic
acceptance of the upper tail without reading beyond the budget.
-/

open TCS500.Full.D
open scoped BigOperators Classical

namespace ryo.Test
noncomputable section

variable {n m t : ℕ} {P Q : Chain n}

def firstSteps (h : t ≤ m) (v : Fin m → Fin n) : Fin t → Fin n :=
  fun i => v (Fin.castLE h i)

theorem mean_succ (P : Chain n) (s : Fin n) (f : (Fin (m + 1) → Fin n) → ℝ) :
    mean P s f =
      ∑ j, P s j * mean P j (fun v : Fin m → Fin n => f (Fin.cons j v)) := by
  unfold mean
  rw [← Equiv.sum_comp (Fin.consEquiv fun _ : Fin (m + 1) => Fin n)
        (fun v => pathMass P s v * f v), Fintype.sum_prod_type]
  refine Finset.sum_congr rfl ?_
  intro j _
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro v _
  change pathMass P s (Fin.cons j v : Fin (m+1) → Fin n) * _ = _
  rw [pathMass_cons, mul_assoc]
  rfl

theorem mean_firstSteps (hP : symmetricChain P) (s : Fin n)
    (h : t ≤ m) (f : (Fin t → Fin n) → ℝ) :
    mean P s (fun v => f (firstSteps h v)) = mean P s f := by
  induction t generalizing m s with
  | zero =>
    let u : Fin 0 → Fin n := Fin.elim0
    have hc (x : Fin 0 → Fin n) : f x = f u := congrArg f (Subsingleton.elim _ _)
    have hf : f = fun _ => f u := funext hc
    conv => lhs; arg 3; ext v; rw [hc (firstSteps h v)]
    conv => rhs; rw [hf]
    unfold mean
    rw [← Finset.sum_mul, ← Finset.sum_mul, sum_pathMass hP, sum_pathMass hP]
  | succ t ih =>
    cases m with
    | zero => omega
    | succ m =>
      have h' : t ≤ m := Nat.le_of_succ_le_succ h
      rw [mean_succ, mean_succ P s f]
      refine Finset.sum_congr rfl ?_
      intro j _
      apply congrArg (P s j * ·)
      rw [← ih j h' (fun v : Fin t → Fin n => f (Fin.cons j v))]
      apply congrArg (mean P j)
      funext v
      apply congrArg f
      funext i
      refine Fin.cases ?_ (fun i => ?_) i
      · change (Fin.cons j v : Fin (m+1) → Fin n) 0 = _
        simp only [Fin.cons_zero]
      · change (Fin.cons j v : Fin (m+1) → Fin n) (Fin.castLE h' i).succ = _
        simp only [Fin.cons_succ, firstSteps]

/-- A finite mixture of tests of prefixes. Each conditional score has
already integrated out all auxiliary randomness except the horizon. -/
structure Schedule (n m : ℕ) where
  k : ℕ
  w : Fin k → ℝ
  pos : ∀ i, 0 ≤ w i
  total : ∑ i, w i = 1
  len : Fin k → ℕ
  fits : ∀ i, len i ≤ m
  score : ∀ i, (Fin (len i) → Fin n) → ℝ
  valid : ∀ i v, 0 ≤ score i v ∧ score i v ≤ 1

namespace Schedule

variable (a : Schedule n m)

def mix (v : Fin m → Fin n) : ℝ :=
  ∑ i, a.w i * a.score i (firstSteps (a.fits i) v)

theorem mix_bounds (v : Fin m → Fin n) : 0 ≤ a.mix v ∧ a.mix v ≤ 1 := by
  constructor
  · exact Finset.sum_nonneg fun i _ => mul_nonneg (a.pos i) (a.valid i _).1
  · unfold mix
    exact (Finset.sum_le_sum (fun i _ => mul_le_of_le_one_right (a.pos i)
      (a.valid i (firstSteps (a.fits i) v)).2)).trans_eq a.total

theorem mean_mix (hP : symmetricChain P) (s : Fin n) :
    mean P s a.mix = ∑ i, a.w i * mean P s (a.score i) := by
  unfold mix
  conv => lhs; unfold mean; enter [2, v]; rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl ?_
  intro i _
  rw [← mean_firstSteps hP s (a.fits i) (a.score i)]
  unfold mean
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro v _
  exact mul_left_comm _ _ _

def excess (P Q : Chain n) (s : Fin n) (K : Fin a.k → ℝ) (i : Fin a.k) :=
  mean P s (fun v : Fin (a.len i) → Fin n =>
    if K i ^ 2 * pathMass Q s v < pathMass P s v then a.score i v else 0)

def overlap (P Q : Chain n) (s : Fin n) (K : Fin a.k → ℝ) (i : Fin a.k) :=
  K i * rowPower (fun u v => Real.sqrt (P u v * Q u v)) (a.len i) s

theorem sound (hP : symmetricChain P) (hQ : symmetricChain Q) (s : Fin n)
    (K : Fin a.k → ℝ) (hK : ∀ i, 0 ≤ K i)
    (bound : (∑ i, a.w i * a.excess P Q s K i) +
      (∑ i, a.w i * a.overlap P Q s K i) ≤ 1/6) :
    mean P s a.mix ≤ 1/6 := by
  rw [mean_mix a hP]
  apply le_trans _ bound
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left
    (likelihood_bound hP hQ s (a.score i) (fun v => (a.valid i v).2) _ (hK i)) (a.pos i)

end Schedule

/-- Uniform program semantics and two scalar risk estimates, with no
per-horizon control of acceptance on high likelihood paths required. -/
def StoppedTest : Prop :=
  ∃ (p : List Atlas500.B.ROp) (C : ℕ), Atlas500.B.ratProg p ∧
    ∀ n ≥ 2, ∀ ε : ℚ, 0 < ε → ε ≤ 1/4 → ∀ Q : Chain n, symmetricChain Q →
    ∀ s : Fin n, let m := ⌈(C*n : ℚ)/ε⌉₊
    ∃ a : Schedule n m, ComputesVote p ε Q s a.mix ∧
      5/6 ≤ ∑ i, a.w i * mean Q s (a.score i) ∧
      ∀ P : Chain n, symmetricChain P → ε < discrepancy P Q →
        ∃ K : Fin a.k → ℝ, (∀ i, 0 ≤ K i) ∧
          (∑ i, a.w i * a.excess P Q s K i) + (∑ i, a.w i * a.overlap P Q s K i) ≤ 1/6

theorem markovIdentity_of_stoppedTest (h : StoppedTest) : markovIdentity := by
  apply markovIdentity_of_finiteVote
  obtain ⟨p, C, hp, h⟩ := h
  refine ⟨p, C, hp, ?_⟩
  intro n hn ε he he' Q hQ s
  obtain ⟨a, prog, null, alt⟩ := h n hn ε he he' Q hQ s
  refine ⟨a.mix, a.mix_bounds, prog, ?_, ?_⟩
  · rw [← a.mean_mix hQ s] at null
    unfold mean at null ⊢
    simp only [mul_sub, mul_one, Finset.sum_sub_distrib, sum_pathMass hQ]
    linarith
  · intro P hP hs
    obtain ⟨K, hK, bound⟩ := alt P hP hs
    exact a.sound hP hQ s K hK bound

end
end ryo.Test
end Unit2

section Unit3
-- ryo.MarkovVisits
/-! Departure counts and finite path expectations. -/
open TCS500.Full.D
namespace ryo.Test
noncomputable section
variable {n t : ℕ}

def visits (s : Fin n) {t : ℕ} (v : Fin t → Fin n) (i : Fin n) : ℕ :=
  match t with
  | 0 => 0
  | k+1 => (if s = i then 1 else 0) + visits (v 0) (fun j : Fin k => v j.succ) i

@[simp] theorem visits_zero (s : Fin n) (v : Fin 0 → Fin n) (i : Fin n) :
    visits s v i = 0 := by rw [visits]

theorem visits_cons (s j : Fin n) (v : Fin t → Fin n) (i : Fin n) :
    visits s (Fin.cons (α := fun _ : Fin (t+1) => Fin n) j v) i =
      (if s = i then 1 else 0) + visits j v i := by
  rw [visits]
  simp

theorem total_visits (s : Fin n) (v : Fin t → Fin n) :
    ∑ i, (visits s v i : ℝ) = t := by
  induction t generalizing s with
  | zero => simp
  | succ t ih =>
    obtain ⟨⟨j,w⟩,rfl⟩ := (Fin.consEquiv fun _ : Fin (t+1) => Fin n).surjective v
    change ∑ i, (visits s (Fin.cons j w : Fin (t+1) → Fin n) i : ℝ) = _
    simp [visits_cons, Finset.sum_add_distrib, ih, add_comm]

end
end ryo.Test
end Unit3

section Unit4
-- ryo.MarkovMoments
/-! A finite Poisson equation estimate for additive functionals. -/
open TCS500.Full.D
namespace ryo.Test
noncomputable section
variable {n t T : ℕ} {Q : Chain n}

abbrev Path (n t : ℕ) := Fin t → Fin n

theorem avg_add (Q : Chain n) (s : Fin n) (f g : Path n t → ℝ) :
    mean Q s (fun v => f v + g v) = mean Q s f + mean Q s g := by
  simp only [mean,mul_add,Finset.sum_add_distrib]

theorem avg_scale (Q : Chain n) (s : Fin n) (a : ℝ) (f : Path n t → ℝ) :
    mean Q s (fun v => a * f v) = a * mean Q s f := by
  simp only [mean,Finset.mul_sum,mul_left_comm a]

theorem avg_const (hQ : symmetricChain Q) (s : Fin n) (a : ℝ) :
    mean Q s (fun _ : Path n t => a) = a := by
  rw [mean,← Finset.sum_mul,sum_pathMass hQ,one_mul]

theorem avg_sum (Q : Chain n) (s : Fin n) (f : Path n t → Fin n → ℝ) :
    mean Q s (fun v => ∑ i, f v i) = ∑ i, mean Q s (fun v => f v i) := by
  simp only [mean,Finset.mul_sum]
  rw [Finset.sum_comm]

theorem avg_mono (hQ : symmetricChain Q) (s : Fin n) {f g : Path n t → ℝ}
    (h : ∀ v, f v ≤ g v) : mean Q s f ≤ mean Q s g :=
  Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left (h v) (pathMass_nonneg hQ s v)

def cost (a : Fin n → ℝ) (s : Fin n) (v : Path n t) := ∑ i, (visits s v i : ℝ) * a i

theorem cost_cons (a : Fin n → ℝ) (s j : Fin n) (v : Path n t) :
    cost a s (Fin.cons j v : Path n (t+1)) = a s + cost a j v := by
  simp [cost,visits_cons,add_mul,Finset.sum_add_distrib,ite_mul]

def expected (Q : Chain n) (a : Fin n → ℝ) (t : ℕ) (s : Fin n) :=
  mean Q s (fun v : Path n t => cost a s v)

theorem exp_step (hQ : symmetricChain Q) (a : Fin n → ℝ) (t : ℕ) (s : Fin n) :
    expected Q a (t+1) s = a s + ∑ j, Q s j * expected Q a t j := by
  rw [expected,mean_succ]
  simp only [cost_cons,avg_add,avg_const hQ,mul_add,Finset.sum_add_distrib,← Finset.sum_mul,
    hQ.2,one_mul,expected]

theorem avg_row_abs (hQ : symmetricChain Q) (s : Fin n) {f : Fin n → ℝ} {B : ℝ}
    (h : ∀ j, |f j| ≤ B) : |∑ j, Q s j * f j| ≤ B := by
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ j, Q s j * B := by
      refine Finset.sum_le_sum fun j _ => ?_
      rw [abs_mul,abs_of_nonneg (hQ.1 s j).1]
      exact mul_le_mul_of_nonneg_left (h j) (hQ.1 s j).1
    _ = B := by rw [← Finset.sum_mul,hQ.2,one_mul]

theorem exp_bound (hQ : symmetricChain Q) (hT : 0 < T)
    (a u : Fin n → ℝ) (B : ℝ) (hb : 0 ≤ B) (hu : ∀ i, |u i| ≤ B)
    (he : ∀ i, u i = a i + (1 - 1 / (2*(T:ℝ))) * ∑ j, Q i j * u j)
    (ht : t ≤ T) (s : Fin n) : |expected Q a t s| ≤ 3*B := by
  have hpos : 0 < (T:ℝ) := by exact_mod_cast hT
  let d := 1 / (2*(T:ℝ))
  have hd : 0 ≤ d := by unfold d; positivity
  have h (k : ℕ) (i : Fin n) : |expected Q a k i - u i| ≤ B + k*d*B := by
    induction k generalizing i with
    | zero =>
      simpa [expected,cost,mean] using hu i
    | succ k ih =>
      have e : expected Q a (k+1) i - u i =
          (∑ j, Q i j * (expected Q a k j - u j)) + d * ∑ j, Q i j * u j := by
        rw [exp_step hQ,he i]
        simp only [mul_sub,Finset.sum_sub_distrib,d]
        ring
      rw [e,Nat.cast_succ]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul,abs_of_nonneg hd]
      refine (add_le_add (avg_row_abs hQ i ih)
        (mul_le_mul_of_nonneg_left (avg_row_abs hQ i hu) hd)).trans ?_
      exact le_of_eq (by ring)
  have ht' : (t:ℝ)*d ≤ 1 := by
    rw [show d = 1 / (2*(T:ℝ)) from rfl,← mul_div_assoc,div_le_iff₀ (by positivity : (0:ℝ)<2*T)]
    linarith [show (t:ℝ) ≤ T by exact_mod_cast ht]
  have aux := abs_add_le (expected Q a t s - u s) (u s)
  rw [sub_add_cancel] at aux
  linarith only [aux,h t s,hu s,mul_le_mul_of_nonneg_right ht' hb]

theorem moment_bound (hQ : symmetricChain Q)
    (a b : Fin n → ℝ) (B : ℝ) (ha : ∀ i, |a i| ≤ 1)
    (hle : ∀ i, |a i| ≤ b i)
    (hex : ∀ k ≤ t, ∀ i, |expected Q a k i| ≤ 3*B) (s : Fin n) :
    mean Q s (fun v : Path n t => cost a s v ^ 2) ≤
      (1+6*B)*expected Q b t s := by
  induction t generalizing s with
  | zero => simp [mean,cost,expected]
  | succ t ih =>
    rw [mean_succ,expected,mean_succ,Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j _
    rw [← mul_assoc, mul_comm (1+6*B),mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (hQ.1 s j).1
    simp only [cost_cons,add_sq,avg_add,avg_const hQ,avg_scale]
    have e : 2*a s*expected Q a t j ≤ 2*b s*(3*B) := by
      apply (le_abs_self _).trans
      rw [abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
      exact mul_le_mul (mul_le_mul_of_nonneg_left (hle s) (by norm_num)) (hex t (by omega) j)
        (abs_nonneg _) (mul_nonneg (by norm_num) ((abs_nonneg _).trans (hle s)))
    have r : a s ^ 2 ≤ b s := by
      rw [← sq_abs,sq]
      exact (mul_le_of_le_one_right (abs_nonneg _) (ha s)).trans (hle s)
    have prev := ih (fun k hk => hex k (by omega)) j
    unfold expected at e prev
    linarith only [e,prev,r]

end
end ryo.Test
end Unit4

section Unit5
-- ryo.MarkovGreen
/-! The Green kernel at a geometric killing time with mean 2t. -/

open TCS500.Full.D
namespace ryo.Test
noncomputable section

structure Green {n : ℕ} (Q : Chain n) (t : ℕ) where
  G : Chain n
  pos : ∀ s i, 0 ≤ G s i
  diag : ∀ s i, G s i ≤ G i i
  one : ∀ i, 1 ≤ G i i
  symm : ∀ i j, G i j = G j i
  eqn : ∀ s i, G s i = (if s = i then 1 else 0) + (1 - 1 / (2*(t:ℝ))) * ∑ j, Q s j * G j i
  total : ∀ s, ∑ i, G s i = 2*(t:ℝ)

variable {n t : ℕ} {Q : Chain n}

theorem green_discount (ht : 0 < t) :
    0 ≤ 1 - 1 / (2*(t:ℝ)) ∧ 1 - 1 / (2*(t:ℝ)) < 1 := by
  have ht' : (1 : ℝ) ≤ t := by exact_mod_cast ht
  exact ⟨sub_nonneg.mpr ((div_le_iff₀ (by positivity)).mpr (by linarith)),
    sub_lt_self _ (by positivity)⟩

private def greenSystem (Q : Chain n) (r : ℝ) :
    (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ) where
  toFun f s := f s - r * ∑ j, Q s j * f j
  map_add' := by
    intro x y
    ext s
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
    ring
  map_smul' := by
    intro a x
    ext s
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    simp_rw [mul_left_comm (Q s _) a]
    rw [← Finset.mul_sum]
    ring

private theorem green_minimum (hQ : symmetricChain Q) {r : ℝ} (hr : 0 ≤ r) (hr' : r < 1)
    {f : Fin n → ℝ} (hf : ∀ s, 0 ≤ greenSystem Q r f s) (i : Fin n) : 0 ≤ f i := by
  obtain ⟨s, _, hs⟩ := Finset.exists_min_image Finset.univ f ⟨i, Finset.mem_univ _⟩
  refine le_trans ?_ (hs i (Finset.mem_univ _))
  have he : f s ≤ ∑ j, Q s j * f j := by
    calc
      _ = ∑ j, Q s j * f s := by rw [← Finset.sum_mul, hQ.2 s, one_mul]
      _ ≤ _ := Finset.sum_le_sum (fun j hj =>
        mul_le_mul_of_nonneg_left (hs j hj) (hQ.1 s j).1)
  have hle : r * f s ≤ f s :=
    (mul_le_mul_of_nonneg_left he hr).trans (sub_nonneg.mp (hf s))
  apply nonneg_of_mul_nonneg_right _ (sub_pos.mpr hr')
  rw [sub_mul, one_mul]
  exact sub_nonneg.mpr hle

private theorem green_adjoint (hQ : symmetricChain Q) (r : ℝ) (x y : Fin n → ℝ) :
    ∑ i, x i * greenSystem Q r y i = ∑ i, y i * greenSystem Q r x i := by
  change ∑ i, x i * (y i - r * ∑ j, Q i j * y j) =
    ∑ i, y i * (x i - r * ∑ j, Q i j * x j)
  simp only [mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
  congr 1
  · exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [(hQ.1 j i).2]
    ring

theorem exists_green (hQ : symmetricChain Q) (ht : 0 < t) : Nonempty (Green Q t) := by
  let r := 1 - 1 / (2*(t:ℝ))
  let L := greenSystem Q r
  obtain ⟨hr,hr'⟩ := green_discount ht
  have inj : Function.Injective L := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro f hf
    have hz {z : Fin n → ℝ} (h : L z = 0) : ∀ s, 0 ≤ z s :=
      green_minimum hQ hr hr' (fun s => (congrFun h s).symm.le)
    ext s
    exact le_antisymm (neg_nonneg.mp (hz (z := -f) (by rw [map_neg,hf,neg_zero]) s)) (hz hf s)
  have sur : Function.Surjective L := LinearMap.injective_iff_surjective.mp inj
  choose col hc using fun i : Fin n => sur (fun s => if s = i then 1 else 0)
  let G (s i : Fin n) := col i s
  have he (s i : Fin n) :
      G s i = (if s = i then 1 else 0) + r * ∑ j, Q s j * G j i :=
    sub_eq_iff_eq_add.mp (congrFun (hc i) s)
  have pos (s i : Fin n) : 0 ≤ G s i := by
    apply green_minimum hQ hr hr' (f := col i) _ s
    intro k
    change 0 ≤ L (col i) k
    rw [hc]
    by_cases e : k = i <;> simp [e]
  have one (i : Fin n) : 1 ≤ G i i := by
    rw [he i i, if_pos rfl]
    exact le_add_of_nonneg_right (mul_nonneg hr (Finset.sum_nonneg fun j _ =>
      mul_nonneg (hQ.1 i j).1 (pos j i)))
  have diag (s i : Fin n) : G s i ≤ G i i := by
    obtain ⟨k, _, hk⟩ := Finset.exists_max_image Finset.univ (col i) ⟨i, Finset.mem_univ _⟩
    refine (hk s (Finset.mem_univ _)).trans ?_
    by_cases e : k = i
    · rw [e]
    have hm : ∑ j, Q k j * G j i ≤ G k i := by
      calc
        _ ≤ ∑ j, Q k j * G k i := Finset.sum_le_sum fun j hj =>
          mul_le_mul_of_nonneg_left (hk j hj) (hQ.1 k j).1
        _ = _ := by rw [← Finset.sum_mul, hQ.2 k, one_mul]
    have hpos : 0 < G k i := lt_of_lt_of_le (lt_of_lt_of_le zero_lt_one (one i))
      (hk i (Finset.mem_univ _))
    have hlt : r * (∑ j, Q k j * G j i) < G k i :=
      (mul_le_mul_of_nonneg_left hm hr).trans_lt (mul_lt_of_lt_one_left hpos hr')
    have heq := he k i
    rw [if_neg e, zero_add] at heq
    exact False.elim (hlt.ne heq.symm)
  have sym (i j : Fin n) : G i j = G j i := by
    have h := green_adjoint hQ r (col j) (col i)
    change ∑ k, col j k * L (col i) k = ∑ k, col i k * L (col j) k at h
    simpa only [hc, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
      if_true] using h
  have total (s : Fin n) : ∑ i, G s i = 2*(t:ℝ) := by
    have eq : L (fun j => ∑ i, G j i) = L (fun _ => 2*(t:ℝ)) := by
      ext k
      change (∑ i, G k i) - r * (∑ j, Q k j * ∑ i, G j i) =
        2*(t:ℝ) - r * ∑ j, Q k j * (2*(t:ℝ))
      rw [← Finset.sum_mul, hQ.2 k, one_mul]
      have ha : ∑ i, G k i = 1 + r * ∑ j, Q k j * ∑ i, G j i := by
        rw [Finset.sum_congr (rfl : (Finset.univ : Finset (Fin n)) = Finset.univ) (fun i _ => he k i),
          Finset.sum_add_distrib, Finset.sum_ite_eq, if_pos (Finset.mem_univ _),
          ← Finset.mul_sum, Finset.sum_comm]
        simp only [Finset.mul_sum]
      rw [ha, add_sub_cancel_right]
      change 1 = 2*(t:ℝ) - (1 - 1 / (2*(t:ℝ))) * (2*(t:ℝ))
      rw [sub_mul, div_mul_cancel₀ _ (by positivity : 2*(t:ℝ) ≠ 0)]
      ring
    exact congrFun (inj eq) s
  exact ⟨⟨G,pos,diag,one,sym,he,total⟩⟩

end
end ryo.Test
end Unit5

section Unit6
-- ryo.MarkovResistance
/-! Diagonal and two-point second moments at a fixed deterministic horizon.
The geometric kernel is used only as a potential. -/
open TCS500.Full.D
namespace ryo.Test.Green
noncomputable section
variable {n T : ℕ} {Q : Chain n}

def rho (T : ℕ) : ℝ := 1 - 1 / (2*(T:ℝ))

theorem rho_bounds (ht : 0 < T) : 0 ≤ rho T ∧ rho T < 1 := by
  have t : (1:ℝ) ≤ T := by exact_mod_cast ht
  have h : (0:ℝ) < 2*T := by linarith
  unfold rho
  exact ⟨sub_nonneg.mpr ((div_le_iff₀ h).mpr (by linarith)),sub_lt_self _ (by positivity)⟩

variable (G : Green Q T)

def diagG (i : Fin n) := G.G i i
def drop (i j : Fin n) := G.G i i - G.G j i
def resistance (i j : Fin n) := G.drop i j + G.drop j i
theorem drop_nn (i j : Fin n) : 0 ≤ G.drop i j := sub_nonneg.mpr (G.diag j i)
theorem res_nn (i j : Fin n) : 0 ≤ G.resistance i j :=
  add_nonneg (G.drop_nn i j) (G.drop_nn j i)

theorem drop_sum (hQ : symmetricChain Q) (ht : 0 < T) (i : Fin n) :
    (∑ j, Q i j * G.drop i j) ≤ 1 := by
  simp only [drop,mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul,hQ.2,one_mul]
  have h := G.eqn i i
  rw [if_pos rfl] at h
  have hh : 0 ≤ ∑ j, Q i j * G.G j i :=
    Finset.sum_nonneg fun j _ => mul_nonneg (hQ.1 i j).1 (G.pos j i)
  have hh' := mul_le_of_le_one_left hh (rho_bounds ht).2.le
  unfold rho at hh'
  linarith only [h, hh']

theorem trace_bound (hQ : symmetricChain Q) (ht : 0 < T) :
    (∑ i, ∑ j, Q i j * G.resistance i j) ≤ 2 * (n:ℝ) := by
  have h : (∑ i, ∑ j, Q i j * G.drop i j) ≤ (n:ℝ) := by
    simpa using Finset.sum_le_sum (s := Finset.univ) fun i _ => G.drop_sum hQ ht i
  have he : (∑ i, ∑ j, Q i j * G.drop j i) = ∑ i, ∑ j, Q i j * G.drop i j := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by rw [(hQ.1 _ _).2]
  simp only [resistance,mul_add,Finset.sum_add_distrib,he]
  linarith

theorem diff_le (hQ : symmetricChain Q) (ht : 0 < T) (s i j : Fin n) :
    G.G s i - G.G s j ≤ G.drop i j := by
  let u (k : Fin n) := G.G k i - G.G k j
  obtain ⟨k,_,hk⟩ := Finset.exists_max_image Finset.univ u ⟨s,Finset.mem_univ _⟩
  change u s ≤ _
  refine (hk s (Finset.mem_univ _)).trans ?_
  by_cases h : k = i
  · subst k
    simp only [u,drop,G.symm i j,le_refl]
  by_contra! hx
  have hp := (G.drop_nn i j).trans_lt hx
  have ha : (∑ y, Q k y * u y) ≤ u k := by
    calc
      _ ≤ ∑ y, Q k y * u k := Finset.sum_le_sum fun y hy =>
        mul_le_mul_of_nonneg_left (hk y hy) (hQ.1 k y).1
      _ = _ := by rw [← Finset.sum_mul,hQ.2,one_mul]
  have he : u k ≤ rho T * ∑ y, Q k y * u y := by
    change G.G k i - G.G k j ≤ _
    rw [G.eqn k i,G.eqn k j,if_neg h]
    simp only [u,mul_sub,Finset.sum_sub_distrib,rho]
    split <;> linarith
  exact (not_lt_of_ge (he.trans (mul_le_mul_of_nonneg_left ha (rho_bounds ht).1)))
    (mul_lt_of_lt_one_left hp (rho_bounds ht).2)

def ind (i j : Fin n) : ℝ := if j=i then 1 else 0

theorem cost_ind {t : ℕ} (s i : Fin n) (v : Path n t) :
    cost (ind i) s v = visits s v i := by simp [cost,ind]

theorem count_mean (hQ : symmetricChain Q) (ht : 0 < T) (s i : Fin n) :
    mean Q s (fun v : Path n T => (visits s v i : ℝ)) ≤ 3 * G.diagG i := by
  have h := exp_bound hQ ht (ind i) (fun s => G.G s i) (G.diagG i)
    (G.pos i i) (fun j => by rw [abs_of_nonneg (G.pos j i)];exact G.diag j i)
    (fun j => G.eqn j i) le_rfl s
  simpa only [expected,cost_ind] using (le_abs_self _).trans h

theorem count_sq (hQ : symmetricChain Q) (ht : 0 < T) (s i : Fin n) :
    mean Q s (fun v : Path n T => (visits s v i : ℝ)^2) ≤
      (1+6*G.diagG i)*mean Q s (fun v : Path n T => (visits s v i : ℝ)) := by
  have h := moment_bound (t := T) hQ (ind i) (ind i) (G.diagG i)
    (fun j => by unfold ind;split <;> norm_num) (fun j => by unfold ind;split <;> norm_num)
    (fun _ hk j => exp_bound hQ ht (ind i) (fun k => G.G k i) (G.diagG i) (G.pos i i)
      (fun k => by rw [abs_of_nonneg (G.pos k i)];exact G.diag k i)
      (fun k => G.eqn k i) hk j) s
  simpa only [expected,cost_ind] using h

theorem diff_sq (hQ : symmetricChain Q) (ht : 0 < T) (s i j : Fin n) :
    mean Q s (fun v : Path n T => ((visits s v i : ℝ)-visits s v j)^2) ≤
      (1+6*G.resistance i j)*(3 * (G.diagG i + G.diagG j)) := by
  let a := fun k => ind i k - ind j k
  let b := fun k => ind i k + ind j k
  let u := fun k => G.G k i - G.G k j
  have hu (k) : |u k| ≤ G.resistance i j := by
    rw [abs_le]
    unfold u resistance
    constructor <;> linarith [G.diff_le hQ ht k i j,G.diff_le hQ ht k j i,G.drop_nn i j,G.drop_nn j i]
  have he (k) : u k = a k + (1-1/(2*(T:ℝ))) * ∑ l, Q k l * u l := by
    change G.G k i - G.G k j = _
    rw [G.eqn k i,G.eqn k j]
    simp only [u,a,ind,mul_sub,Finset.sum_sub_distrib]
    ring
  have h := moment_bound (t := T) hQ a b (G.resistance i j)
    (fun k => by unfold a ind;split <;> split <;> norm_num)
    (fun k => by unfold a b ind;split <;> split <;> norm_num)
    (fun _ hk k => exp_bound hQ ht a u _ (G.res_nn i j) hu he hk k) s
  have hx (v : Path n T) : cost a s v = (visits s v i : ℝ)-visits s v j := by
    simp only [a,cost,mul_sub,Finset.sum_sub_distrib]
    rw [← cost_ind s i v,← cost_ind s j v];rfl
  have hy (v : Path n T) : cost b s v = (visits s v i : ℝ)+visits s v j := by
    simp only [b,cost,mul_add,Finset.sum_add_distrib]
    rw [← cost_ind s i v,← cost_ind s j v];rfl
  simp only [hx,expected,hy,avg_add] at h
  refine h.trans (mul_le_mul_of_nonneg_left ?_ (by have := G.res_nn i j;positivity))
  linarith only [G.count_mean hQ ht s i,G.count_mean hQ ht s j]

end
end ryo.Test.Green
end Unit6

section Unit7
-- ryo.MarkovSpectrum
/-! Bound the sum of squares after applying a real symmetric matrix using the square of
the supremum appearing in the TCS500 discrepancy. -/

open Matrix
namespace ryo.Test
noncomputable section

variable {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)

def magnitudes : Set ℝ :=
  {v : ℝ | ∃ (l : ℝ) (x : Fin n → ℝ), x ≠ 0 ∧ v = |l| ∧ A *ᵥ x = l • x}

theorem magnitudes_bounded : BddAbove (magnitudes A) := by
  apply (A.finite_spectrum.image (fun x => |x|)).bddAbove.mono
  rintro _ ⟨l, x, hx, rfl, h⟩
  refine ⟨l, ?_, rfl⟩
  rw [← Matrix.spectrum_toLin', ← Module.End.hasEigenvalue_iff_mem_spectrum,
      Module.End.hasEigenvalue_iff]
  intro he
  have hxmem : x ∈ Module.End.eigenspace A.toLin' l := Module.End.mem_eigenspace_iff.mpr h
  rw [he] at hxmem
  exact hx hxmem

theorem eigenvalue_le_sup (hA : A.IsHermitian) (i : Fin n) :
    |hA.eigenvalues i| ≤ sSup (magnitudes A) := by
  apply le_csSup (magnitudes_bounded A)
  refine ⟨_, ⇑(hA.eigenvectorBasis i), ?_, rfl, hA.mulVec_eigenvectorBasis i⟩
  intro h
  apply hA.eigenvectorBasis.orthonormal.ne_zero i
  ext j
  exact congrFun h j

theorem spectral_step (hA : A.IsHermitian) (x : Fin n → ℝ) :
    ∑ j, (A *ᵥ x) j ^ 2 ≤ sSup (magnitudes A) ^ 2 * ∑ j, x j ^ 2 := by
  let b := hA.eigenvectorBasis
  have parseval (y : Fin n → ℝ) :
      ∑ i, (⇑(b i) ⬝ᵥ y) ^ 2 = ∑ j, y j ^ 2 := by
    simpa only [PiLp.inner_apply, Real.inner_apply, WithLp.ofLp_toLp,
      EuclideanSpace.real_norm_sq_eq, dotProduct] using
      b.sum_sq_inner_right (WithLp.toLp 2 y)
  rw [← parseval, ← parseval x, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  have ht : Aᵀ = A := by simpa only [IsHermitian, conjTranspose_eq_transpose_of_trivial] using hA
  rw [dotProduct_mulVec, ← mulVec_transpose, ht]
  unfold b
  rw [hA.mulVec_eigenvectorBasis, smul_dotProduct, smul_eq_mul, mul_pow]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  rw [← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (eigenvalue_le_sup A hA i) _

end
end ryo.Test
end Unit7

section Unit8
-- ryo.MarkovDecay
/-! Fixed-length affinity decay for the symmetric chains of TCS500 #347.
No positivity of the smallest eigenvalue or irreducibility is required. -/

open TCS500.Full.D Matrix
namespace ryo.Test
noncomputable section

variable {n : ℕ} {P Q : Chain n} {ε : ℝ}

def affinityMatrix (P Q : Chain n) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => Real.sqrt (P i j * Q i j)

theorem hermitian_affinity (hP : symmetricChain P) (hQ : symmetricChain Q) :
    (affinityMatrix P Q).IsHermitian := by
  rw [IsHermitian, conjTranspose_eq_transpose_of_trivial]
  ext i j
  simp only [transpose_apply, affinityMatrix, of_apply, (hP.1 j i).2, (hQ.1 j i).2]

theorem discrepancy_eq_sup (P Q : Chain n) :
    discrepancy P Q = 1 - sSup (magnitudes (affinityMatrix P Q)) := by
  unfold discrepancy magnitudes
  congr 2
  ext v
  constructor
  · rintro ⟨l, x, hx, hv, h⟩
    exact ⟨l, x, hx, hv, funext h⟩
  · rintro ⟨l, x, hx, hv, h⟩
    exact ⟨l, x, hx, hv, congrFun h⟩

theorem rowPower_sq (hP : symmetricChain P) (hQ : symmetricChain Q)
    (s : Fin n) (h : ε < discrepancy P Q) (t : ℕ) :
    ∑ j, rowPower (affinityMatrix P Q) t j ^ 2 ≤
      (Real.exp (-ε) ^ t) ^ 2 * n := by
  let A := affinityMatrix P Q
  have hA := hermitian_affinity hP hQ
  have lo : 0 ≤ sSup (magnitudes A) :=
    (abs_nonneg _).trans (eigenvalue_le_sup A hA s)
  have hi : sSup (magnitudes A) ≤ Real.exp (-ε) := by
    rw [discrepancy_eq_sup] at h
    apply le_trans _ (Real.add_one_le_exp _)
    unfold A
    linarith
  induction t with
  | zero => simp [rowPower]
  | succ t ih =>
    change (∑ j, (A *ᵥ rowPower A t) j ^ 2) ≤ _
    refine (spectral_step A hA _).trans ?_
    rw [pow_succ' (Real.exp (-ε)) t, mul_pow, mul_assoc]
    exact mul_le_mul (pow_le_pow_left₀ lo hi _) ih
      (Finset.sum_nonneg fun _ _ => sq_nonneg _) (sq_nonneg _)

theorem affinity_decay (hP : symmetricChain P) (hQ : symmetricChain Q)
    (s : Fin n) (h : ε < discrepancy P Q) (t : ℕ) :
    rowPower (fun i j => Real.sqrt (P i j * Q i j)) t s ≤
      Real.exp ((t : ℝ) * (-ε)) * Real.sqrt n := by
  have hs := (Finset.single_le_sum (f := fun j => rowPower (affinityMatrix P Q) t j ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ s)).trans (rowPower_sq hP hQ s h t)
  change rowPower (affinityMatrix P Q) t s ≤ _
  rw [Real.exp_nat_mul]
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
  exact hs

end
end ryo.Test
end Unit8

section Unit9
-- ryo.MarkovSignal
/-! A row signal for the symmetric chains of TCS500 #347. Comparing the
square roots of the two edge flows directly gives a factor two on both
the reference energy and the weighted sum of row discrepancies. -/

open TCS500.Full.D Matrix
namespace ryo.Test
noncomputable section

variable {n : ℕ} {P Q : Chain n}

def rowGap (P Q : Chain n) (i : Fin n) : ℝ :=
  1 - ∑ j, Real.sqrt (P i j * Q i j)

def energy (Q : Chain n) (x : Fin n → ℝ) : ℝ :=
  (∑ i, ∑ j, Q i j * (x i - x j)^2) / 2

theorem rowGap_eq (hP : symmetricChain P) (hQ : symmetricChain Q) (i : Fin n) :
    ∑ j, (Real.sqrt (P i j) - Real.sqrt (Q i j))^2 = 2 * rowGap P Q i := by
  calc
    _ = ∑ j, (P i j + Q i j - 2 * Real.sqrt (P i j * Q i j)) := by
      apply Finset.sum_congr rfl
      intro j _
      rw [sub_sq, Real.sq_sqrt (hP.1 i j).1, Real.sq_sqrt (hQ.1 i j).1,
        Real.sqrt_mul (hP.1 i j).1]
      ring
    _ = _ := by
      rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, hP.2 i, hQ.2 i,
        ← Finset.mul_sum, rowGap]
      ring

theorem rowGap_nonneg (hP : symmetricChain P) (hQ : symmetricChain Q) (i : Fin n) :
    0 ≤ rowGap P Q i := by
  apply nonneg_of_mul_nonneg_right _ (show (0 : ℝ) < 2 by norm_num)
  rw [← rowGap_eq hP hQ]
  exact Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem rowGap_le_one (P Q : Chain n) (i : Fin n) : rowGap P Q i ≤ 1 :=
  sub_le_self _ (Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _)

theorem energy_nonneg (hQ : symmetricChain Q) (x : Fin n → ℝ) : 0 ≤ energy Q x :=
  div_nonneg (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
    mul_nonneg (hQ.1 i j).1 (sq_nonneg _)) (by norm_num)

theorem spectral_form_le (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.IsHermitian)
    (x : Fin n → ℝ) :
    ∑ i, x i * (A *ᵥ x) i ≤ sSup (magnitudes A) * ∑ i, x i ^ 2 := by
  rcases isEmpty_or_nonempty (Fin n) with h | h
  · simp
  obtain ⟨s⟩ := h
  have hs : 0 ≤ sSup (magnitudes A) :=
    (abs_nonneg _).trans (eigenvalue_le_sup A hA s)
  have hx : 0 ≤ ∑ i, x i ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  apply le_of_sq_le_sq _ (mul_nonneg hs hx)
  exact (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ x (A *ᵥ x)).trans
    ((mul_le_mul_of_nonneg_left (spectral_step A hA x) hx).trans_eq (by ring))

theorem flow_energy_eq (hP : symmetricChain P) (hQ : symmetricChain Q) (x : Fin n → ℝ) :
    ∑ i, ∑ j, (x i * Real.sqrt (P i j) - x j * Real.sqrt (Q i j)) ^ 2 =
      2 * (∑ i, x i ^ 2) - 2 * ∑ i, x i * (affinityMatrix P Q *ᵥ x) i := by
  have col : (∑ i, ∑ j, x j ^ 2 * Q i j) = ∑ i, x i ^ 2 := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    have e : ∑ j, Q j i = 1 :=
      (Finset.sum_congr rfl (fun j _ => (hQ.1 j i).2)).trans (hQ.2 i)
    rw [← Finset.mul_sum, e, mul_one]
  have row : (∑ i, ∑ j, x i ^ 2 * P i j) = ∑ i, x i ^ 2 := by
    simp only [← Finset.mul_sum, hP.2, mul_one]
  calc
    _ = ∑ i, ∑ j, (x i ^ 2 * P i j + x j ^ 2 * Q i j -
        2 * (x i * (Real.sqrt (P i j * Q i j) * x j))) := by
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [sub_sq, mul_pow, mul_pow, Real.sq_sqrt (hP.1 i j).1, Real.sq_sqrt (hQ.1 i j).1,
        Real.sqrt_mul (hP.1 i j).1]
      ring
    _ = _ := by
      simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib]
      rw [row, col, ← two_mul]
      simp only [mulVec, dotProduct, affinityMatrix, of_apply, Finset.mul_sum]

theorem flow_energy_le (hP : symmetricChain P) (hQ : symmetricChain Q) (x : Fin n → ℝ) :
    ∑ i, ∑ j, (x i * Real.sqrt (P i j) - x j * Real.sqrt (Q i j)) ^ 2 ≤
      4 * energy Q x + 4 * ∑ i, x i ^ 2 * rowGap P Q i := by
  calc
    _ ≤ ∑ i, ∑ j, 2 * (Q i j * (x i - x j)^2 +
        x i ^ 2 * (Real.sqrt (P i j) - Real.sqrt (Q i j)) ^ 2) := by
      refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
      rw [show x i * Real.sqrt (P i j) - x j * Real.sqrt (Q i j) =
          Real.sqrt (Q i j) * (x i - x j) + x i * (Real.sqrt (P i j) - Real.sqrt (Q i j)) by ring]
      exact add_sq_le.trans_eq (by rw [mul_pow, mul_pow (x i), Real.sq_sqrt (hQ.1 i j).1])
    _ = _ := by
      unfold energy
      simp only [← Finset.mul_sum, Finset.sum_add_distrib, rowGap_eq hP hQ]
      simp_rw [show ∀ i, x i ^ 2 * (2 * rowGap P Q i) = 2 * (x i ^ 2 * rowGap P Q i) by intro i; ring]
      rw [← Finset.mul_sum]
      ring

/-- A prefix with small reference energy must sample rows with large
total discrepancy when its squared mass is large. -/
theorem discrepancy_le_energy (hP : symmetricChain P) (hQ : symmetricChain Q)
    (x : Fin n → ℝ) :
    discrepancy P Q * (∑ i, x i ^ 2) ≤ 2 * energy Q x + 2 * ∑ i, x i ^ 2 * rowGap P Q i := by
  have h := flow_energy_le hP hQ x
  rw [flow_energy_eq hP hQ] at h
  rw [discrepancy_eq_sup, sub_mul, one_mul]
  linarith only [h, spectral_form_le _ (hermitian_affinity hP hQ) x]

end
end ryo.Test
end Unit9

section Unit10
-- ryo.MarkovClipping
/-! One block per row. Clipping makes the energy visible from rational
quantities, while a second moment and the total cost of visited rows
give a pathwise lower bound on the squared norm. -/

open TCS500.Full.D
namespace ryo.Test
noncomputable section

variable {n : ℕ} {Q : Chain n}

def clipVec (N m : Fin n → ℕ) (i : Fin n) : ℝ :=
  ((min (N i) (m i) : ℕ) : ℝ) / Real.sqrt (m i)

def clipEnergy (Q : Chain n) (N m : Fin n → ℕ) : ℝ :=
  ∑ i, ∑ j, Q i j * (((clipVec N m i)^2 - (clipVec N m j)^2)^2 /
    ((clipVec N m i)^2 + (clipVec N m j)^2))

theorem clipVec_sq (N m : Fin n → ℕ) (i : Fin n) :
    clipVec N m i ^ 2 = ((min (N i) (m i) : ℕ) : ℝ)^2 / (m i : ℝ) := by
  rw [clipVec, div_pow, Real.sq_sqrt (Nat.cast_nonneg _)]

theorem clip_cauchy (N m : Fin n → ℕ) (hm : ∀ i, 0 < m i) :
    (∑ i, (N i : ℝ))^2 ≤ (∑ i, (clipVec N m i)^2) *
      (∑ i, ((if 0 < N i then (m i : ℝ) else 0) + (N i : ℝ)^2 / m i)) := by
  let f (i : Fin n) : ℝ := if N i = 0 then 0 else
    if N i ≤ m i then Real.sqrt (m i) else (N i : ℝ) / Real.sqrt (m i)
  have eq (i : Fin n) : (N i : ℝ) = clipVec N m i * f i := by
    have hi : 0 < (m i : ℝ) := by exact_mod_cast hm i
    have hs := Real.sqrt_pos.mpr hi
    unfold clipVec f
    by_cases e : N i = 0
    · simp [e]
    rw [if_neg e]
    split
    · rename_i h
      rw [min_eq_left h, div_mul_cancel₀ _ hs.ne']
    · rename_i h
      rw [min_eq_right (le_of_not_ge h), div_mul_div_comm, ← sq,
        Real.sq_sqrt hi.le, mul_comm, mul_div_cancel_right₀ _ hi.ne']
  have le (i : Fin n) :
      f i ^ 2 ≤ ((if 0 < N i then (m i : ℝ) else 0) + (N i : ℝ)^2 / m i) := by
    unfold f
    by_cases e : N i = 0
    · simp [e]
    rw [if_neg e, if_pos (Nat.pos_of_ne_zero e)]
    split
    · rw [Real.sq_sqrt (Nat.cast_nonneg _)]
      exact le_add_of_nonneg_right (by positivity)
    · rw [div_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
      exact le_add_of_nonneg_left (by positivity)
  have eq' : ∑ i, (N i : ℝ) = ∑ i, clipVec N m i * f i :=
    Finset.sum_congr rfl fun i _ => eq i
  rw [eq']
  exact (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (clipVec N m) f).trans
    (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => le i)
      (Finset.sum_nonneg fun _ _ => sq_nonneg _))

private theorem ratio_compare {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    (x - y)^2 ≤ (x^2 - y^2)^2 / (x^2 + y^2) ∧
    (x^2 - y^2)^2 / (x^2 + y^2) ≤ 2 * (x - y)^2 := by
  rcases (add_nonneg (sq_nonneg x) (sq_nonneg y)).eq_or_lt with e | h
  · have hx' : x = 0 := by nlinarith [sq_nonneg y]
    have hy' : y = 0 := by nlinarith [sq_nonneg x]
    simp [hx',hy']
  rw [sq_sub_sq, mul_pow, le_div_iff₀ h, div_le_iff₀ h]
  constructor
  · rw [mul_comm ((x+y)^2)]
    exact mul_le_mul_of_nonneg_left (by nlinarith [mul_nonneg hx hy]) (sq_nonneg _)
  · rw [mul_comm ((x+y)^2), mul_comm 2, mul_assoc]
    exact mul_le_mul_of_nonneg_left add_sq_le (sq_nonneg _)

theorem energy_le_clipEnergy (hQ : symmetricChain Q) (N m : Fin n → ℕ) :
    energy Q (clipVec N m) ≤ clipEnergy Q N m := by
  refine le_trans (show energy Q (clipVec N m) ≤ 2 * energy Q (clipVec N m) by
    linarith only [energy_nonneg hQ (clipVec N m)]) ?_
  rw [energy, mul_div_cancel₀ _ (show (2 : ℝ) ≠ 0 by norm_num)]
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
  exact mul_le_mul_of_nonneg_left (ratio_compare (x := clipVec N m i)
    (y := clipVec N m j) (by unfold clipVec; positivity) (by unfold clipVec; positivity)).1
    (hQ.1 i j).1


private theorem clipped_shift {b c d : ℝ} (hb : 0 ≤ b) (hd : 0 < d) (hcd : d ≤ c) :
    |min b c - min b d / Real.sqrt d * Real.sqrt c| ≤ c - d := by
  have hs := Real.sqrt_le_sqrt hcd
  have hpos := Real.sqrt_pos.mpr hd
  have hy : 0 ≤ min b d / Real.sqrt d := div_nonneg (le_min hb hd.le) hpos.le
  have hy' : min b d / Real.sqrt d ≤ Real.sqrt d := by
    rw [div_le_iff₀ hpos, ← sq, Real.sq_sqrt hd.le]
    exact min_le_right _ _
  have he : min b d / Real.sqrt d * Real.sqrt d = min b d :=
    div_mul_cancel₀ _ hpos.ne'
  have hmn : min b d ≤ min b c := min_le_min le_rfl hcd
  have hmx : min b c ≤ min b d + (c-d) := by
    rcases le_total b d with h | h
    · rw [min_eq_left h]
      linarith [min_le_left b c]
    · rw [min_eq_right h]
      linarith [min_le_right b c]
  have haux : min b d / Real.sqrt d * (Real.sqrt c - Real.sqrt d) ≤ c - d := by
    refine (mul_le_mul_of_nonneg_right
      (hy'.trans (le_add_of_nonneg_left (Real.sqrt_nonneg c))) (sub_nonneg.mpr hs)).trans ?_
    rw [← sq_sub_sq, Real.sq_sqrt (hd.le.trans hcd), Real.sq_sqrt hd.le]
  rw [mul_sub, he] at haux
  rw [abs_le]
  constructor
  · linarith only [haux,hmn]
  · linarith only [he,hmx,mul_le_mul_of_nonneg_left hs hy]

private theorem clipped_dist_ordered {a b c d g h : ℝ} (hb : 0 ≤ b)
    (hg : 1 ≤ g) (hh : 1 ≤ h) (hc : g ≤ c) (hc' : c ≤ g+1)
    (hd : h ≤ d) (hcd : d ≤ c) :
    (min a c / Real.sqrt c - min b d / Real.sqrt d)^2 ≤
      4 * ((a-b)^2 / (g+h) + |g-h| + 1) := by
  have hd0 : 0 < d := by linarith
  have hc0 : 0 < c := hd0.trans_le hcd
  have hs := Real.sqrt_pos.mpr hc0
  have hmin : |min a c - min b c| ≤ |a-b| := by
    have h₁ := le_abs_self (a-b)
    have h₂ := neg_le_abs (a-b)
    rw [abs_le]
    rcases le_total a c with x|x
    · rw [min_eq_left x]
      rcases le_total b c with y|y
      · rw [min_eq_left y]; constructor <;> linarith
      · rw [min_eq_right y]; constructor <;> linarith
    · rw [min_eq_right x]
      rcases le_total b c with y|y
      · rw [min_eq_left y]; constructor <;> linarith
      · rw [min_eq_right y]; constructor <;> linarith
  have hm := pow_le_pow_left₀ (abs_nonneg _) hmin 2
  have ht := pow_le_pow_left₀ (abs_nonneg _) (clipped_shift hb hd0 hcd) 2
  rw [sq_abs, sq_abs] at hm
  rw [sq_abs] at ht
  have hr : (c-d)^2 ≤ c * (|g-h| + 1) := by
    rw [sq]
    apply mul_le_mul (by linarith only [hd0]) _ (sub_nonneg.mpr hcd) hc0.le
    linarith [le_abs_self (g-h)]
  have ha : (a-b)^2 ≤ 2 * c * ((a-b)^2 / (g+h)) := by
    rw [← mul_div_assoc, le_div_iff₀ (by linarith only [hg,hh]), mul_comm _ (g+h)]
    exact mul_le_mul_of_nonneg_right (by linarith only [hc,hd,hcd]) (sq_nonneg _)
  apply le_of_mul_le_mul_left _ hc0
  rw [mul_comm c (_^2), show ∀ u : ℝ, u^2 * c = (u * Real.sqrt c)^2 by
    intro u; rw [mul_pow, Real.sq_sqrt hc0.le]]
  have e : (min a c / Real.sqrt c - min b d / Real.sqrt d) * Real.sqrt c =
      min a c - min b c + (min b c - min b d / Real.sqrt d * Real.sqrt c) := by
    rw [sub_mul, div_mul_cancel₀ _ hs.ne']
    ring
  rw [e]
  refine add_sq_le.trans ?_
  linarith only [hm,ht,hr,ha,mul_nonneg hc0.le (abs_nonneg (g-h)),hc0]


theorem clipEnergy_le (hQ : symmetricChain Q) (N m : Fin n → ℕ)
    (g : Fin n → ℝ) (hg : ∀ i, 1 ≤ g i) (hm : ∀ i, g i ≤ (m i : ℝ) ∧ (m i : ℝ) ≤ g i + 1) :
    clipEnergy Q N m ≤ 8 * ∑ i, ∑ j, Q i j *
      (((N i : ℝ) - N j)^2 / (g i + g j) + |g i - g j| + 1) := by
  have step (i j : Fin n) (h : (m j : ℝ) ≤ m i) :
      (clipVec N m i - clipVec N m j)^2 ≤
      4 * (((N i : ℝ) - N j)^2 / (g i + g j) + |g i - g j| + 1) := by
    simp only [clipVec, Nat.cast_min]
    exact clipped_dist_ordered (Nat.cast_nonneg (N j)) (hg i) (hg j)
      (hm i).1 (hm i).2 (hm j).1 h
  unfold clipEnergy
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j _
  rw [mul_left_comm (8 : ℝ)]
  apply mul_le_mul_of_nonneg_left _ (hQ.1 i j).1
  have r := (ratio_compare (x := clipVec N m i) (y := clipVec N m j)
    (by unfold clipVec; positivity) (by unfold clipVec; positivity)).2
  refine r.trans ?_
  rw [show (8 : ℝ) = 2 * 4 by norm_num, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  rcases le_total (m j : ℝ) (m i) with h | h
  · exact step i j h
  · rw [sub_sq_comm, sub_sq_comm (N i : ℝ), add_comm (g i), abs_sub_comm]
    exact step j i h

end
end ryo.Test
end Unit10

section Unit11
-- ryo.MarkovOccupancy
/-! A fixed-horizon visit test using one deterministic cap per state.
The cap depends only on the reference matrix and the horizon. -/
open TCS500.Full.D
namespace ryo.Test.Green
noncomputable section
variable {n T : ℕ} {Q : Chain n}
variable (G : Green Q T)

def cap (i : Fin n) := ⌈G.G i i⌉₊

theorem cap_spec (i : Fin n) : G.diagG i ≤ (G.cap i:ℝ) ∧ (G.cap i:ℝ) ≤ G.diagG i + 1 :=
  ⟨Nat.le_ceil _,(Nat.ceil_lt_add_one (G.pos i i)).le⟩

theorem cap_pos (i : Fin n) : 0 < G.cap i :=
  Nat.ceil_pos.mpr (lt_of_lt_of_le zero_lt_one (G.one i))

theorem cap_le (i : Fin n) : G.cap i ≤ 2*T+1 := by
  have h := (Finset.single_le_sum (f := G.G i) (fun j _ => G.pos i j)
    (Finset.mem_univ i)).trans_eq (G.total i)
  exact_mod_cast (G.cap_spec i).2.trans (add_le_add_left h 1)

theorem hit_discount (hQ : symmetricChain Q) (ht : 0 < T) (s i : Fin n) (k : ℕ) :
    rho T ^ k * mean Q s (fun v : Path n k => if 0 < visits s v i then (G.cap i:ℝ) else 0)
      ≤ 2 * G.G s i := by
  induction k generalizing s with
  | zero => simp [mean]; exact G.pos s i
  | succ k ih =>
    rw [mean_succ]
    by_cases h : s = i
    · subst s
      simp only [visits_cons,ite_true,show ∀ a : ℕ, 0 < 1 + a by omega,avg_const hQ,
        ← Finset.sum_mul,hQ.2,one_mul]
      refine (mul_le_of_le_one_left (Nat.cast_nonneg _) (pow_le_one₀ (rho_bounds ht).1
        (rho_bounds ht).2.le)).trans ?_
      have hs := (G.cap_spec i).2
      unfold diagG at hs
      linarith [G.one i]
    simp only [visits_cons,if_neg h,zero_add]
    rw [G.eqn s i,if_neg h,zero_add,pow_succ',mul_assoc,Finset.mul_sum]
    change _ ≤ 2 * (rho T * _)
    rw [mul_left_comm (2:ℝ)]
    apply mul_le_mul_of_nonneg_left _ (rho_bounds ht).1
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [mul_left_comm (rho T ^ k),mul_left_comm (2:ℝ)]
    exact mul_le_mul_of_nonneg_left (ih j) (hQ.1 s j).1

theorem hit (hQ : symmetricChain Q) (ht : 0 < T) (s i : Fin n) :
    mean Q s (fun v : Path n T => if 0 < visits s v i then (G.cap i:ℝ) else 0)
      ≤ 4 * G.G s i := by
  have hh : (1:ℝ)/2 ≤ rho T ^ T := by
    have hp : (0:ℝ) < T := by exact_mod_cast ht
    have h : -2 ≤ -(1 / (2*(T:ℝ))) := by linarith [(show (0:ℝ) ≤ 1 - 1 / (2*T) from (rho_bounds ht).1)]
    have e := one_add_mul_le_pow h T
    rw [← sub_eq_add_neg] at e
    apply le_trans _ e
    field_simp
    norm_num
  have hn : 0 ≤ mean Q s (fun v : Path n T => if 0 < visits s v i then (G.cap i:ℝ) else 0) := by
    unfold mean
    exact Finset.sum_nonneg fun v _ => mul_nonneg (pathMass_nonneg hQ s v) (by dsimp only;split <;> positivity)
  linarith only [G.hit_discount hQ ht s i T, mul_le_mul_of_nonneg_right hh hn]

def charge (N : Fin n → ℕ) :=
  ∑ i, ((if 0 < N i then (G.cap i:ℝ) else 0) + (N i:ℝ)^2 / G.cap i)

theorem charge_bound (hQ : symmetricChain Q) (ht : 0 < T) (s : Fin n) :
    mean Q s (fun v : Path n T => G.charge (visits s v)) ≤ 15*T := by
  have row (i : Fin n) :
      mean Q s (fun v : Path n T => (visits s v i:ℝ)^2 / G.cap i) ≤
      7 * mean Q s (fun v : Path n T => (visits s v i:ℝ)) := by
    have e : 1 + 6 * G.diagG i ≤ 7 * (G.cap i:ℝ) := by
      have ho : 1 ≤ G.diagG i := G.one i
      linarith [(G.cap_spec i).1]
    have hp : 0 < (G.cap i:ℝ) := by exact_mod_cast G.cap_pos i
    have hn : 0 ≤ mean Q s (fun v : Path n T => (visits s v i:ℝ)) :=
      Finset.sum_nonneg fun v _ => mul_nonneg (pathMass_nonneg hQ s v) (Nat.cast_nonneg _)
    simp only [mean,← mul_div_assoc,← Finset.sum_div]
    apply (div_le_iff₀ hp).mpr
    have hstep := (G.count_sq hQ ht s i).trans (mul_le_mul_of_nonneg_right e hn)
    unfold mean at hstep
    exact hstep.trans_eq (by ring)
  have he : ∑ i, mean Q s (fun v : Path n T => (visits s v i:ℝ)) = T := by
    rw [← avg_sum Q s (fun v : Path n T => fun i => (visits s v i:ℝ))]
    simp only [total_visits,avg_const hQ]
  unfold charge
  rw [avg_sum]
  apply le_trans (b := ∑ i, (4 * G.G s i + 7 * mean Q s (fun v : Path n T => (visits s v i:ℝ))))
  · apply Finset.sum_le_sum
    intro i _
    rw [avg_add]
    exact add_le_add (G.hit hQ ht s i) (row i)
  rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,G.total,he]
  linarith

theorem edge_bound (hQ : symmetricChain Q) (ht : 0 < T) (s i j : Fin n) :
    mean Q s (fun v : Path n T =>
      ((visits s v i:ℝ)-visits s v j)^2 / (G.diagG i + G.diagG j) +
        |G.diagG i-G.diagG j| + 1) ≤ 4 + 19 * G.resistance i j := by
  have hp : 0 < G.diagG i + G.diagG j := by
    unfold diagG;linarith [G.one i,G.one j]
  have hd : |G.diagG i - G.diagG j| ≤ G.resistance i j := by
    have hi := G.drop_nn i j
    have hj := G.drop_nn j i
    unfold diagG resistance drop at *
    rw [abs_le];constructor <;> linarith [G.symm i j]
  have h1 := (div_le_iff₀ hp).mpr ((G.diff_sq hQ ht s i j).trans_eq
    (show _ = (3 + 18 * G.resistance i j) * (G.diagG i + G.diagG j) by ring))
  rw [avg_add,avg_const hQ,avg_add,avg_const hQ]
  simp only [mean,← mul_div_assoc,← Finset.sum_div] at h1 ⊢
  linarith only [h1,hd]

theorem energy_bound (hQ : symmetricChain Q) (ht : 0 < T) (s : Fin n) :
    mean Q s (fun v : Path n T => clipEnergy Q (visits s v) G.cap) ≤ 336*n := by
  refine (avg_mono hQ s fun v => clipEnergy_le hQ (visits s v) G.cap G.diagG
    G.one G.cap_spec).trans ?_
  rw [avg_scale,avg_sum]
  apply le_trans (b := 8 * ∑ i, ∑ j, Q i j * (4 + 19 * G.resistance i j))
  · apply mul_le_mul_of_nonneg_left _ (by norm_num)
    apply Finset.sum_le_sum
    intro i _
    rw [avg_sum]
    apply Finset.sum_le_sum
    intro j _
    rw [avg_scale]
    exact mul_le_mul_of_nonneg_left (G.edge_bound hQ ht s i j) (hQ.1 i j).1
  simp only [mul_add,mul_left_comm _ (19:ℝ),Finset.sum_add_distrib,
    ← Finset.sum_mul,hQ.2,← Finset.mul_sum,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    nsmul_eq_mul]
  linarith only [G.trace_bound hQ ht]

theorem pass_bound (hQ : symmetricChain Q) (ht : 0 < T) (hn : 2 ≤ n) (s : Fin n) :
    mean Q s (fun v : Path n T => if (T:ℝ) ≤ 100000 * ∑ i, clipVec (visits s v) G.cap i ^ 2 ∧
      clipEnergy Q (visits s v) G.cap ≤ 100000 * (n:ℝ) then 0 else 1) ≤ 1/20 := by
  have ht' : 0 < (T:ℝ) := by exact_mod_cast ht
  have hn' : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have h (v : Path n T) :
      100000 * ((T:ℝ)*n) * (if (T:ℝ) ≤ 100000 * ∑ i, clipVec (visits s v) G.cap i ^ 2 ∧
        clipEnergy Q (visits s v) G.cap ≤ 100000 * (n:ℝ) then (0:ℝ) else 1) ≤
      (n:ℝ)*G.charge (visits s v) + (T:ℝ)*clipEnergy Q (visits s v) G.cap := by
    have ha : 0 ≤ G.charge (visits s v) := by
      unfold charge
      apply Finset.sum_nonneg
      intro i _
      exact add_nonneg (by split <;> positivity) (by positivity)
    have he : 0 ≤ clipEnergy Q (visits s v) G.cap :=
      Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
        mul_nonneg (hQ.1 i j).1 (by positivity)
    split
    · rw [mul_zero]; positivity
    rename_i hfail
    by_cases hx : (T:ℝ) ≤ 100000 * ∑ i, clipVec (visits s v) G.cap i ^ 2
    · have hlarge := le_of_not_ge (fun hle => hfail ⟨hx,hle⟩)
      linarith only [mul_le_mul_of_nonneg_left hlarge ht'.le, mul_nonneg hn'.le ha]
    have hc := clip_cauchy (visits s v) G.cap G.cap_pos
    rw [total_visits] at hc
    change (T:ℝ)^2 ≤ _ * G.charge (visits s v) at hc
    have hlarge : 100000 * (T:ℝ) ≤ G.charge (visits s v) := by
      apply le_of_mul_le_mul_left _ ht'
      linarith only [hc,mul_le_mul_of_nonneg_right (le_of_not_ge hx) ha]
    linarith only [mul_le_mul_of_nonneg_left hlarge hn'.le,mul_nonneg ht'.le he]
  have hh := avg_mono hQ s h
  rw [avg_scale,avg_add,avg_scale,avg_scale] at hh
  apply le_of_mul_le_mul_left _ (show 0 < 100000*((T:ℝ)*n) by positivity)
  linarith only [hh, mul_le_mul_of_nonneg_left (G.charge_bound hQ ht s) hn'.le,
    mul_le_mul_of_nonneg_left (G.energy_bound hQ ht s) ht'.le, mul_pos ht' hn']

end
end ryo.Test.Green
end Unit11

section Unit12
-- ryo.MarkovGrid
/-! A finite lower approximation of every benchmark chain. Round entries
down independently. The lost path mass grows at most linearly with time.
A symmetric grid point with row sums at most one can be completed to a
symmetric chain by adding diagonal mass. -/

open TCS500.Full.D
namespace ryo.Test.Grid
noncomputable section

variable {n M : ℕ} {P Q : Chain n}

abbrev Code (n M : ℕ) := Fin n → Fin n → Fin (M + 1)

def matrix (c : Code n M) : Chain n :=
  fun i j => ((c i j).val : ℝ) / M

def LowerChain (R : Chain n) : Prop :=
  (∀ i j, 0 ≤ R i j ∧ R i j = R j i) ∧ ∀ i, ∑ j, R i j ≤ 1

theorem complete {R : Chain n} (hR : LowerChain R) :
    ∃ S : Chain n, symmetricChain S ∧ ∀ i j, R i j ≤ S i j := by
  let S : Chain n := fun i j => R i j + if i = j then 1 - ∑ k, R i k else 0
  have le (i j : Fin n) : R i j ≤ S i j := by
    apply le_add_of_nonneg_right
    split
    · exact sub_nonneg.mpr (hR.2 _)
    · exact le_rfl
  refine ⟨S, ⟨?_, ?_⟩, le⟩
  · intro i j
    refine ⟨(hR.1 i j).1.trans (le i j), ?_⟩
    by_cases h : i = j
    · rw [h]
    · simp [S, h, Ne.symm h, (hR.1 i j).2]
  · intro i
    simp [S, Finset.sum_add_distrib]

theorem lower_grid (hP : symmetricChain P) (M : ℕ) (hM : 0 < M) :
    ∃ c : Code n M, LowerChain (matrix c) ∧ (∀ i j, matrix c i j ≤ P i j) ∧
      ∀ i, 1 - ∑ j, matrix c i j ≤ (n : ℝ) / M := by
  have hm : (0 : ℝ) < M := by exact_mod_cast hM
  have upper (i j : Fin n) : P i j ≤ 1 :=
    (Finset.single_le_sum (f := P i) (fun j _ => (hP.1 i j).1)
      (Finset.mem_univ j)).trans_eq (hP.2 i)
  let c : Code n M := fun i j => ⟨⌊P i j * M⌋₊, Nat.lt_succ_of_le
    (Nat.floor_le_of_le (mul_le_of_le_one_left hm.le (upper i j)))⟩
  have le (i j : Fin n) : matrix c i j ≤ P i j :=
    (div_le_iff₀ hm).mpr (Nat.floor_le (mul_nonneg (hP.1 i j).1 hm.le))
  refine ⟨c, ⟨?_, fun i => (Finset.sum_le_sum fun j _ => le i j).trans_eq
    (hP.2 i)⟩, le, ?_⟩
  · intro i j
    constructor
    · exact div_nonneg (Nat.cast_nonneg _) hm.le
    · simp only [matrix, c, (hP.1 i j).2]
  · intro i
    have gap (j : Fin n) : P i j - matrix c i j ≤ 1 / (M : ℝ) := by
      rw [sub_le_iff_le_add', matrix, ← add_div, le_div_iff₀ hm]
      exact (Nat.lt_floor_add_one _).le
    rw [← hP.2 i, ← Finset.sum_sub_distrib]
    refine (Finset.sum_le_sum fun j _ => gap j).trans_eq ?_
    simp [div_eq_mul_inv]

theorem mass_nonneg {R : Chain n} (hR : LowerChain R)
    {t : ℕ} (s : Fin n) (v : Fin t → Fin n) : 0 ≤ pathMass R s v :=
  Finset.prod_nonneg fun _ _ => (hR.1 _ _).1

theorem mass_mono {R : Chain n} (hR : LowerChain R) (h : ∀ i j, R i j ≤ P i j)
    {t : ℕ} (s : Fin n) (v : Fin t → Fin n) : pathMass R s v ≤ pathMass P s v :=
  Finset.prod_le_prod (fun _ _ => (hR.1 _ _).1) fun _ _ => h _ _

theorem mass_loss {R : Chain n} (hR : LowerChain R) {δ : ℝ} (hδ : 0 ≤ δ)
    (hl : ∀ i, 1 - ∑ j, R i j ≤ δ) (s : Fin n) (t : ℕ) :
    1 - ∑ v : Fin t → Fin n, pathMass R s v ≤ t * δ := by
  rw [sum_pathMass_eq_rowPower]
  induction t generalizing s with
  | zero => simp [rowPower]
  | succ t ih =>
    rw [rowPower, Nat.cast_succ, add_mul, one_mul]
    have h := Finset.sum_le_sum (s := Finset.univ)
      fun j _ => mul_le_mul_of_nonneg_left (ih j) (hR.1 s j).1
    simp only [mul_sub, mul_one, Finset.sum_sub_distrib, ← Finset.sum_mul] at h
    have h' := mul_le_of_le_one_left (mul_nonneg (Nat.cast_nonneg t) hδ) (hR.2 s)
    linarith only [hl s, h, h']

end
end ryo.Test.Grid
end Unit12

section Unit13
-- ryo.MarkovProxy
/-! Triangular discrimination on a lower grid approximates the weighted row
signal. The proxy requires only field operations, including Lean's 0 / 0 = 0. -/

open TCS500.Full.D
namespace ryo.Test
noncomputable section

variable {n : ℕ} {P Q R : Chain n}

def tri (R Q : Chain n) (i : Fin n) : ℝ :=
  ∑ j, (R i j - Q i j)^2 / (R i j + Q i j)

theorem tri_cell {r q : ℝ} (hr : 0 ≤ r) (hq : 0 ≤ q) :
    (Real.sqrt r - Real.sqrt q)^2 ≤ (r - q)^2 / (r + q) ∧
    (r - q)^2 / (r + q) ≤ 2 * (Real.sqrt r - Real.sqrt q)^2 := by
  rcases (add_nonneg hr hq).eq_or_lt with h|h
  · have hr' : r = 0 := by linarith
    have hq' : q = 0 := by linarith
    simp [hr',hq']
  have he : (r-q)^2 =
      (Real.sqrt r - Real.sqrt q)^2 * (Real.sqrt r + Real.sqrt q)^2 := by
    rw [← mul_pow, mul_comm (_ - _), ← sq_sub_sq, Real.sq_sqrt hr, Real.sq_sqrt hq]
  rw [le_div_iff₀ h,div_le_iff₀ h,he]
  have hl : r + q ≤ (Real.sqrt r + Real.sqrt q)^2 := by
    nlinarith only [Real.sq_sqrt hr,Real.sq_sqrt hq,
      mul_nonneg (Real.sqrt_nonneg r) (Real.sqrt_nonneg q)]
  have hu : (Real.sqrt r + Real.sqrt q)^2 ≤ 2 * (r + q) := by
    nlinarith only [Real.sq_sqrt hr,Real.sq_sqrt hq,sq_nonneg (Real.sqrt r - Real.sqrt q)]
  constructor
  · exact mul_le_mul_of_nonneg_left hl (sq_nonneg _)
  · rw [mul_comm 2,mul_assoc]
    exact mul_le_mul_of_nonneg_left hu (sq_nonneg _)

theorem tri_cell_lower {p q r : ℝ} (hr : 0 ≤ r) (hq : 0 ≤ q) (hle : r ≤ p) :
    (Real.sqrt p - Real.sqrt q)^2 ≤ 2 * ((r-q)^2/(r+q)) + 2 * (p-r) ∧
    (r-q)^2/(r+q) ≤ 4 * (Real.sqrt p - Real.sqrt q)^2 + 4 * (p-r) := by
  have hs : (Real.sqrt p - Real.sqrt r)^2 ≤ p - r := by
    nlinarith only [Real.sq_sqrt (hr.trans hle),Real.sq_sqrt hr,
      mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hle) (Real.sqrt_nonneg r)]
  constructor
  · nlinarith only [hs,(tri_cell hr hq).1,
      sq_nonneg ((Real.sqrt p - Real.sqrt r) - (Real.sqrt r - Real.sqrt q))]
  · nlinarith only [hs,(tri_cell hr hq).2,
      sq_nonneg ((Real.sqrt r - Real.sqrt p) - (Real.sqrt p - Real.sqrt q))]

theorem rowGap_tri (hP : symmetricChain P) (hQ : symmetricChain Q)
    (hR : Grid.LowerChain R) (hle : ∀ i j, R i j ≤ P i j) (i : Fin n) :
    rowGap P Q i ≤ tri R Q i + (1 - ∑ j, R i j) ∧
    tri R Q i ≤ 8 * rowGap P Q i + 4 * (1 - ∑ j, R i j) := by
  have h (j) := tri_cell_lower (hR.1 i j).1 (hQ.1 i j).1 (hle i j)
  have lo := Finset.sum_le_sum (s := Finset.univ) fun j _ => (h j).1
  have hi := Finset.sum_le_sum (s := Finset.univ) fun j _ => (h j).2
  rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,
    Finset.sum_sub_distrib,hP.2 i,rowGap_eq hP hQ i] at lo hi
  unfold tri
  constructor <;> linarith only [lo,hi]

theorem sum_rowGap_tri (hP : symmetricChain P) (hQ : symmetricChain Q)
    (hR : Grid.LowerChain R) (hle : ∀ i j, R i j ≤ P i j) {T : ℕ}
    (x : Fin n → ℝ) (hx : ∀ i, 0 ≤ x i) (hxT : ∀ i, x i ≤ T)
    (hloss : ∀ i, (T:ℝ) * (1 - ∑ j, R i j) ≤ 1) :
    (∑ i, x i * rowGap P Q i) ≤ (∑ i, x i * tri R Q i) + n ∧
    (∑ i, x i * tri R Q i) ≤ 8 * (∑ i, x i * rowGap P Q i) + 4 * n := by
  have hh (i) : x i * (1 - ∑ j, R i j) ≤ 1 :=
    (mul_le_mul_of_nonneg_right (hxT i) (sub_nonneg.mpr (hR.2 i))).trans (hloss i)
  have lo (i) : x i * rowGap P Q i ≤ x i * tri R Q i + 1 := by
    linarith only [mul_le_mul_of_nonneg_left (rowGap_tri hP hQ hR hle i).1 (hx i),hh i]
  have hi (i) : x i * tri R Q i ≤ 8 * (x i * rowGap P Q i) + 4 := by
    linarith only [mul_le_mul_of_nonneg_left (rowGap_tri hP hQ hR hle i).2 (hx i),hh i]
  constructor
  · simpa [Finset.sum_add_distrib] using Finset.sum_le_sum (s := Finset.univ) (fun i _ => lo i)
  · simpa [Finset.sum_add_distrib,← Finset.mul_sum,mul_comm (n:ℝ)] using
      Finset.sum_le_sum (s := Finset.univ) (fun i _ => hi i)

end
end ryo.Test
end Unit13

section Unit14
-- ryo.MarkovScreenDef
/-! Finite rational witnesses for ruling out the reference chain.
The two vectors range over possible visit counts and truncation levels. -/
open TCS500.Full.D
namespace ryo.Test
noncomputable section

def Screen {n : ℕ} (Q R : Chain n) (T : ℕ) : Prop :=
  ∀ u v : Fin n → Fin (2*T+2),
    let N := fun i => (u i).val
    let m := fun i => (v i).val
    (∀ i, 0 < m i) →
    (T:ℝ) ≤ 100000 * ∑ i, clipVec N m i ^ 2 →
    clipEnergy Q N m ≤ 100000 * (n:ℝ) →
    10000000 * (n:ℝ) ≤ ∑ i, clipVec N m i ^ 2 * tri R Q i

end
end ryo.Test
end Unit14

section Unit15
-- ryo.MarkovFixedDef
open TCS500.Full.D
namespace ryo.Test
noncomputable section

def Samples (n : ℕ) (ε : ℚ) := ⌈(100000000000000*n:ℚ)/ε⌉₊

def FixedCert {n T : ℕ} (Q : Chain n) (s : Fin n) (b : Path n T → Bool) : Prop :=
  mean Q s (fun v : Path n T => 1 - bit (b v)) ≤ 1/8 ∧
  ∀ c : Grid.Code n (100*T*n), Grid.LowerChain (Grid.matrix c) →
    (∀ i, (T:ℝ)*(1-∑ j, Grid.matrix c i j) ≤ 1) →
    Screen Q (Grid.matrix c) T → mean (Grid.matrix c) s (fun v : Path n T => bit (b v)) ≤ 1/8

end
end ryo.Test
end Unit15

section Unit16
-- ryo.MarkovKernel
/-! A rowwise quadratic statistic for identity testing. Double centering the clipped
collision term gives a variance bound of 16 n, even for cells of zero probability. -/

namespace ryo.Test.Kernel
noncomputable section
variable {n m : ℕ} {p q : Fin n → ℝ}

def floorMass (n m : ℕ) : ℝ := 1 / (n * (m : ℝ))

def r (q : Fin n → ℝ) (m : ℕ) (x : Fin n) := max (q x) (floorMass n m)

def f (q : Fin n → ℝ) (m : ℕ) (x y : Fin n) : ℝ :=
  (if x = y then 1 / r q m x else 0) - q x / r q m x - q y / r q m y +
    ∑ j, q j ^ 2 / r q m j

structure Bounds (p q : Fin n → ℝ) (m : ℕ) where
  mu : ℝ
  b : Fin n → ℝ
  D : Fin n → Fin n → ℝ
  lower : 2 * (1 - ∑ j, Real.sqrt (p j * q j)) - 1 / (m:ℝ) ≤ mu
  mu_nonneg : 0 ≤ mu
  b_zero : ∑ x, p x * b x = 0
  b_sq : ∑ x, p x * b x ^ 2 ≤ 8 * mu
  D_zero : ∀ x, ∑ y, p y * D x y = 0
  D_symm : ∀ x y, D x y = D y x
  D_sq : ∑ x, p x * (∑ y, p y * D x y ^ 2) ≤ 41 * n
  compare : ∀ x y, mu + b x + b y + D x y ≤ f q m x y
  null : p = q → mu = 0 ∧ (∀ x, b x = 0) ∧ (∀ x y, D x y = f q m x y)

def a (t u : ℝ) : ℝ := if t ≤ 4 * u then 1 / u else 4 / t
def ell (t v u : ℝ) : ℝ := t * (t * a t u) - 2 * t * (v / u) + v ^ 2 / u

theorem sqrt_loss (t v : ℝ) (ht : 0 ≤ t) (hv : 0 ≤ v) :
    (Real.sqrt t - Real.sqrt v) ^ 2 = t + v - 2 * Real.sqrt (t*v) := by
  rw [Real.sqrt_mul ht, sub_sq, Real.sq_sqrt ht, Real.sq_sqrt hv]
  ring

theorem small_cell {t v δ : ℝ} (ht : 0 ≤ t) (hv : 0 ≤ v) (hd : 0 < δ) :
    (Real.sqrt t - Real.sqrt v)^2 ≤ (t-v)^2 / max v δ + δ := by
  have hu : 0 < max v δ := hd.trans_le (le_max_right _ _)
  by_cases h : max v δ ≤ max t v
  · apply le_add_of_le_of_nonneg _ hd.le
    rw [le_div_iff₀ hu]
    calc
      _ ≤ (Real.sqrt t - Real.sqrt v)^2 * (Real.sqrt t + Real.sqrt v)^2 := by
        apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
        refine h.trans (max_le ?_ ?_) <;>
          nlinarith only [Real.sq_sqrt ht, Real.sq_sqrt hv, ht, hv,
           mul_nonneg (Real.sqrt_nonneg t) (Real.sqrt_nonneg v)]
      _ = _ := by rw [← mul_pow, mul_comm (_ - _), ← sq_sub_sq, Real.sq_sqrt ht, Real.sq_sqrt hv]
  · have h' : max t v ≤ δ := by
      rw [not_le,lt_max_iff] at h
      exact (h.resolve_left (not_lt.mpr (le_max_right _ _))).le
    apply le_add_of_nonneg_of_le (div_nonneg (sq_nonneg _) hu.le)
    rcases le_total (Real.sqrt t) (Real.sqrt v) with hl|hl
    · nlinarith only [Real.sq_sqrt hv,(le_max_right t v).trans h',
        mul_nonneg (Real.sqrt_nonneg t) (sub_nonneg.mpr hl),sq_nonneg (Real.sqrt t)]
    · nlinarith only [Real.sq_sqrt ht,(le_max_left t v).trans h',
        mul_nonneg (Real.sqrt_nonneg v) (sub_nonneg.mpr hl),sq_nonneg (Real.sqrt v)]

theorem cell {t v δ : ℝ} (ht : 0 ≤ t) (hv : 0 ≤ v) (hd : 0 < δ) :
    let u := max v δ
    a t u ≤ 1 / u ∧ 0 ≤ t * a t u ∧ t * a t u ≤ 4 ∧
    0 ≤ ell t v u ∧ t + v - 2 * Real.sqrt (t*v) ≤ ell t v u + δ ∧
    t * (t * a t u - v / u)^2 ≤ 8 * ell t v u := by
  intro u
  have hu : 0 < u := hd.trans_le (le_max_right _ _)
  have hvu : v ≤ u := le_max_left _ _
  by_cases h : t ≤ 4 * u
  · have ha : a t u = 1/u := if_pos h
    have he : ell t v u = (t-v)^2/u := by unfold ell; rw [ha]; ring
    rw [he,ha,← sqrt_loss t v ht hv]
    refine ⟨le_rfl,by positivity,?_,by positivity,small_cell ht hv hd,?_⟩
    · rw [← mul_div_assoc, mul_one, div_le_iff₀ hu]
      exact h
    · rw [← mul_div_assoc, mul_one, ← sub_div, div_pow]
      field_simp
      nlinarith only [mul_le_mul_of_nonneg_right h (sq_nonneg (t-v)),
        mul_nonneg hu.le (sq_nonneg (t-v))]
  · have ht' : 0 < t := by linarith
    have ha : a t u = 4/t := if_neg h
    have hat : t * a t u = 4 := by rw [ha]; field_simp
    have hr : v/u ≤ 1 := (div_le_one hu).mpr hvu
    have he : 2 * t ≤ ell t v u := by
      unfold ell
      rw [hat]
      linarith only [mul_le_mul_of_nonneg_left hr ht, div_nonneg (sq_nonneg v) hu.le]
    rw [hat]
    refine ⟨?_,by norm_num,le_rfl,by linarith,?_,?_⟩
    · rw [ha,div_le_div_iff₀ ht' hu]; linarith
    · linarith [Real.sqrt_nonneg (t*v)]
    · have hh : (4 - v/u)^2 ≤ 16 := by nlinarith [div_nonneg hv hu.le]
      linarith only [he,mul_le_mul_of_nonneg_left hh ht]

def E (p X : Fin n → ℝ) : ℝ := ∑ x, p x * X x
def centered (p X : Fin n → ℝ) (x : Fin n) := X x - E p X

theorem center_zero (hs : ∑ x, p x = 1) (X : Fin n → ℝ) :
    E p (centered p X) = 0 := by
  simp only [E,centered,mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul,hs,one_mul,sub_self]

theorem center_sq (hs : ∑ x, p x = 1) (X : Fin n → ℝ) :
    E p (fun x => centered p X x ^ 2) ≤ E p (fun x => X x ^ 2) := by
  have h (x) : p x * centered p X x ^ 2 =
      p x * X x ^ 2 - 2 * (p x * X x) * E p X + p x * E p X ^ 2 := by
    unfold centered
    ring
  rw [E]
  simp only [h,Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.sum_mul,
    ← Finset.mul_sum,hs]
  unfold E
  nlinarith only [sq_nonneg (∑ x, p x * X x)]

theorem E_mono (hp : ∀ x, 0 ≤ p x) {X Y : Fin n → ℝ} (h : ∀ x, X x ≤ Y x) :
    E p X ≤ E p Y := Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (h x) (hp x)

theorem E_comm (p : Fin n → ℝ) (X : Fin n → Fin n → ℝ) :
    E p (fun x => E p (X x)) = E p (fun y => E p (fun x => X x y)) := by
  simp only [E,Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

def hit (c : Fin n → ℝ) (x y : Fin n) : ℝ := if x = y then c x else 0

theorem hit_mean (p c : Fin n → ℝ) (x : Fin n) :
    E p (hit c x) = p x * c x := by
  simp [E, hit, mul_ite]

def D (p c : Fin n → ℝ) (x y : Fin n) : ℝ :=
  hit c x y - p x * c x - p y * c y + E p (fun z => p z * c z)

theorem D_symm (p c : Fin n → ℝ) (x y : Fin n) :
    D p c x y = D p c y x := by
  unfold D hit
  by_cases h : x = y
  · rw [h]
  rw [if_neg h,if_neg (Ne.symm h)]
  ring

theorem D_center (_hs : ∑ x, p x = 1) (c : Fin n → ℝ) (x y : Fin n) :
    D p c x y = centered p (fun z => centered p (hit c z) y) x := by
  have he : E p (fun z => centered p (hit c z) y) =
      p y * c y - E p (fun z => p z * c z) := by
    simp only [centered,E,mul_sub,Finset.sum_sub_distrib]
    simp [hit,mul_ite]
  rw [D,centered,he,centered,hit_mean]
  ring

theorem D_zero (hs : ∑ x, p x = 1) (c : Fin n → ℝ) (x : Fin n) :
    E p (D p c x) = 0 := by
  have h : D p c x = centered p (fun z => centered p (hit c z) x) := by
    funext y
    rw [D_symm, D_center hs]
  rw [h, center_zero hs]

theorem D_var (hp : ∀ x, 0 ≤ p x) (hs : ∑ x, p x = 1) (c : Fin n → ℝ)
    (hc : ∀ x, 0 ≤ p x * c x) (hc' : ∀ x, p x * c x ≤ 4) :
    E p (fun x => E p (fun y => D p c x y ^ 2)) ≤ 16 * n := by
  calc
    _ = E p (fun y => E p (fun x => D p c x y ^ 2)) :=
      E_comm p (fun x y => D p c x y ^ 2)
    _ ≤ E p (fun y => E p (fun x => centered p (hit c x) y ^ 2)) := by
      refine E_mono hp fun y => ?_
      simp_rw [D_center hs]
      exact center_sq hs _
    _ = E p (fun x => E p (fun y => centered p (hit c x) y ^ 2)) :=
      (E_comm p (fun x y => centered p (hit c x) y ^ 2)).symm
    _ ≤ E p (fun x => E p (fun y => hit c x y ^ 2)) := E_mono hp fun x => center_sq hs _
    _ ≤ ∑ _ : Fin n, (16:ℝ) := by
      apply Finset.sum_le_sum
      intro x _
      have h : E p (fun y => hit c x y ^ 2) = p x * (c x ^ 2) := by
        simp [E,hit,ite_pow,mul_ite]
      change p x * E p (fun y => hit c x y ^ 2) ≤ 16
      rw [h,← mul_assoc,← sq,← mul_pow]
      nlinarith only [hc x,hc' x]
    _ = _ := by simp [mul_comm]

/-- The null statistic dominates a kernel whose first and second projections
have controlled moments. Under the null the comparison is exact. -/
def comparison (hp : ∀ x, 0 ≤ p x) (hq : ∀ x, 0 ≤ q x)
    (hs : ∑ x, p x = 1) (ht : ∑ x, q x = 1) (hm : 0 < m) : Bounds p q m := by
  have hn : 0 < n := by
    by_contra! h
    obtain rfl := Nat.eq_zero_of_le_zero h
    simp at hs
  have hd : 0 < floorMass n m := by unfold floorMass; positivity
  let c (x : Fin n) := a (p x) (r q m x)
  let g (x : Fin n) := p x * c x - q x / r q m x
  let l (x : Fin n) := ell (p x) (q x) (r q m x)
  have hcell (x) := cell (hp x) (hq x) hd
  have hcmp (x y) : (∑ i, l i) + centered p g x + centered p g y + D p c x y =
      hit c x y - q x / r q m x - q y / r q m y + ∑ j, q j ^ 2 / r q m j := by
    have hsum : (∑ i, l i) =
        2 * E p g - E p (fun j => p j * c j) + ∑ j, q j ^ 2 / r q m j := by
      simp only [E, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      change p i * (p i * c i) - 2 * p i * (q i / r q m i) + q i ^ 2 / r q m i =
        2 * (p i * (p i * c i - q i / r q m i)) - p i * (p i * c i) + _
      ring
    rw [hsum, centered,centered,D]
    unfold g
    ring
  refine { mu := ∑ i, l i
           b := centered p g
           D := D p c
           lower := ?_
           mu_nonneg := ?_
           b_zero := center_zero hs g
           b_sq := ?_
           D_zero := D_zero hs c
           D_symm := D_symm p c
           D_sq := ?_
           compare := ?_
           null := ?_ }
  · have h := Finset.sum_le_sum (s := Finset.univ) fun x _ => (hcell x).2.2.2.2.1
    change (∑ x, (p x + q x - 2 * Real.sqrt (p x * q x))) ≤ ∑ x, (l x + floorMass n m) at h
    rw [Finset.sum_sub_distrib,Finset.sum_add_distrib,hs,ht,← Finset.mul_sum,
      Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at h
    have hdiv : n * floorMass n m = 1 / (m:ℝ) := by unfold floorMass; field_simp
    rw [hdiv] at h
    linarith
  · exact Finset.sum_nonneg fun i _ => (hcell i).2.2.2.1
  · apply (center_sq hs g).trans
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => (hcell i).2.2.2.2.2
  · refine (D_var hp hs c (fun i => (hcell i).2.1) (fun i => (hcell i).2.2.1)).trans ?_
    exact mul_le_mul_of_nonneg_right (by norm_num) (Nat.cast_nonneg n)
  · intro x y
    rw [hcmp,f]
    unfold hit
    split
    · exact add_le_add_left (sub_le_sub_right (sub_le_sub_right (hcell x).1 _) _) _
    · exact le_rfl
  · intro heq
    have hc (i) : c i = 1 / r q m i := by
      have hqi : q i ≤ r q m i := le_max_left _ _
      have hpq := congrFun heq i
      exact if_pos (by linarith [hp i])
    have hg (i) : g i = 0 := by simp only [g,hc,heq]; ring
    have hb (i) : centered p g i = 0 := by simp [centered,E,hg]
    have hl (i) : l i = 0 := by
      change p i * (p i * c i) - 2 * p i * (q i / r q m i) + q i ^ 2 / r q m i = 0
      rw [hc,heq]
      ring
    have hx : ∑ i, l i = 0 := Finset.sum_eq_zero fun i _ => hl i
    refine ⟨hx,hb,fun x y => ?_⟩
    simpa only [hx,hb,zero_add,hit,hc,f] using hcmp x y

end
end ryo.Test.Kernel
end Unit16

section Unit17
-- ryo.MarkovStoppedRow
/-! The row potential prepays the expected variance of a stopped pair sum.
The linear correction uses the sum at the observed length. -/

namespace ryo.Test.Stopped
noncomputable section
variable {n m : ℕ} {p q : Fin n → ℝ}

def pairs (F : Fin n → Fin n → ℝ) : List (Fin n) → ℝ
  | [] => 0
  | x :: l => (l.map (F x)).sum + pairs F l

def V (p : Fin n → ℝ) (D : Fin n → Fin n → ℝ) (l : List (Fin n)) :=
  ∑ y, p y * (l.map (D y)).sum ^ 2

theorem quad (h : ∑ x, p x = 1) (g : Fin n → ℝ) (hg : ∑ x, p x * g x = 0) (a b : ℝ) :
    ∑ x, p x * (a + b * g x)^2 = a^2 + b^2 * ∑ x, p x * g x ^ 2 := by
  calc _ = ∑ x, (p x * a^2 + 2*a*b * (p x * g x) + b^2 * (p x * g x ^ 2)) :=
            Finset.sum_congr rfl fun _ _ => by ring
       _ = _ := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib,
          ← Finset.sum_mul, ← Finset.mul_sum, ← Finset.mul_sum, hg, h]
        ring

variable (K : Kernel.Bounds p q m)

theorem row_zero (l : List (Fin n)) : ∑ x, p x * (l.map (K.D x)).sum = 0 := by
  induction l with
  | nil => simp
  | cons y l ih =>
    simp only [List.map_cons, List.sum_cons, mul_add, Finset.sum_add_distrib, ih,
      add_zero]
    simpa only [K.D_symm y] using K.D_zero y

theorem V_step (hp : ∑ x, p x = 1) (l : List (Fin n)) :
    ∑ x, p x * V p K.D (x :: l) ≤ V p K.D l + 41*n := by
  simp only [V, List.map_cons, List.sum_cons, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine le_trans ?_ (add_le_add le_rfl K.D_sq)
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun y _ => ?_
  simp_rw [mul_left_comm (p _) (p y)]
  rw [← Finset.mul_sum]
  have h := quad hp (K.D y) (K.D_zero y) (l.map (K.D y)).sum 1
  simp only [one_mul, one_pow] at h
  simp_rw [add_comm (K.D y _) (l.map (K.D y)).sum]
  rw [h, mul_add]

def L (l : List (Fin n)) := (l.map K.b).sum ^ 2 / (m * K.mu + 1)

def pot (l : List (Fin n)) :=
  ((m:ℝ) - l.length) / m^2 * V p K.D l +
    49 * n * ((m:ℝ) - l.length) / m + n * L K l

theorem pot_ge (h : ∀ x, 0 ≤ p x) (l : List (Fin n)) (hl : l.length ≤ m) :
    n * L K l ≤ pot K l := by
  have a : 0 ≤ V p K.D l := Finset.sum_nonneg fun x _ =>
    mul_nonneg (h x) (sq_nonneg _)
  have b : 0 ≤ (m:ℝ) - l.length := sub_nonneg.mpr (by exact_mod_cast hl)
  exact le_add_of_nonneg_left (by positivity)

theorem L_nonneg (l : List (Fin n)) : 0 ≤ L K l := by
  have := K.mu_nonneg
  unfold L
  positivity

theorem L_step (hp : ∑ x, p x = 1) (hm : 0 < m) (l : List (Fin n)) :
    ∑ x, p x * L K (x :: l) ≤ L K l + 8 / m := by
  have h := quad hp K.b K.b_zero (l.map K.b).sum 1
  simp only [one_mul, one_pow] at h
  simp only [L,List.map_cons,List.sum_cons,mul_div_assoc',← Finset.sum_div]
  simp_rw [add_comm (K.b _) (l.map K.b).sum]
  rw [h,add_div]
  apply add_le_add le_rfl
  have hu := K.mu_nonneg
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right K.b_sq (Nat.cast_nonneg (α := ℝ) m)]


theorem pot_step (hp : ∑ x, p x = 1) (hm : 0 < m) (l : List (Fin n))
    (hl : l.length < m) (a : ℝ) :
    ∑ x, p x * ((a + (l.map (K.D x)).sum / m)^2 + pot K (x :: l)) ≤
      a^2 + pot K l := by
  let r := (m:ℝ) - (l.length + 1)
  have hs : 0 ≤ r := sub_nonneg.mpr (by exact_mod_cast hl)
  have hu : r ≤ (m:ℝ) := sub_le_self _ (by positivity)
  have hv := mul_le_mul_of_nonneg_left (V_step K hp l)
    (show 0 ≤ r / (m:ℝ)^2 by positivity)
  have hx := mul_le_mul_of_nonneg_left (L_step K hp hm l)
    (Nat.cast_nonneg (α := ℝ) n)
  have hq := quad hp (fun x => (l.map (K.D x)).sum) (row_zero K l) a (1 / m)
  simp only [one_div, inv_mul_eq_div] at hq
  have hq' : ∑ x, p x * (a + (l.map (K.D x)).sum / m)^2 =
      a^2 + V p K.D l / (m:ℝ)^2 := by
    rw [hq, inv_pow, inv_mul_eq_div]
    rfl
  simp only [mul_add, Finset.sum_add_distrib]
  rw [hq']
  simp only [pot, List.length_cons, Nat.cast_add, Nat.cast_one]
  change _ + ∑ x, p x * (r / (m:ℝ)^2 * V p K.D (x :: l) +
    49 * n * r / m + n * L K (x :: l)) ≤ _
  simp only [mul_add, Finset.sum_add_distrib]
  simp_rw [mul_left_comm (p _) (r / (m:ℝ)^2),mul_left_comm (p _) (n : ℝ)]
  rw [← Finset.mul_sum, ← Finset.sum_mul,hp,one_mul,← Finset.mul_sum]
  have hbudget : r / (m:ℝ)^2 * (41*n) ≤ 41*n / m := by
    field_simp
    nlinarith [mul_le_mul_of_nonneg_right hu (Nat.cast_nonneg (α := ℝ) n)]
  rw [show (m:ℝ)-l.length = r+1 by unfold r;ring]
  simp only [div_eq_mul_inv] at hv hx hbudget ⊢
  linarith only [hv,hx,hbudget]

theorem incr (x : Fin n) (l : List (Fin n)) :
    l.length * (K.mu + K.b x) + (l.map K.b).sum + (l.map (K.D x)).sum ≤
      (l.map (Kernel.f q m x)).sum := by
  induction l with
  | nil => simp
  | cons y l ih =>
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.cast_add,Nat.cast_one]
    linarith only [ih,K.compare x y]

theorem pairs_ge (l : List (Fin n)) :
    pairs K.D l + l.length * ((l.length:ℝ)-1) * K.mu / 2 +
      ((l.length:ℝ)-1) * (l.map K.b).sum ≤ pairs (Kernel.f q m) l := by
  induction l with
  | nil => simp [pairs]
  | cons x l ih =>
    simp only [pairs,List.length_cons,List.map_cons,List.sum_cons,Nat.cast_add,Nat.cast_one]
    linarith only [ih, incr K x l]

theorem complete_square {m k u s h z : ℝ} (hm : 0 < m) (hk : 2 ≤ k) (hkm : k ≤ m)
    (hu : 0 ≤ u) (hh : 2*h-1/m ≤ u) (hz : k*(k-1)*u/2 + (k-1)*s ≤ z) :
    k^2 / m * h ≤ 4*(z/m + s^2/(m*u+1)+1) := by
  have ha : 0 < m*u+1 := by positivity
  have hb : 0 ≤ (k-1)^2*(m*u+1) + 4*m*(k-1)*s + 4*m^2*(s^2/(m*u+1)) := by
    apply nonneg_of_mul_nonneg_left _ ha
    rw [add_mul, mul_assoc (4*m^2), div_mul_cancel₀ _ ha.ne']
    convert sq_nonneg ((k-1)*(m*u+1)+2*m*s) using 1
    ring
  have he : 2*m*h ≤ m*u+1 := by
    have := mul_le_mul_of_nonneg_left hh hm.le
    rw [mul_sub,mul_one_div,div_self hm.ne'] at this
    linarith
  have h1 := mul_le_mul_of_nonneg_left he (sq_nonneg k)
  have h2 := mul_le_mul_of_nonneg_left hz hm.le
  have h3 : 0 ≤ m*u*(k^2-2) := mul_nonneg (mul_nonneg hm.le hu) (by nlinarith)
  have h4 : k^2 ≤ m^2 := by nlinarith
  have h5 : m * m * (z/m) = m*z := by field_simp
  rw [div_mul_eq_mul_div, div_le_iff₀ hm]
  apply le_of_mul_le_mul_left _ hm
  rw [mul_comm _ m, ← mul_assoc, ← mul_assoc, mul_left_comm _ (4:ℝ),mul_add,mul_add (m*m),h5]
  linarith only [h1,h2,h3,h4,hb,hk,sq_nonneg m]

theorem signal (hm : 0 < m) (l : List (Fin n)) (hl : l.length ≤ m) :
    (l.length:ℝ)^2 / m * (1 - ∑ j,Real.sqrt (p j*q j)) ≤
    4*(pairs (Kernel.f q m) l / m - pairs K.D l / m + L K l + 1) := by
  have hu := L_nonneg K l
  have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm
  by_cases hk : 2 ≤ l.length
  · rw [← sub_div]
    refine complete_square (by positivity) (by exact_mod_cast hk)
      (by exact_mod_cast hl) K.mu_nonneg K.lower ?_
    linarith only [pairs_ge K l]
  · cases l with
    | nil => simp only [List.length_nil,pairs,Nat.cast_zero,zero_pow (by decide : 2 ≠ 0),zero_div,zero_mul];linarith
    | cons x l =>
      have h : l = [] := List.length_eq_zero_iff.mp (by simp only [List.length_cons] at hk; omega)
      subst l
      simp only [List.length_cons,List.length_nil,Nat.cast_one,
        zero_add,one_pow,pairs,List.map_nil,List.sum_nil,zero_div,sub_zero]
      have h1 : 1 / (m:ℝ) ≤ 1 := by rw [div_le_iff₀ (by positivity)];linarith
      have h2 : 0 ≤ ∑ j,Real.sqrt (p j*q j) := Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _
      linarith only [hu,h1,mul_nonneg (show (0:ℝ) ≤ 1/m by positivity) h2]

end
end ryo.Test.Stopped
end Unit17

section Unit18
-- ryo.MarkovStopped
/-! Stopping each row after its first prescribed number of departures.
A single potential controls both the centered quadratic sum and the
linear remainder under the actual adaptive order of the departures. -/
open TCS500.Full.D
namespace ryo.Test.Stopped
noncomputable section
variable {n t : ℕ} {P Q : Chain n}

abbrev St (n : ℕ) := Fin n → List (Fin n)

def step (m : Fin n → ℕ) (A : St n) (s j : Fin n) :=
  if (A s).length < m s then Function.update A s (j :: A s) else A

def run (m : Fin n → ℕ) (A : St n) (s : Fin n) {t : ℕ} (v : Fin t → Fin n) : St n :=
  match t with
  | 0 => A
  | k+1 => run m (step m A s (v 0)) (v 0) (fun j : Fin k => v j.succ)

def Z (Q : Chain n) (m : Fin n → ℕ) (s : Fin n) (v : Fin t → Fin n) :=
  ∑ i, pairs (Kernel.f (Q i) (m i)) (run m (fun _ => []) s v i) / (m i:ℝ)

theorem run_cons (m : Fin n → ℕ) (A : St n) (s j : Fin n) (v : Fin t → Fin n) :
    run m A s (Fin.cons j v : Fin (t+1) → Fin n) = run m (step m A s j) j v := by
  rw [run]
  simp

theorem step_len (m : Fin n → ℕ) (A : St n) (s j i : Fin n)
    (ha : ∀ x, (A x).length ≤ m x) :
    (step m A s j i).length = min ((A i).length + if s=i then 1 else 0) (m i) := by
  by_cases h : s = i
  · subst i
    unfold step
    split <;> simp only [Function.update_self, List.length_cons, if_true] <;>
      have := ha s <;> omega
  · simp only [step,if_neg h,add_zero,min_eq_left (ha i)]
    split <;> simp [Function.update_of_ne (Ne.symm h)]

theorem run_len (m : Fin n → ℕ) (A : St n) (s : Fin n) (v : Fin t → Fin n) (i : Fin n)
    (ha : ∀ x, (A x).length ≤ m x) :
    (run m A s v i).length = min ((A i).length + visits s v i) (m i) := by
  induction t generalizing A s with
  | zero => simp [run,ha i]
  | succ t ih =>
    obtain ⟨⟨j,w⟩,rfl⟩ := (Fin.consEquiv fun _ : Fin (t+1) => Fin n).surjective v
    change (run m A s (Fin.cons j w : Fin (t+1) → Fin n) i).length =
      min ((A i).length + visits s (Fin.cons j w : Fin (t+1) → Fin n) i) (m i)
    rw [run_cons,visits_cons,ih _ _ _ (fun x => by rw [step_len _ _ _ _ _ ha];exact min_le_right _ _),
      step_len _ _ _ _ _ ha]
    omega

theorem sum_upd (f : Fin n → List (Fin n) → ℝ) (A : St n) (s : Fin n)
    (l : List (Fin n)) :
    (∑ i, f i (Function.update A s l i)) = (∑ i, f i (A i)) - f s (A s) + f s l := by
  calc
    _ = ∑ i, (f i (A i) + if i=s then f s l - f s (A s) else 0) := by
          apply Finset.sum_congr rfl
          intro i _
          by_cases h : i = s
          · subst i; simp
          · simp [h]
    _ = _ := by rw [Finset.sum_add_distrib]; simp; ring

variable {m : Fin n → ℕ} (K : ∀ i, Kernel.Bounds (P i) (Q i) (m i))

def M (A : St n) := ∑ i, pairs (K i).D (A i) / (m i:ℝ)
def potential (A : St n) := M K A ^ 2 + ∑ i, pot (K i) (A i)

theorem potential_step (hP : symmetricChain P) (hm : ∀ i, 0 < m i) (A : St n) (s : Fin n) :
    ∑ x, P s x * potential K (step m A s x) ≤ potential K A := by
  by_cases hl : (A s).length < m s
  · have hM (x : Fin n) : M K (step m A s x) =
        M K A + ((A s).map ((K s).D x)).sum / (m s : ℝ) := by
      unfold M step
      rw [if_pos hl, sum_upd (fun i l => pairs (K i).D l / (m i:ℝ)), pairs, add_div]
      ring
    have ht (x : Fin n) : potential K (step m A s x) =
        ((M K A + ((A s).map ((K s).D x)).sum / (m s : ℝ)) ^ 2 +
          pot (K s) (x :: A s)) + ((∑ i, pot (K i) (A i)) - pot (K s) (A s)) := by
      unfold potential
      rw [hM,step,if_pos hl,sum_upd (fun i l => pot (K i) l)]
      ring
    simp_rw [ht]
    simp only [mul_add, Finset.sum_add_distrib]
    rw [← Finset.sum_mul,hP.2 s,one_mul]
    have h := pot_step (K s) (hP.2 s) (hm s) (A s) hl (M K A)
    simp only [mul_add,Finset.sum_add_distrib] at h
    unfold potential
    linarith only [h]
  · simp only [step, if_neg hl, ← Finset.sum_mul,hP.2 s,one_mul,le_refl]

theorem potential_run (hP : symmetricChain P) (hm : ∀ i, 0 < m i) (A : St n) (s : Fin n) :
    mean P s (fun v : Fin t → Fin n => potential K (run m A s v)) ≤ potential K A := by
  induction t generalizing A s with
  | zero =>
    simp only [run,mean,← Finset.sum_mul,sum_pathMass hP, one_mul,le_refl]
  | succ t ih =>
    rw [mean_succ]
    refine le_trans ?_ (potential_step K hP hm A s)
    refine Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left ?_ (hP.1 s j).1
    simp_rw [run_cons]
    exact ih _ _


theorem initial (hm : ∀ i, 0 < m i) :
    potential K (fun _ => []) = 49 * (n:ℝ)^2 := by
  have h (i : Fin n) : pot (K i) [] = 49 * n := by
    have : 0 < (m i:ℝ) := by exact_mod_cast hm i
    simp [pot,L,V]
    field_simp
  simp [potential,M,pairs,h]
  ring

theorem pot_bound (hP : symmetricChain P) (A : St n) (ha : ∀ i, (A i).length ≤ m i) :
    M K A ^ 2 + n * (∑ i, L (K i) (A i)) ≤ potential K A := by
  unfold potential
  apply add_le_add le_rfl
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => pot_ge (K i) (fun x => (hP.1 _ _).1) (A i) (ha i)

theorem run_le (m : Fin n → ℕ) (s : Fin n) (v : Fin t → Fin n) (i : Fin n) :
    (run m (fun _ => []) s v i).length ≤ m i := by
  rw [run_len m _ s v i (fun _ => Nat.zero_le _)]
  exact min_le_right _ _

def comparison (hP : symmetricChain P) (hQ : symmetricChain Q) (m : Fin n → ℕ)
    (hm : ∀ i, 0 < m i) (i : Fin n) : Kernel.Bounds (P i) (Q i) (m i) :=
  Kernel.comparison (fun _ => (hP.1 _ _).1) (fun _ => (hQ.1 _ _).1)
    (hP.2 i) (hQ.2 i) (hm i)

theorem nullBound (hQ : symmetricChain Q) (m : Fin n → ℕ) (hm : ∀ i, 0 < m i) (s : Fin n) :
    mean Q s (fun v : Fin t → Fin n => Z Q m s v ^ 2) ≤ 50*(n : ℝ)^2 := by
  let C := comparison hQ hQ m hm
  have main := potential_run (t := t) C hQ hm (fun _ => []) s
  rw [initial C hm] at main
  refine le_trans ?_ (main.trans (by linarith [sq_nonneg (n:ℝ)]))
  unfold mean
  refine Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left ?_ (pathMass_nonneg hQ s v)
  have hd (i : Fin n) : (C i).D = Kernel.f (Q i) (m i) :=
    funext fun x => funext fun y => ((C i).null rfl).2.2 x y
  have hb := pot_bound C hQ _ (run_le m s v)
  simp only [M,hd] at hb
  exact le_trans (le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg (α := ℝ) n)
    (Finset.sum_nonneg fun i _ => L_nonneg (C i) _))) hb

theorem event (hP : symmetricChain P) (hm : ∀ i, 0 < m i) (s : Fin n)
    (v : Fin t → Fin n)
    (hz : Z Q m s v < 1000*n)
    (hs : (1000000:ℝ)*n ≤ ∑ i, ((min (visits s v i) (m i):ℕ):ℝ)^2 / m i *
      (1 - ∑ j,Real.sqrt (P i j*Q i j))) :
    10000 * (n:ℝ)^2 ≤ potential K (run m (fun _ => []) s v) := by
  let A := run m (fun _ => []) s v
  have hlen (i : Fin n) : (A i).length = min (visits s v i) (m i) := by
    unfold A
    rw [run_len m _ s v i (fun _ => Nat.zero_le _)]
    simp
  have hl := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
    signal (K i) (hm i) (A i) (run_le _ _ _ _)
  simp only [hlen,← Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_sub_distrib,
    Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one] at hl
  have h : (1000000:ℝ)*n ≤ (4:ℝ)*(Z Q m s v - M K A + (∑ i, L (K i) (A i)) + n) :=
    hs.trans hl
  have hx : (20000:ℝ)*n ≤ - M K A + (∑ i, L (K i) (A i)) :=
    by linarith only [h,hz,Nat.cast_nonneg (α := ℝ) n]
  refine le_trans ?_ (pot_bound K hP A (run_le m s v))
  linarith only [mul_le_mul_of_nonneg_left hx (Nat.cast_nonneg (α := ℝ) n),
    sq_nonneg (M K A + n),sq_nonneg (M K A),sq_nonneg (n:ℝ)]

theorem alternative (hP : symmetricChain P) (hQ : symmetricChain Q)
    (m : Fin n → ℕ) (hm : ∀ i, 0 < m i) (s : Fin n) :
    mean P s (fun v : Fin t → Fin n => if Z Q m s v < 1000*n ∧
      (1000000:ℝ)*n ≤ ∑ i, ((min (visits s v i) (m i):ℕ):ℝ)^2 / m i *
        (1 - ∑ j,Real.sqrt (P i j*Q i j)) then 1 else 0) ≤ 1/100 := by
  let C := comparison hP hQ m hm
  have h := potential_run (t := t) C hP hm (fun _ => []) s
  rw [initial C hm] at h
  have hn : 0 < n := Nat.zero_lt_of_lt s.isLt
  apply le_of_mul_le_mul_left _ (show 0 < 10000*(n:ℝ)^2 by positivity)
  refine le_trans ?_ (h.trans (by linarith [sq_nonneg (n:ℝ)]))
  unfold mean
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro v _
  rw [mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (pathMass_nonneg hP s v)
  dsimp only
  split
  · rename_i hx
    rw [mul_one]
    exact event C hP hm s v hx.1 hx.2
  · rw [mul_zero]
    refine le_trans ?_ (pot_bound C hP _ (run_le m s v))
    exact add_nonneg (sq_nonneg _) (mul_nonneg (Nat.cast_nonneg _)
      (Finset.sum_nonneg fun i _ => L_nonneg _ _))

end
end ryo.Test.Stopped
end Unit18

section Unit19
-- ryo.MarkovFixedComplete
/-! A deterministic Boolean table exists for the finite reference screen.
The construction can use real square roots. The finite search program
only needs to certify the resulting table. -/

open TCS500.Full.D
namespace ryo.Test
noncomputable section

theorem fixed_complete {n T : ℕ} (hn : 2 ≤ n) (ht : 0 < T)
    {Q : Chain n} (hQ : symmetricChain Q) (s : Fin n)
    (m : Fin n → ℕ) (hm : ∀ i, 0 < m i) (hb : ∀ i, m i ≤ 2*T+1)
    (hpass : mean Q s (fun v : Path n T => if (T:ℝ) ≤ 100000 * ∑ i, clipVec (visits s v) m i ^ 2 ∧
      clipEnergy Q (visits s v) m ≤ 100000 * (n:ℝ) then 0 else 1) ≤ 1/20) :
    ∃ b : Path n T → Bool, FixedCert Q s b := by
  let ok (v : Path n T) := (T:ℝ) ≤ 100000 * ∑ i, clipVec (visits s v) m i ^ 2 ∧
      clipEnergy Q (visits s v) m ≤ 100000 * (n:ℝ)
  let b (v : Path n T) := if ok v ∧ Stopped.Z Q m s v < 1000*n then true else false
  refine ⟨b, ?_, ?_⟩
  · let fail (v : Path n T) : ℝ := if ok v then 0 else 1
    let a := 1000000 * (n:ℝ)^2
    have hn' : 0 < n := by omega
    have ha : 0 < a := by unfold a; positivity
    have he (v : Path n T) : a * (1 - bit (b v)) ≤ a * fail v + Stopped.Z Q m s v ^ 2 := by
      unfold b fail
      by_cases h : ok v
      · rw [if_pos h]
        by_cases hz : Stopped.Z Q m s v < 1000*n
        · simp [h,hz,bit,sq_nonneg]
        · have hz' := le_of_not_gt hz
          simp only [if_neg (not_and.mpr fun _ => hz),bit, Bool.false_eq_true,if_false]
          unfold a
          nlinarith only [pow_le_pow_left₀ (by positivity) hz' 2]
      · simp only [if_neg (not_and.mpr fun hx => absurd hx h),if_neg h,bit,
          Bool.false_eq_true,if_false]
        linarith only [sq_nonneg (Stopped.Z Q m s v)]
    have hsum := avg_mono hQ s he
    rw [avg_scale,avg_add,avg_scale] at hsum
    have hf : mean Q s fail ≤ 1/20 := hpass
    apply le_of_mul_le_mul_left _ ha
    have hnul := Stopped.nullBound (t := T) hQ m hm s
    have hu : 50 * (n:ℝ)^2 ≤ a/100 := by unfold a;linarith only [sq_nonneg (n:ℝ)]
    linarith only [hsum,hnul,hu,mul_le_mul_of_nonneg_left hf ha.le,ha]
  · intro c hR hl screen
    obtain ⟨P,hP,hle⟩ := Grid.complete hR
    have halt := Stopped.alternative (t := T) hP hQ m hm s
    refine le_trans ?_ (halt.trans (by norm_num))
    unfold mean
    apply Finset.sum_le_sum
    intro v _
    have hv (i : Fin n) : visits s v i ≤ T := by
      have h := Finset.single_le_sum (f := fun i => (visits s v i : ℝ))
        (fun i _ => Nat.cast_nonneg _) (Finset.mem_univ i)
      rw [total_visits] at h
      exact_mod_cast h
    dsimp only
    by_cases h : ok v ∧ Stopped.Z Q m s v < 1000*n
    · let u : Fin n → Fin (2*T+2) := fun i => ⟨visits s v i, by have := hv i;omega⟩
      let w : Fin n → Fin (2*T+2) := fun i => ⟨m i, by have := hb i;omega⟩
      have htst : 10000000 * (n:ℝ) ≤
          ∑ i, clipVec (visits s v) m i ^ 2 * tri (Grid.matrix c) Q i :=
        screen u w hm h.1.1 h.1.2
      have hx (i) : clipVec (visits s v) m i ^ 2 ≤ (T:ℝ) := by
        rw [clipVec_sq,div_le_iff₀ (by exact_mod_cast hm i), sq]
        apply mul_le_mul _ _ (Nat.cast_nonneg _) (Nat.cast_nonneg _)
        · exact_mod_cast (min_le_left (visits s v i) (m i)).trans (hv i)
        · exact_mod_cast min_le_right (visits s v i) (m i)
      have htri := (sum_rowGap_tri hP hQ hR hle
        (fun i => clipVec (visits s v) m i ^ 2) (fun _ => sq_nonneg _) hx hl).2
      have hd : 1000000 * (n:ℝ) ≤
          ∑ i, clipVec (visits s v) m i ^ 2 * rowGap P Q i := by
        linarith only [htst,htri,Nat.cast_nonneg (α := ℝ) n]
      simp only [clipVec_sq,rowGap] at hd
      rw [if_pos ⟨h.2,hd⟩]
      simp only [b,if_pos h,bit,if_true,mul_one]
      exact Grid.mass_mono hR hle s v
    · simp only [b,if_neg h,bit,Bool.false_eq_true,if_false,mul_zero]
      exact mul_nonneg (pathMass_nonneg hP _ _) (by split <;> norm_num)

end
end ryo.Test
end Unit19

section Unit20
-- ryo.MarkovFixedSound
/-! Rounding down a separated chain preserves the finite screen. A certified
test against the resulting grid therefore controls all separated chains. -/

open TCS500.Full.D
namespace ryo.Test
noncomputable section

variable {n T : ℕ} {ε : ℚ} {P Q R : Chain n}

theorem samples_pos (hn : 2 ≤ n) (he : 0 < ε) : 0 < Samples n ε := by
  have h : 0 < n := by omega
  exact Nat.ceil_pos.mpr (by positivity)

theorem clipVec_sq_le (N m : Fin n → ℕ) (i : Fin n) (hm : 0 < m i) :
    clipVec N m i ^ 2 ≤ m i := by
  rw [clipVec_sq, div_le_iff₀ (by positivity), ← sq]
  exact pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr (min_le_right _ _)) _

theorem screen_of_far (hP : symmetricChain P) (hQ : symmetricChain Q)
    (hR : Grid.LowerChain R) (hle : ∀ i j, R i j ≤ P i j)
    (hloss : ∀ i, ((2*T+1:ℕ):ℝ) * (1 - ∑ j, R i j) ≤ 1)
    (h : 100000000000000 * (n:ℝ) ≤ discrepancy P Q * T) :
    Screen Q R T := by
  intro u v N m hm hsize henergy
  by_cases hdisc : 0 ≤ discrepancy P Q
  · have hclip := energy_le_clipEnergy hQ N m
    have hd := discrepancy_le_energy hP hQ (clipVec N m)
    have hx : ∀ i, clipVec N m i ^ 2 ≤ ((2*T+1:ℕ):ℝ) := fun i =>
      (clipVec_sq_le N m i (hm i)).trans (Nat.cast_le.mpr (Nat.le_of_lt_succ (v i).isLt))
    have htri := (sum_rowGap_tri hP hQ hR hle (fun i => clipVec N m i ^ 2)
      (fun _ => sq_nonneg _) hx hloss).1
    linarith only [h,hclip,hd,htri,henergy,mul_le_mul_of_nonneg_left hsize hdisc,
      Nat.cast_nonneg (α := ℝ) n]
  · have hn : n = 0 := by
      by_contra hne
      have hpos : 0 < n := Nat.pos_of_ne_zero hne
      exact (not_lt.mpr (h.trans (mul_nonpos_of_nonpos_of_nonneg
        (not_le.mp hdisc).le (Nat.cast_nonneg _)))) (by positivity)
    subst n
    simp

theorem fixed_sound (hn : 2 ≤ n) (he : 0 < ε) (hP : symmetricChain P) (hQ : symmetricChain Q)
    (s : Fin n) (b : Path n (Samples n ε) → Bool) (hc : FixedCert Q s b)
    (h : ε < discrepancy P Q) :
    mean P s (fun v : Path n (Samples n ε) => bit (b v)) ≤ 1/6 := by
  let T := Samples n ε
  let M := 100 * T * n
  have ht : 0 < T := samples_pos hn he
  have hn' : 0 < n := by omega
  have hM : 0 < M := by unfold M; positivity
  obtain ⟨c,hr,hle,hloss⟩ := Grid.lower_grid hP M hM
  have hsize : (T:ℝ) * ((n:ℝ) / M) ≤ 1 / 100 := by
    rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by norm_num)]
    unfold M
    push_cast
    exact le_of_eq (by ring)
  have hclose (i : Fin n) : (T : ℝ) * (1 - ∑ j, Grid.matrix c i j) ≤ 1 / 100 :=
    (mul_le_mul_of_nonneg_left (hloss i) (Nat.cast_nonneg T)).trans hsize
  have hlarge (i : Fin n) :
      ((2*T+1:ℕ) : ℝ) * (1 - ∑ j, Grid.matrix c i j) ≤ 1 := by
    have hratio : ((2*T+1:ℕ) : ℝ) ≤ 3 * (T : ℝ) := by exact_mod_cast (show 2*T+1 ≤ 3*T by omega)
    apply (mul_le_mul_of_nonneg_right hratio (sub_nonneg.mpr (hr.2 i))).trans
    linarith only [hclose i]
  have hdisc : 100000000000000 * (n : ℝ) ≤ discrepancy P Q * T := by
    have hrat : (100000000000000:ℚ)*n ≤ T * ε :=
      (div_le_iff₀ he).mp (Nat.le_ceil _)
    rw [mul_comm]
    apply le_trans _ (mul_le_mul_of_nonneg_right h.le (Nat.cast_nonneg T))
    rw [mul_comm (ε : ℝ), mul_comm (n : ℝ)]
    exact_mod_cast hrat
  have htest := hc.2 c hr (fun i => (hclose i).trans (by norm_num))
    (screen_of_far hP hQ hr hle hlarge hdisc)
  have hdiff : mean P s (fun v : Path n T => bit (b v)) -
      mean (Grid.matrix c) s (fun v : Path n T => bit (b v)) ≤
      1 - ∑ v : Path n T, pathMass (Grid.matrix c) s v := by
    rw [mean, mean, ← Finset.sum_sub_distrib, ← sum_pathMass hP T s, ← Finset.sum_sub_distrib]
    apply Finset.sum_le_sum
    intro v _
    rw [← sub_mul]
    exact mul_le_of_le_one_right (sub_nonneg.mpr (Grid.mass_mono hr hle s v))
      (by unfold bit; split <;> norm_num)
  have hm := (Grid.mass_loss hr (by positivity) hloss s T).trans hsize
  linarith only [htest,hdiff,hm]

end
end ryo.Test
end Unit20

section Unit21
-- ryo.MarkovMachine
/-! Deterministic structured programs for the benchmark machine. A finite
execution may have arbitrary intermediate integer values. It is simulated
for every sufficiently large fuel and integer cap, uniformly over coins. -/

open TCS500.Full.D Atlas500.B
namespace ryo.Test.Machine
noncomputable section

structure Store where
  regs : ℕ → ℝ := fun _ => 0
  ints : ℕ → ℕ := fun _ => 0

def Store.w (s : Store) (i : ℕ) (x : ℝ) : Store :=
  {s with regs := Function.update s.regs i x}

def Store.iw (s : Store) (i x : ℕ) : Store :=
  {s with ints := Function.update s.ints i x}

def Store.state (s : Store) (pc limit : ℕ) : RState :=
  {limit, pc, regs := s.regs, ints := s.ints}

inductive Atom
  | lit (i : ℕ) (q : ℚ)
  | plus (i a b : ℕ)
  | minus (i a b : ℕ)
  | times (i a b : ℕ)
  | div (i a b : ℕ)
  | intLit (i v : ℕ)
  | iadd (i a b : ℕ)
  | real (i a : ℕ)
  | read (i a : ℕ)

def Atom.op : Atom → ROp
  | .lit i q => .literal i q
  | .plus i a b => .bin i a b .plus
  | .minus i a b => .bin i a b .minus
  | .times i a b => .bin i a b .times
  | .div i a b => .bin i a b .divide
  | .intLit i v => .intLit i v
  | .iadd i a b => .iadd i a b
  | .real i a => .intoReal i a
  | .read i a => .readInput i a

def Atom.safe (s : Store) : Atom → Prop
  | .div _ _ b => s.regs b ≠ 0
  | _ => True

def Atom.act (x : List ℝ) (s : Store) : Atom → Store
  | .lit i q => s.w i q
  | .plus i a b => s.w i (s.regs a + s.regs b)
  | .minus i a b => s.w i (s.regs a - s.regs b)
  | .times i a b => s.w i (s.regs a * s.regs b)
  | .div i a b => s.w i (s.regs a / s.regs b)
  | .intLit i v => s.iw i v
  | .iadd i a b => s.iw i (s.ints a + s.ints b)
  | .real i a => s.w i (s.ints a)
  | .read i a => s.w i (x[s.ints a]?.getD 0)

inductive Cmd
  | one (a : Atom)
  | seq (u v : Cmd)
  | loop (a b : ℕ) (body : Cmd)

inductive Eval (x : List ℝ) : Cmd → Store → Store → Prop
  | one {a : Atom} {s : Store} (h : a.safe s) : Eval x (.one a) s (a.act x s)
  | seq {u v : Cmd} {s t r : Store} (h : Eval x u s t) (g : Eval x v t r) :
      Eval x (.seq u v) s r
  | stop {a b : ℕ} {body : Cmd} {s : Store} (h : s.regs b ≤ s.regs a) :
      Eval x (.loop a b body) s s
  | step {a b : ℕ} {body : Cmd} {s t r : Store} (h : s.regs a < s.regs b)
      (g : Eval x body s t) (e : Eval x (.loop a b body) t r) :
      Eval x (.loop a b body) s r

def Cmd.code : Cmd → ℕ → List ROp
  | .one a, _ => [a.op]
  | .seq u v, i => u.code i ++ v.code (i + (u.code i).length)
  | .loop a b body, i =>
    let c := body.code (i+1)
    .branch a b (i+1) (i+1+c.length+1) :: c ++ [.jump i]

theorem Cmd.rat (c : Cmd) (i : ℕ) : ratProg (c.code i) := by
  induction c generalizing i with
  | one a =>
    cases a <;> simp [ratProg, code, Atom.op]
  | seq u v ih ig =>
    intro j y hy
    exact (List.mem_append.mp hy).elim (ih i j y) (ig _ j y)
  | loop a b body ih =>
    intro j y hy
    simp only [code, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
      reduceCtorEq, false_or] at hy
    exact ih _ j y hy

def At (p : List ROp) (i : ℕ) (c : List ROp) : Prop :=
  ∃ l r, p = l ++ c ++ r ∧ l.length = i

theorem At.split {p u v : List ROp} {i : ℕ} (h : At p i (u ++ v)) :
    At p i u ∧ At p (i + u.length) v := by
  obtain ⟨l, r, rfl, rfl⟩ := h
  exact ⟨⟨l, v ++ r, by simp, rfl⟩, ⟨l ++ u, r, by simp, by simp⟩⟩

theorem At.head {p c : List ROp} {i : ℕ} {a : ROp} (h : At p i (a :: c)) :
    p[i]? = some a := by
  obtain ⟨l, r, rfl, rfl⟩ := h
  rw [List.append_assoc, List.getElem?_append_right (by omega)]
  simp

theorem At.tail {p c : List ROp} {i : ℕ} {a : ROp} (h : At p i (a :: c)) :
    At p (i + 1) c :=
  (At.split (u := [a]) (v := c) h).2

variable {p : List ROp} {x : List ℝ} {i j k : ℕ} {s t r : Store}

def Trace (p : List ROp) (x : List ℝ) (i : ℕ) (s : Store) (j : ℕ) (r : Store) : Prop :=
  ∃ steps cap : ℕ, ∀ L ≥ cap, ∀ (fuel : ℕ) (coins : ℕ → Bool),
    rrun p x (fuel+steps) coins (s.state i L) =
      rrun p x fuel (fun a => coins (a+steps)) (r.state j L)

theorem Trace.trans (h : Trace p x i s j t) (g : Trace p x j t k r) : Trace p x i s k r := by
  obtain ⟨n, m, h⟩ := h
  obtain ⟨a, b, g⟩ := g
  refine ⟨a+n, max m b, ?_⟩
  intro L hL fuel coins
  rw [← Nat.add_assoc, h L (by omega), g L (by omega)]
  simp only [Nat.add_assoc]

theorem atom_trace {a : Atom} (hp : p[i]? = some a.op) (h : a.safe s) :
    Trace p x i s (i+1) (a.act x s) := by
  refine ⟨1, match a with
      | .intLit _ v => v
      | .iadd _ u v => s.ints u + s.ints v
      | _ => 0, ?_⟩
  intro L hL fuel coins
  cases a <;> simp only [Atom.safe, Atom.op] at hp h hL <;>
    rw [rrun] <;> simp only [Store.state, hp, Atom.act, Store.w, Store.iw, h, hL,
      if_false, if_true]

theorem branch_trace {a b m n : ℕ} (hp : p[i]? = some (.branch a b m n)) :
    Trace p x i s (if s.regs a < s.regs b then m else n) s := by
  refine ⟨1, 0, ?_⟩
  intro L _ fuel coins
  rw [rrun]
  simp only [Store.state, hp]
  rfl

theorem jump_trace (hp : p[i]? = some (.jump j)) : Trace p x i s j s := by
  refine ⟨1, 0, ?_⟩
  intro L _ fuel coins
  rw [rrun]
  simp only [Store.state, hp]

theorem Eval.compile {c : Cmd} (h : Eval x c s r) (hp : At p i (c.code i)) :
    Trace p x i s (i + (c.code i).length) r := by
  induction h generalizing i with
  | one h => exact atom_trace hp.head h
  | seq h g ih ig =>
    rw [Cmd.code] at hp ⊢
    rw [List.length_append, ← Nat.add_assoc]
    exact (ih hp.split.1).trans (ig hp.split.2)
  | @stop a b body s h =>
    simp only [Cmd.code, List.cons_append, List.length_cons, List.length_append,
      List.length_nil] at hp ⊢
    have ht := branch_trace (s := s) (x := x) hp.head
    rw [if_neg (not_lt_of_ge h)] at ht
    convert ht using 1
    omega
  | @step a b body s t r h g e ig ie =>
    have again := ie hp
    simp only [Cmd.code, List.cons_append] at hp
    have ht := branch_trace (s := s) (x := x) hp.head
    rw [if_pos h] at ht
    exact ht.trans ((ig hp.tail.split.1).trans
      ((jump_trace hp.tail.split.2.head).trans again))

def Cmd.program (c : Cmd) : List ROp := c.code 0 ++ [.emit 0, .halt]

theorem Cmd.program_rat (c : Cmd) : ratProg c.program := by
  intro i y hy
  simp [program] at hy
  exact c.rat 0 i y hy

theorem Eval.eventual {c : Cmd} (h : Eval x c {} r) :
    ∃ N : ℕ, ∀ t ≥ N, ∀ coins : Fin t → Bool,
      fixedRealRun c.program x t coins = some [r.regs 0] := by
  have hp : At c.program 0 (c.code 0 ++ [.emit 0, .halt]) := ⟨[], [], by simp [Cmd.program], rfl⟩
  obtain ⟨steps, cap, trace⟩ := h.compile hp.split.1
  refine ⟨steps + cap + 2, ?_⟩
  intro t ht coins
  have hn : cap ≤ (x.length+t+2)^3 := by
    exact (show cap ≤ x.length+t+2 by omega).trans (Nat.le_self_pow (by decide) _)
  let f : ℕ → Bool := fun j => if h : j < t then coins ⟨j,h⟩ else false
  obtain ⟨u, hu⟩ : ∃ u, t = (u+2)+steps := ⟨t-steps-2, by omega⟩
  change rrun _ _ t f _ = _
  conv => lhs; arg 3; rw [hu]
  have tr := trace _ hn (u+2) f
  refine tr.trans ?_
  have he := hp.split.2.head
  have hh := hp.split.2.tail.head
  rw [rrun]
  simp only [Store.state, he]
  rw [rrun]
  simp only [hh, List.reverse_cons, List.reverse_nil, List.nil_append]

theorem computesVote {n m : ℕ} {ε : ℚ} {Q : Chain n} {s : Fin n}
    {f : (Fin m → Fin n) → ℝ} {c : Cmd}
    (h : ∀ v, ∃ r, Eval (tape ε Q s v) c {} r ∧ r.regs 0 = bit (vote (f v))) :
    ComputesVote c.program ε Q s f := by
  classical
  have each (v : Fin m → Fin n) : ∃ N : ℕ, ∀ t ≥ N, ∀ coins : Fin t → Bool,
      fixedRealRun c.program (tape ε Q s v) t coins = some [bit (vote (f v))] := by
    obtain ⟨r, hr, he⟩ := h v
    rw [← he]
    exact hr.eventual
  choose N hN using each
  refine ⟨Finset.univ.sup N, fun v => hN v _ (Finset.le_sup (Finset.mem_univ v))⟩

end
end ryo.Test.Machine
end Unit21

section Unit22
-- ryo.MarkovArithmetic
/-! A semantic calculus for computing real functions of the input tape and
local loop indices. Code generated for a fresh register preserves all lower
real registers. Integer registers are scratch space. -/

namespace ryo.Test.Machine
noncomputable section

def Same (k : ℕ) (s t : Store) := ∀ i < k, t.regs i = s.regs i

theorem Same.trans {s t u : Store} {k l : ℕ} (h : Same k s t) (g : Same l t u)
    (hle : k ≤ l) : Same k s u :=
  fun i hi => (g i (by omega)).trans (h i hi)

theorem Same.mono {s t : Store} {k l : ℕ} (h : Same k s t) (hle : l ≤ k) : Same l s t :=
  fun i hi => h i (by omega)

@[simp] theorem Store.w_self (s : Store) (i : ℕ) (x : ℝ) : (s.w i x).regs i = x := by
  simp [w]

@[simp] theorem Store.w_other (s : Store) {i j : ℕ} (h : j ≠ i) (x : ℝ) :
    (s.w i x).regs j = s.regs j := by simp [w, h]

theorem Store.w_same (s : Store) (i : ℕ) (x : ℝ) : Same i s (s.w i x) :=
  fun j hj => s.w_other (by omega) x

structure Context (α : Type) where
  tape : α → List ℝ
  size : ℕ
  ok : α → Store → Prop
  stable : ∀ a s t, ok a s → Same size s t → ok a t

variable {α β : Type} {C : Context α} {D : Context β}

structure Ext (C : Context α) (D : Context β) (g : β → α) : Prop where
  tape : ∀ b, D.tape b = C.tape (g b)
  size : C.size ≤ D.size
  ok : ∀ b s, D.ok b s → C.ok (g b) s

def R (C : Context α) (f : α → ℝ) : Prop :=
  ∀ k ≥ C.size, ∃ c : Cmd, ∀ a s, C.ok a s →
    ∃ t, Eval (C.tape a) c s t ∧ Same k s t ∧ t.regs k = f a

def N (C : Context α) (f : α → ℕ) : Prop := R C (fun a => (f a : ℝ))

open scoped Classical in
def Dec (C : Context α) (P : α → Prop) : Prop := R C (fun a => if P a then 1 else 0)

variable {f g : α → ℝ} {m n : α → ℕ} {P Q : α → Prop}

theorem R.congr (h : R C f) (he : ∀ a, f a = g a) : R C g := funext he ▸ h

theorem R.lift {u : β → α} (h : R C f) (e : Ext C D u) : R D (fun b => f (u b)) := by
  intro k hk
  obtain ⟨c, hc⟩ := h k (e.size.trans hk)
  refine ⟨c, ?_⟩
  intro b s hs
  rw [e.tape b]
  exact hc _ s (e.ok b s hs)

theorem R.lit (C : Context α) (q : ℚ) : R C (fun _ => (q : ℝ)) := by
  intro k _
  exact ⟨.one (.lit k q), fun _ s _ =>
    ⟨_, Eval.one trivial, s.w_same k q, s.w_self k q⟩⟩

theorem R.zero (C : Context α) : R C (fun _ => 0) := by simpa using R.lit C 0
theorem R.one (C : Context α) : R C (fun _ => 1) := by simpa using R.lit C 1
theorem N.const (C : Context α) (n : ℕ) : N C (fun _ => n) := by
  unfold N
  simpa using R.lit C n

theorem R.reg (C : Context α) (i : ℕ) (hi : i < C.size)
    (h : ∀ a s, C.ok a s → s.regs i = f a) : R C f := by
  intro k hk
  refine ⟨.seq (.one (.lit k 0)) (.one (.plus k k i)), ?_⟩
  intro a s hs
  refine ⟨_, .seq (.one trivial) (.one trivial), ?_, ?_⟩
  · exact (s.w_same k _).trans (Store.w_same _ _ _) le_rfl
  · simp [Atom.act, show i ≠ k by omega, h a s hs]

theorem R.binary (hf : R C f) (hg : R C g) (op : ℝ → ℝ → ℝ)
    (inst : ℕ → Atom)
    (act : ∀ k s x, (inst k).act x s = s.w k (op (s.regs k) (s.regs (k+1))))
    (safe : ∀ k s a, s.regs k = f a → s.regs (k+1) = g a → (inst k).safe s) :
    R C (fun a => op (f a) (g a)) := by
  intro k hk
  obtain ⟨u, hu⟩ := hf k hk
  obtain ⟨v, hv⟩ := hg (k+1) (by omega)
  refine ⟨.seq u (.seq v (.one (inst k))), ?_⟩
  intro a s hs
  obtain ⟨t, ht, hst, he⟩ := hu a s hs
  obtain ⟨r, hr, htr, hg'⟩ := hv a t (C.stable a s t hs (hst.mono hk))
  have hf' := (htr k (by omega)).trans he
  refine ⟨_, .seq ht (.seq hr (.one (safe k r a hf' hg'))), ?_, ?_⟩
  · rw [act]
    exact (hst.trans htr (by omega)).trans (r.w_same _ _) le_rfl
  · rw [act, Store.w_self, hf', hg']

theorem R.add (hf : R C f) (hg : R C g) : R C (fun a => f a + g a) :=
  hf.binary hg (· + ·) (fun k => .plus k k (k+1)) (by intros; rfl) (by intros; trivial)

theorem R.sub (hf : R C f) (hg : R C g) : R C (fun a => f a - g a) :=
  hf.binary hg (· - ·) (fun k => .minus k k (k+1)) (by intros; rfl) (by intros; trivial)

theorem R.mul (hf : R C f) (hg : R C g) : R C (fun a => f a * g a) :=
  hf.binary hg (· * ·) (fun k => .times k k (k+1)) (by intros; rfl) (by intros; trivial)

theorem R.div (hf : R C f) (hg : R C g) (h : ∀ a, g a ≠ 0) : R C (fun a => f a / g a) :=
  hf.binary hg (· / ·) (fun k => .div k k (k+1)) (by intros; rfl)
    (fun _ _ a _ he => show _ ≠ 0 from he.symm ▸ h a)

theorem R.lt (hf : R C f) (hg : R C g) : Dec C (fun a => f a < g a) := by
  intro k hk
  obtain ⟨u, hu⟩ := hf (k+1) (by omega)
  obtain ⟨v, hv⟩ := hg (k+2) (by omega)
  let body := Cmd.seq (.one (.lit k 1))
    (.seq (.one (.lit (k+1) 0)) (.one (.plus (k+1) (k+1) (k+2))))
  refine ⟨.seq u (.seq v (.seq (.one (.lit k 0)) (.loop (k+1) (k+2) body))), ?_⟩
  intro a s hs
  obtain ⟨t, ht, hst, he⟩ := hu a s hs
  obtain ⟨r, hr, htr, hg'⟩ := hv a t (C.stable a s t hs (hst.mono (by omega)))
  let z := r.w k 0
  have hsz : Same k s z :=
    ((hst.trans htr (by omega)).mono (by omega)).trans (r.w_same k _) le_rfl
  have hz : Eval (C.tape a) (.one (.lit k 0)) r z := by
    simpa [Atom.act, z] using (Eval.one (x := C.tape a) (a := .lit k 0) (s := r) trivial)
  have h1 : z.regs (k+1) = f a := by simp [z, htr (k+1) (by omega), he]
  have h2 : z.regs (k+2) = g a := by simp [z, hg']
  by_cases h : f a < g a
  · refine ⟨_, .seq ht (.seq hr (.seq hz (.step (by rw [h1,h2]; exact h)
      (.seq (.one trivial) (.seq (.one trivial) (.one trivial))) (.stop ?_)))), ?_, ?_⟩
    · simp [Atom.act]
    · intro i hi
      simp [Atom.act, show i ≠ k by omega, show i ≠ k+1 by omega, hsz i hi]
    · simp [Atom.act, h]
  · refine ⟨_, .seq ht (.seq hr (.seq hz (.stop (by rw [h1,h2]; exact le_of_not_gt h)))),
      hsz, ?_⟩
    simp [z, h]

end
end ryo.Test.Machine
end Unit22

section Unit23
-- ryo.MarkovIteration
/-! Parametric bounded iteration with one real accumulator. -/

namespace ryo.Test.Machine
noncomputable section

variable {α β γ : Type} {C : Context α} {D : Context β} {E : Context γ}
variable {f : α → ℝ} {n : α → ℕ}

theorem Ext.comp {u : β → α} {v : γ → β} (e : Ext C D u) (g : Ext D E v) :
    Ext C E (fun c => u (v c)) :=
  ⟨fun c => (g.tape c).trans (e.tape _), e.size.trans g.size,
    fun c s h => e.ok _ _ (g.ok c s h)⟩

theorem N.lift {u : β → α} (h : N C n) (e : Ext C D u) : N D (fun b => n (u b)) :=
  R.lift (f := fun a => (n a : ℝ)) h e

theorem N.real (h : N C n) : R C (fun a => (n a : ℝ)) := h

theorem R.iter (hn : N C n) (hf : R C f)
    (F : ∀ a, Fin (n a) → ℝ → ℝ)
    (hF : ∀ {β : Type} (D : Context β) (g : β → α) (j : ∀ b, Fin (n (g b))) (y : β → ℝ),
      Ext C D g → N D (fun b => (j b).val) → R D y → R D (fun b => F (g b) (j b) (y b)))
    (v : α → ℕ → ℝ) (h0 : ∀ a, v a 0 = f a)
    (hs : ∀ a (i : Fin (n a)), v a (i.val + 1) = F a i (v a i.val)) :
    R C (fun a => v a (n a)) := by
  intro k hk
  obtain ⟨init, hi⟩ := hf k hk
  obtain ⟨bound, hb⟩ := hn (k+2) (by omega)
  let β := Σ a, Fin (n a)
  let D : Context β := {
    tape := fun b => C.tape b.1
    size := k+4
    ok := fun b s => C.ok b.1 s ∧ s.regs (k+1) = b.2.val ∧ s.regs k = v b.1 b.2.val
    stable := by
      rintro b s t ⟨ho,hj,hy⟩ h
      exact ⟨C.stable _ _ _ ho (h.mono (by omega)), (h _ (by omega)).trans hj,
        (h _ (by omega)).trans hy⟩ }
  have e : Ext C D Sigma.fst := ⟨fun _ => rfl, by change _ ≤ k+4; omega, fun _ _ h => h.1⟩
  have hj : N D (fun b => b.2.val) := R.reg D (k+1) (by change _ < k+4; omega)
    (fun _ _ h => h.2.1)
  have hy : R D (fun b => v b.1 b.2.val) := R.reg D k (by change _ < k+4; omega)
    (fun _ _ h => h.2.2)
  obtain ⟨step, hstep⟩ := hF D Sigma.fst Sigma.snd _ e hj hy (k+4) le_rfl
  let body := Cmd.seq step (.seq (.one (.lit k 0))
    (.seq (.one (.plus k k (k+4))) (.one (.plus (k+1) (k+1) (k+3)))))
  let loop := Cmd.loop (k+1) (k+2) body
  refine ⟨.seq init (.seq bound (.seq (.one (.lit (k+1) 0)) (.seq (.one (.lit (k+3) 1)) loop))), ?_⟩
  intro a s ho
  have aux (j : ℕ) (hj' : j ≤ n a) (t : Store) (hst : Same k s t)
      (ha : t.regs k = v a j) (hc : t.regs (k+1) = j)
      (hd : t.regs (k+2) = n a) (hu : t.regs (k+3) = 1) :
      ∃ r, Eval (C.tape a) loop t r ∧ Same k s r ∧ r.regs k = v a (n a) := by
    induction hj' using Nat.decreasingInduction generalizing t with
    | self => exact ⟨t, .stop (by rw [hd,hc]), hst, ha⟩
    | of_succ j hj' ih =>
      let i : Fin (n a) := ⟨j,hj'⟩
      obtain ⟨r, hr, htr, he⟩ := hstep ⟨a,i⟩ t
        ⟨C.stable _ _ _ ho (hst.mono hk), hc, ha⟩
      change r.regs (k+4) = F a i (v a j) at he
      rw [← hs a i] at he
      have e1 := (htr (k+1) (by omega)).trans hc
      have e2 := (htr (k+2) (by omega)).trans hd
      have e3 := (htr (k+3) (by omega)).trans hu
      let z := ((r.w k 0).w k (r.regs (k+4))).w (k+1) (r.regs (k+1) + r.regs (k+3))
      have hz : Eval (C.tape a) body t z := by
        have hh : Eval (C.tape a) step t r := hr
        unfold body
        refine .seq hh (.seq (.one trivial) (.seq (.one trivial) ?_))
        simpa [Atom.act, z] using
          (Eval.one (a := .plus (k+1) (k+1) (k+3)) (x := C.tape a)
            (s := (r.w k 0).w k (r.regs (k+4))) trivial)
      have hsz : Same k s z := by
        intro l hl
        simp [z, show l ≠ k by omega, show l ≠ k+1 by omega, htr l (by omega), hst l hl]
      obtain ⟨u, heval, hu', hv⟩ := ih z hsz (by simpa [z] using he)
        (by simp [z,e1,e3]) (by simp [z,e2]) (by simp [z,e3])
      exact ⟨u, .step (by rw [hc,hd]; exact_mod_cast hj') hz heval, hu', hv⟩
  obtain ⟨t, ht, hst, he⟩ := hi a s ho
  obtain ⟨r, hr, htr, hn'⟩ := hb a t (C.stable _ _ _ ho (hst.mono hk))
  have hsr := hst.trans htr (by omega)
  let z := (r.w (k+1) (0 : ℚ)).w (k+3) (1 : ℚ)
  have hsz : Same k s z := by
    intro l hl
    simp [z, show l ≠ k+1 by omega, show l ≠ k+3 by omega, hsr l hl]
  obtain ⟨u,hu,hsu,hf'⟩ := aux 0 (Nat.zero_le _) z hsz
    (by simp [z,h0,htr k (by omega),he]) (by simp [z]) (by simp [z,hn']) (by simp [z])
  exact ⟨u,.seq ht (.seq hr (.seq (.one trivial) (.seq (.one trivial) hu))), hsu,hf'⟩

end
end ryo.Test.Machine
end Unit23

section Unit24
-- ryo.MarkovFiniteOps
/-! Closure under bounded sums, products and simultaneous finite checks. -/

namespace ryo.Test.Machine
noncomputable section
open scoped Classical
variable {α β : Type} {C : Context α} {D : Context β}
variable {f g : α → ℝ} {n m : α → ℕ} {P Q : α → Prop}

theorem N.congr (h : N C n) (he : ∀ a, n a = m a) : N C m := funext he ▸ h
theorem N.add (h : N C n) (g : N C m) : N C (fun a => n a + m a) :=
  (h.real.add g.real).congr fun a => by simp

theorem N.mul (h : N C n) (g : N C m) : N C (fun a => n a * m a) :=
  (h.real.mul g.real).congr fun a => by simp

theorem Dec.real (h : Dec C P) : R C (fun a => if P a then 1 else 0) := h

theorem Dec.congr (h : Dec C P) (he : ∀ a, P a ↔ Q a) : Dec C Q :=
  (show P = Q from funext fun a => propext (he a)) ▸ h

theorem Dec.lift {u : β → α} (h : Dec C P) (e : Ext C D u) : Dec D (fun b => P (u b)) :=
  h.real.lift e

theorem Dec.not (h : Dec C P) : Dec C (fun a => ¬P a) :=
  ((R.one C).sub h.real).congr fun a => by by_cases hp : P a <;> simp [hp]

theorem Dec.and (h : Dec C P) (g : Dec C Q) : Dec C (fun a => P a ∧ Q a) :=
  (h.real.mul g.real).congr fun a => by by_cases hp : P a <;> simp [hp]

theorem Dec.imp (h : Dec C P) (g : Dec C Q) : Dec C (fun a => P a → Q a) :=
  (h.and g.not).not.congr fun _ => by tauto

theorem R.le (h : R C f) (g' : R C g) : Dec C (fun a => f a ≤ g a) :=
  (g'.lt h).not.congr fun _ => not_lt

theorem R.eq (h : R C f) (g' : R C g) : Dec C (fun a => f a = g a) :=
  ((h.le g').and (g'.le h)).congr fun _ => le_antisymm_iff.symm

theorem Dec.ite (h : Dec C P) (hf : R C f) (hg : R C g) :
    R C (fun a => if P a then f a else g a) :=
  ((h.real.mul hf).add (h.not.real.mul hg)).congr fun a => by
    by_cases hp : P a <;> simp [hp]

theorem R.sum (hn : N C n) (F : ∀ a, Fin (n a) → ℝ)
    (hF : ∀ {β : Type} (D : Context β) (g : β → α) (j : ∀ b, Fin (n (g b))),
      Ext C D g → N D (fun b => (j b).val) → R D (fun b => F (g b) (j b))) :
    R C (fun a => ∑ j, F a j) := by
  let f := fun a (i : ℕ) => if h : i < n a then F a ⟨i,h⟩ else 0
  have hh := R.iter hn (R.zero C) (fun a i x => x + F a i)
    (fun D g j _ e hj hy => hy.add (hF D g j e hj))
    (fun a t => ∑ i ∈ Finset.range t, f a i)
    (by simp) (by intro a i; simp [Finset.sum_range_succ,f])
  apply hh.congr
  intro a
  rw [← Fin.sum_univ_eq_sum_range]
  simp [f]

theorem R.prod (hn : N C n) (F : ∀ a, Fin (n a) → ℝ)
    (hF : ∀ {β : Type} (D : Context β) (g : β → α) (j : ∀ b, Fin (n (g b))),
      Ext C D g → N D (fun b => (j b).val) → R D (fun b => F (g b) (j b))) :
    R C (fun a => ∏ j, F a j) := by
  let f := fun a (i : ℕ) => if h : i < n a then F a ⟨i,h⟩ else 1
  have hh := R.iter hn (R.one C) (fun a i x => x * F a i)
    (fun D g j _ e hj hy => hy.mul (hF D g j e hj))
    (fun a t => ∏ i ∈ Finset.range t, f a i)
    (by simp) (by intro a i; simp [Finset.prod_range_succ,f])
  apply hh.congr
  intro a
  rw [← Fin.prod_univ_eq_prod_range]
  simp [f]

theorem R.pow (h : R C f) (hn : N C n) : R C (fun a => f a ^ n a) :=
  (R.prod hn (fun a _ => f a) (fun _ _ _ e _ => h.lift e)).congr fun _ => by simp

theorem N.pow (h : N C m) (hn : N C n) : N C (fun a => m a ^ n a) :=
  (h.real.pow hn).congr fun _ => by simp

theorem Dec.all (hn : N C n) (F : ∀ a, Fin (n a) → Prop)
    (hF : ∀ {β : Type} (D : Context β) (g : β → α) (j : ∀ b, Fin (n (g b))),
      Ext C D g → N D (fun b => (j b).val) → Dec D (fun b => F (g b) (j b))) :
    Dec C (fun a => ∀ j, F a j) := by
  have h := R.prod hn (fun a j => if F a j then 1 else 0)
    (fun D g j e hj => (hF D g j e hj).real)
  apply h.congr
  intro a
  by_cases hp : ∀ j, F a j
  · simp [hp]
  · rw [if_neg hp]
    push Not at hp
    obtain ⟨i, hi⟩ := hp
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])

end
end ryo.Test.Machine
end Unit24

section Unit25
-- ryo.MarkovInput
/-! Convert nonnegative real indices to integer addresses by counting.
The same loop gives natural ceilings, useful for the observation horizon. -/

namespace ryo.Test.Machine
noncomputable section

variable {α : Type} {C : Context α} {f : α → ℝ} {m n : α → ℕ}

theorem R.count (h : R C f) (k : ℕ) (hk : C.size ≤ k) :
    ∃ c : Cmd, ∀ a s, C.ok a s → ∃ t, Eval (C.tape a) c s t ∧
      Same k s t ∧ t.regs k = (⌈f a⌉₊ : ℝ) ∧ t.ints 0 = ⌈f a⌉₊ := by
  obtain ⟨u,hu⟩ := h (k+1) (by omega)
  let body := Cmd.seq (.one (.iadd 0 0 1)) (.one (.real k 0))
  let loop := Cmd.loop k (k+1) body
  refine ⟨.seq u (.seq (.one (.intLit 0 0))
    (.seq (.one (.intLit 1 1)) (.seq (.one (.real k 0)) loop))), ?_⟩
  intro a s hs
  have aux (j : ℕ) (hj : j ≤ ⌈f a⌉₊) (t : Store) (hst : Same k s t)
      (hr : t.regs k = j) (hf : t.regs (k+1) = f a) (hi : t.ints 0 = j)
      (ho : t.ints 1 = 1) :
      ∃ r, Eval (C.tape a) loop t r ∧ Same k s r ∧
        r.regs k = (⌈f a⌉₊ : ℝ) ∧ r.ints 0 = ⌈f a⌉₊ := by
    induction hj using Nat.decreasingInduction generalizing t with
    | self => exact ⟨t, .stop (by rw [hf,hr]; exact Nat.le_ceil _), hst, hr, hi⟩
    | of_succ j hj ih =>
      let z := (t.iw 0 (j+1)).w k (↑(j+1 : ℕ))
      have hz : Eval (C.tape a) body t z := by
        simpa [Atom.act, Store.iw, hi, ho, z, body] using
          (Eval.seq (Eval.one (a := .iadd 0 0 1) (s := t) (x := C.tape a) trivial)
            (Eval.one (a := .real k 0) trivial))
      have hsz : Same k s z := by
        intro l hl
        simp [z, show l ≠ k by omega, Store.iw, hst l hl]
      obtain ⟨r, he, hsr, heq, hri⟩ := ih z hsz (by simp [z])
        (by simp [z,Store.iw,hf]) (by simp [z,Store.w,Store.iw]) (by simp [z,Store.w,Store.iw,ho])
      exact ⟨r, .step (by rw [hr,hf]; exact Nat.lt_ceil.mp hj) hz he, hsr, heq, hri⟩
  obtain ⟨t,ht,hst,hf⟩ := hu _ _ hs
  let z := ((t.iw 0 0).iw 1 1).w k 0
  have hsz : Same k s z := by
    intro l hl
    simp [z, show l ≠ k by omega, Store.iw, hst l (by omega)]
  obtain ⟨r,hr,hsr,he,hi⟩ := aux 0 (Nat.zero_le _) z hsz (by simp [z])
    (by simp [z,Store.iw,hf]) (by simp [z,Store.w,Store.iw]) (by simp [z,Store.w,Store.iw])
  refine ⟨r, .seq ht (.seq (.one trivial) (.seq (.one trivial) (.seq (.one trivial) ?_))), hsr,he,hi⟩
  simpa [z, Atom.act, Store.iw] using hr

theorem R.ceil (h : R C f) : N C (fun a => ⌈f a⌉₊) := by
  intro k hk
  obtain ⟨c,hc⟩ := h.count k hk
  refine ⟨c, ?_⟩
  intro a s hs
  obtain ⟨t,ht,hst,he,_⟩ := hc a s hs
  exact ⟨t,ht,hst,he⟩

theorem N.read (h : N C n) : R C (fun a => (C.tape a)[n a]?.getD 0) := by
  intro k hk
  obtain ⟨c,hc⟩ := h.real.count k hk
  refine ⟨.seq c (.one (.read k 0)), ?_⟩
  intro a s hs
  obtain ⟨t,ht,hst,_,hi⟩ := hc a s hs
  refine ⟨_,.seq ht (.one trivial), hst.trans (t.w_same k _) le_rfl, ?_⟩
  simp [Atom.act,hi]

theorem N.div (hm : N C m) (hn : N C n) (hp : ∀ a, 0 < n a) :
    N C (fun a => m a / n a) := by
  have h := ((hm.real.add (R.one C)).div hn.real (fun a => by exact_mod_cast (hp a).ne')).ceil
  apply (h.real.sub (R.one C)).congr
  intro a
  have p : (0 : ℝ) < n a := by exact_mod_cast hp a
  have he : ⌈((m a : ℝ) + 1) / n a⌉₊ = m a / n a + 1 := by
    apply le_antisymm
    · rw [Nat.ceil_le, div_le_iff₀ p]
      exact_mod_cast Nat.lt_mul_div_succ (m a) (hp a) |>.trans_le (le_of_eq (Nat.mul_comm _ _))
    · rw [Nat.succ_le_iff, Nat.lt_ceil, lt_div_iff₀ p]
      exact_mod_cast Nat.lt_succ_of_le (Nat.div_mul_le_self (m a) (n a))
  rw [he, Nat.cast_add, Nat.cast_one, add_sub_cancel_right]

theorem N.mod (hm : N C m) (hn : N C n) (hp : ∀ a, 0 < n a) :
    N C (fun a => m a % n a) := by
  apply (hm.real.sub (hn.mul (hm.div hn hp)).real).congr
  intro a
  rw [sub_eq_iff_eq_add]
  exact_mod_cast (Nat.mod_add_div (m a) (n a)).symm

end
end ryo.Test.Machine
end Unit25

section Unit26
-- ryo.Geometric
/-! A truncated geometric test. Stop with probability 1/(100d) before
each transition. On reaching 800d transitions, accept automatically.
The cutoff and the first d horizons are charged explicitly. -/

open TCS500.Full.D
open scoped BigOperators Classical

namespace ryo.Test.Geo
noncomputable section

variable {n m d : ℕ} {P Q : Chain n}

def p (d : ℕ) : ℝ := 1 / (100 * (d : ℝ))
def q (d : ℕ) : ℝ := 1 - p d
def w (d i : ℕ) := q d ^ i * p d

theorem p_bounds (hd : 0 < d) : 0 ≤ p d ∧ p d ≤ 1 := by
  have h : (1:ℝ) ≤ d := by exact_mod_cast hd
  unfold p
  exact ⟨div_nonneg (by norm_num) (by linarith), (div_le_iff₀ (by linarith : 0 < 100 * (d:ℝ))).mpr (by linarith)⟩

theorem q_nonneg (hd : 0 < d) : 0 ≤ q d := sub_nonneg.mpr (p_bounds hd).2

theorem w_nonneg (hd : 0 < d) (i : ℕ) : 0 ≤ w d i :=
  mul_nonneg (pow_nonneg (q_nonneg hd) i) (p_bounds hd).1

theorem total (d t : ℕ) : q d ^ t + ∑ i : Fin t, w d i.val = 1 := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Fin.sum_univ_castSucc, pow_succ]
    simp only [Fin.val_castSucc, Fin.val_last]
    unfold w q at *
    linarith only [ih]

theorem tail (hd : 0 < d) : q d ^ (800*d) ≤ 1/9 := by
  have hp := (p_bounds hd).1
  have hq := q_nonneg hd
  have bound (t : ℕ) : q d ^ t * (1 + (t:ℝ) * p d) ≤ 1 := by
    induction t with
    | zero => simp
    | succ t ih =>
      rw [pow_succ, Nat.cast_succ, mul_assoc]
      apply le_trans _ ih
      apply mul_le_mul_of_nonneg_left _ (pow_nonneg hq t)
      unfold q
      nlinarith only [mul_nonneg (add_nonneg (Nat.cast_nonneg (α := ℝ) t)
        (by norm_num : (0:ℝ) ≤ 1)) (sq_nonneg (p d))]
  have pos : (0:ℝ) < d := by exact_mod_cast hd
  have h : ((800*d : ℕ) : ℝ) * p d = 8 := by
    rw [p, ← mul_div_assoc, div_eq_iff (ne_of_gt (by linarith : (0:ℝ) < 100*d))]
    push_cast
    ring
  specialize bound (800*d)
  rw [h] at bound
  linarith only [bound]

theorem early (hd : 0 < d) :
    ∑ i : Fin (800*d), (if i.val < d then w d i.val else 0) ≤ 1/100 := by
  let S := Finset.univ.filter fun i : Fin (800*d) => i.val < d
  have card : S.card ≤ d := by
    apply le_trans _ (Finset.card_range d).le
    exact Finset.card_le_card_of_injOn Fin.val
      (fun _ hi => Finset.mem_range.mpr (Finset.mem_filter.mp hi).2)
      (fun _ _ _ _ he => Fin.ext he)
  rw [← Finset.sum_filter]
  apply le_trans (b := ∑ _i ∈ S, p d)
  · apply Finset.sum_le_sum
    intro i _
    exact mul_le_of_le_one_left (p_bounds hd).1
      (pow_le_one₀ (q_nonneg hd) (sub_le_self _ (p_bounds hd).1))
  rw [Finset.sum_const, nsmul_eq_mul]
  apply le_trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr card) (p_bounds hd).1)
  have pos : (0:ℝ) < d := by exact_mod_cast hd
  rw [p, ← mul_div_assoc, div_le_iff₀ (by linarith : (0:ℝ) < 100*d)]
  linarith

structure Rule (n d : ℕ) where
  score : ∀ t : ℕ, (Fin t → Fin n) → ℝ
  valid : ∀ t v, 0 ≤ score t v ∧ score t v ≤ 1

namespace Rule

variable (a : Rule n d)

def schedule (hd : 0 < d) (hm : 800*d ≤ m) : Schedule n m where
  k := 800*d + 1
  w := Fin.cons (α := fun _ : Fin (800*d+1) => ℝ) (q d ^ (800*d))
    (fun i => w d i.val)
  pos := by
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · exact pow_nonneg (q_nonneg hd) _
    · simpa only [Fin.cons_succ] using w_nonneg hd j.val
  total := by
    rw [Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ]
    exact total _ _
  len := fun i => i.val - 1
  fits := by intro i; omega
  score := fun i v => if i.val = 0 then 1 else a.score (i.val - 1) v
  valid := by
    intro i v
    split
    · norm_num
    · exact a.valid _ v

theorem expectation (hd : 0 < d) (hm : 800*d ≤ m) (hP : symmetricChain P) (s : Fin n) :
    mean P s (a.schedule hd hm).mix =
      q d ^ (800*d) + ∑ i : Fin (800*d), w d i.val * mean P s (a.score i.val) := by
  rw [Schedule.mean_mix _ hP]
  unfold schedule
  dsimp only
  rw [Fin.sum_univ_succ]
  have one : mean P s (fun _ : Fin 0 → Fin n => (1:ℝ)) = 1 := by
    simp only [mean, mul_one, sum_pathMass hP]
  simp only [Fin.cons_zero, Fin.cons_succ, Fin.val_zero, Fin.val_succ,
    Nat.succ_ne_zero, if_true, if_false, one, mul_one]
  rfl

def exceptional (P Q : Chain n) (s : Fin n) (K : ℝ) (t : ℕ) :=
  mean P s (fun v : Fin t → Fin n =>
    if K ^ 2 * pathMass Q s v < pathMass P s v then a.score t v else 0)

theorem alternative (hd : 0 < d) (hm : 800*d ≤ m) (hP : symmetricChain P)
    (hQ : symmetricChain Q) (s : Fin n) (K : ℝ) (hK : 0 ≤ K)
    (high : (∑ i : Fin (800*d), w d i.val * a.exceptional P Q s K i.val) ≤ 1/100)
    (late : ∀ t : ℕ, d ≤ t → t < 800*d →
      K * rowPower (fun i j => Real.sqrt (P i j * Q i j)) t s ≤ 1/100) :
    mean P s (a.schedule hd hm).mix ≤ 1/6 := by
  have hpt (i : Fin (800*d)) :
      w d i.val * mean P s (a.score i.val) ≤
      w d i.val * a.exceptional P Q s K i.val +
      w d i.val * (1/100) + (if i.val < d then w d i.val else 0) := by
    by_cases hi : i.val < d
    · rw [if_pos hi]
      have ex : 0 ≤ a.exceptional P Q s K i.val := by
        unfold exceptional mean
        apply Finset.sum_nonneg
        intro v _
        apply mul_nonneg (pathMass_nonneg hP s v)
        dsimp only
        split
        · exact (a.valid _ _).1
        · exact le_rfl
      have h : mean P s (a.score i.val) ≤ 1 := by
        unfold mean
        exact (Finset.sum_le_sum fun v _ =>
          mul_le_of_le_one_right (pathMass_nonneg hP s v) (a.valid i.val v).2).trans_eq
          (sum_pathMass hP _ s)
      exact (mul_le_of_le_one_right (w_nonneg hd _) h).trans
        (le_add_of_nonneg_left (add_nonneg (mul_nonneg (w_nonneg hd _) ex)
          (mul_nonneg (w_nonneg hd _) (by norm_num))))
    · rw [if_neg hi, add_zero, ← mul_add]
      exact mul_le_mul_of_nonneg_left
        ((likelihood_bound hP hQ s (a.score i.val) (fun v => (a.valid _ v).2) K hK).trans
          (add_le_add le_rfl (late _ (le_of_not_gt hi) i.isLt))) (w_nonneg hd _)
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hpt i)
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_mul] at hsum
  rw [a.expectation hd hm hP s]
  linarith only [hsum, high, early hd, tail hd, total d (800*d),
    pow_nonneg (q_nonneg hd) (800*d)]

theorem null_error (hd : 0 < d) (hm : 800*d ≤ m) (hQ : symmetricChain Q) (s : Fin n)
    (h : (∑ i : Fin (800*d), w d i.val * (1 - mean Q s (a.score i.val))) ≤ 1/100) :
    mean Q s (fun v => 1 - (a.schedule hd hm).mix v) ≤ 1/6 := by
  have he := a.expectation hd hm hQ s
  simp only [mul_sub, mul_one, Finset.sum_sub_distrib] at h
  have aux : mean Q s (fun v => 1 - (a.schedule hd hm).mix v) =
      1 - mean Q s (a.schedule hd hm).mix := by
    simp only [mean, mul_sub, mul_one, Finset.sum_sub_distrib, sum_pathMass hQ]
  rw [aux, he]
  linarith only [h, total d (800*d)]

end Rule

/-- K is used solely for the analysis. The evaluator receives no P or K.
The horizon parameter d and the scores are shared by all alternatives. -/
def GeometricTest : Prop :=
  ∃ (p : List Atlas500.B.ROp) (C : ℕ), Atlas500.B.ratProg p ∧
    ∀ n ≥ 2, ∀ ε : ℚ, 0 < ε → ε ≤ 1/4 → ∀ Q : Chain n, symmetricChain Q →
    ∀ s : Fin n, let m := ⌈(C*n : ℚ)/ε⌉₊
    ∃ (d : ℕ) (hd : 0 < d) (hm : 800*d ≤ m) (a : Rule n d) (K : ℝ), 0 ≤ K ∧
      ComputesVote p ε Q s (a.schedule hd hm).mix ∧
      (∑ i : Fin (800*d), w d i.val * (1 - mean Q s (a.score i.val))) ≤ 1/100 ∧
      ∀ P : Chain n, symmetricChain P → ε < discrepancy P Q →
        (∑ i : Fin (800*d), w d i.val * a.exceptional P Q s K i.val) ≤ 1/100 ∧
        ∀ t : ℕ, d ≤ t → t < 800*d →
          K * rowPower (fun i j => Real.sqrt (P i j * Q i j)) t s ≤ 1/100

theorem markovIdentity_of_geometric (h : GeometricTest) : markovIdentity := by
  apply markovIdentity_of_finiteVote
  obtain ⟨p, C, hr, h⟩ := h
  refine ⟨p, C, hr, ?_⟩
  intro n hn ε he he' Q hQ s
  obtain ⟨d, hd, hm, a, K, hK, prog, null, alt⟩ := h n hn ε he he' Q hQ s
  refine ⟨_, (a.schedule hd hm).mix_bounds, prog, a.null_error hd hm hQ s null, ?_⟩
  intro P hP hs
  exact a.alternative hd hm hP hQ s K hK (alt P hP hs).1 (alt P hP hs).2

end
end ryo.Test.Geo
end Unit26

section Unit27
-- ryo.MarkovBudget
/-! Explicit horizon and observation budget for a log-likelihood threshold Bn. -/

namespace ryo.Test.Geo
noncomputable section

def horizon (B n : ℕ) (ε : ℚ) : ℕ := ⌈((B : ℚ) + 101) * n / ε⌉₊
def budget (B : ℕ) := 800 * (B + 102)
def threshold (B n : ℕ) := Real.exp ((B : ℝ) * n / 2)

theorem threshold_sq (B n : ℕ) :
    threshold B n ^ 2 = Real.exp ((B : ℝ) * n) := by
  rw [threshold, sq, ← Real.exp_add, add_halves]

variable {n t : ℕ} {ε : ℚ}

theorem horizon_pos (B : ℕ) (hn : 2 ≤ n) (he : 0 < ε) :
    0 < horizon B n ε := by
  have : 0 < n := by omega
  exact Nat.ceil_pos.mpr (by positivity)

theorem horizon_fits (B : ℕ) (hn : 2 ≤ n) (he : 0 < ε) (he' : ε ≤ 1 / 4) :
    800 * horizon B n ε ≤ ⌈(budget B * n : ℚ) / ε⌉₊ := by
  have hlo : (2 : ℚ) ≤ n := by exact_mod_cast hn
  have h := Nat.ceil_lt_add_one (show (0 : ℚ) ≤ ((B : ℚ) + 101) * n / ε by positivity)
  change (horizon B n ε : ℚ) < _ at h
  have h' := (lt_div_iff₀ he).mp (sub_lt_iff_lt_add.mpr h)
  apply (Nat.cast_le (α := ℚ)).mp
  refine le_trans ?_ (Nat.le_ceil _)
  rw [le_div_iff₀ he, budget]
  push_cast
  linarith

theorem horizon_lower (B : ℕ) (he : 0 < ε) (ht : horizon B n ε ≤ t) :
    ((B : ℝ) + 101) * n ≤ (t : ℝ) * ε := by
  have h : ((B : ℚ) + 101) * n / ε ≤ t :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr ht)
  exact_mod_cast (div_le_iff₀ he).mp h

theorem late_numeric (B : ℕ) (hn : 2 ≤ n) (he : 0 < ε) (ht : horizon B n ε ≤ t) :
    threshold B n * (Real.exp ((t : ℝ) * (-(ε : ℝ))) * Real.sqrt n) ≤ 1/100 := by
  have hlo : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hroot : Real.sqrt n ≤ (n : ℝ) := by
    apply le_of_sq_le_sq _ (Nat.cast_nonneg _)
    rw [Real.sq_sqrt (Nat.cast_nonneg _)]
    nlinarith
  have hh : (B : ℝ) * n / 2 + t * (-(ε : ℝ)) ≤ -(101 * (n : ℝ)) := by
    linarith only [horizon_lower B he ht, show (0 : ℝ) ≤ B * (n : ℝ) by positivity]
  rw [threshold, ← mul_assoc, ← Real.exp_add]
  refine (mul_le_mul (Real.exp_le_exp.mpr hh) hroot (Real.sqrt_nonneg _) (Real.exp_pos _).le).trans ?_
  rw [Real.exp_neg, inv_mul_eq_div, div_le_div_iff₀ (Real.exp_pos _) (by norm_num)]
  linarith only [hlo, Real.add_one_le_exp (101 * n)]

end
end ryo.Test.Geo
end Unit27

section Unit28
-- ryo.MarkovLikelihood
/-! What remains of the geometric test after symmetric affinity decay.
The likelihood bound is required uniformly, including alternatives with
zero discrepancy. The machine has no access to the competing chain. -/

open TCS500.Full.D
namespace ryo.Test.Geo
noncomputable section

variable {n d m : ℕ} {ε : ℚ} {P Q : Chain n}

theorem late (B : ℕ) (hn : 2 ≤ n) (he : 0 < ε) (hP : symmetricChain P)
    (hQ : symmetricChain Q) (s : Fin n) (h : ε < discrepancy P Q)
    (t : ℕ) (ht : horizon B n ε ≤ t) :
    threshold B n * rowPower (fun i j => Real.sqrt (P i j * Q i j)) t s ≤ 1 / 100 :=
  (mul_le_mul_of_nonneg_left (affinity_decay hP hQ s h t)
    (Real.exp_pos _).le).trans (late_numeric B hn he ht)

def LikelihoodControl (a : Rule n d) (Q : Chain n) (s : Fin n) (B : ℕ) : Prop :=
  (∑ i : Fin (800*d), w d i.val * (1 - mean Q s (a.score i.val))) ≤ 1/100 ∧
  ∀ P : Chain n, symmetricChain P →
    (∑ i : Fin (800*d), w d i.val * a.exceptional P Q s (threshold B n) i.val) ≤ 1/100

def ImplementedLikelihoodTest : Prop :=
  ∃ (p : List Atlas500.B.ROp) (B : ℕ), Atlas500.B.ratProg p ∧
    ∀ n ≥ 2, ∀ ε : ℚ, 0 < ε → ε ≤ 1/4 → ∀ Q : Chain n, symmetricChain Q →
    ∀ s : Fin n, ∃ a : Rule n (horizon B n ε), LikelihoodControl a Q s B ∧
      ∀ (hd : 0 < horizon B n ε) (hm : 800 * horizon B n ε ≤ ⌈(budget B * n : ℚ)/ε⌉₊),
        ComputesVote p ε Q s (a.schedule hd hm).mix

theorem markovIdentity_of_implementedLikelihoodTest
    (h : ImplementedLikelihoodTest) : markovIdentity := by
  apply markovIdentity_of_geometric
  obtain ⟨p, B, hrat, h⟩ := h
  refine ⟨p, budget B, hrat, ?_⟩
  intro n hn ε he hs Q hQ s
  obtain ⟨a, ⟨hnull, hhigh⟩, hprog⟩ := h n hn ε he hs Q hQ s
  refine ⟨horizon B n ε, horizon_pos B hn he, horizon_fits B hn he hs, a,
    threshold B n, (Real.exp_pos _).le, hprog _ _, hnull, ?_⟩
  intro P hP hsep
  exact ⟨hhigh P hP, fun t ht _ => late B hn he hP hQ s hsep t ht⟩

end
end ryo.Test.Geo
end Unit28

section Unit29
-- ryo.MarkovCertificate
/-! A finite search problem. A certificate consists of one bit per prefix,
tested against every symmetric substochastic grid point. Its checks need
only sums, products, comparisons and rational constants. In particular the
machine never evaluates exp or reads an alternative from its input. -/

open TCS500.Full.D
open scoped Classical
namespace ryo.Test.Geo
noncomputable section

variable {n d B t : ℕ} {P Q R : Chain n}

/-- The scale used by the finite search, in place of the analytic threshold. -/
def cutoff (B n : ℕ) : ℝ := 2 ^ (B * n)

theorem cutoff_lower (B n : ℕ) : threshold B n ≤ cutoff B n := by
  have h : Real.exp (1 / 2) ≤ 2 := by
    have h := Real.add_one_le_exp (-(1/2))
    rw [Real.exp_neg, ← one_div, le_div_iff₀ (Real.exp_pos _)] at h
    linarith
  rw [threshold, show (B : ℝ) * n / 2 = ((B*n : ℕ) : ℝ) * (1 / 2) by push_cast; ring,
    Real.exp_nat_mul]
  exact pow_le_pow_left₀ (Real.exp_pos _).le h _

def large (B : ℕ) := 2*B + 1

theorem cutoff_upper (B : ℕ) (hn : 2 ≤ n) :
    2 * cutoff B n ^ 2 ≤ threshold (large B) n ^ 2 := by
  have h : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp 1]
  rw [threshold_sq, cutoff]
  refine (mul_le_mul h
    (pow_le_pow_left₀ (by positivity) (pow_le_pow_left₀ (by norm_num) h (B*n)) 2)
    (sq_nonneg _) (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_nat_mul, sq, ← Real.exp_add, ← Real.exp_add, Real.exp_le_exp, large]
  have h' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  push_cast
  linarith

def mesh (n d : ℕ) := 800000 * d * n

abbrev Table (n d : ℕ) := ∀ i : Fin (800*d), (Fin i.val → Fin n) → Bool

def tableRule (b : Table n d) : Rule n d where
  score t v := if h : t < 800*d then bit (b ⟨t,h⟩ v) else 0
  valid := by
    intro t v
    split
    · unfold bit
      split <;> norm_num
    · norm_num

def Certified (b : Table n d) (Q : Chain n) (s : Fin n) (B : ℕ) : Prop :=
  (∑ i : Fin (800*d), w d i.val * (1 - mean Q s ((tableRule b).score i.val))) ≤ 1/100 ∧
  ∀ c : Grid.Code n (mesh n d), Grid.LowerChain (Grid.matrix c) →
    (∑ i : Fin (800*d), w d i.val *
      (tableRule b).exceptional (Grid.matrix c) Q s (cutoff B n) i.val) ≤ 1/200

theorem transfer_point {p r q k l f : ℝ}
    (hr : 0 ≤ r) (hle : r ≤ p) (hq : 0 ≤ q) (hk : 2*k^2 ≤ l^2)
    (hf : 0 ≤ f) (hf' : f ≤ 1) :
    p * (if l^2*q < p then f else 0) ≤
      r * (if k^2*q < r then f else 0) + 2 * (p - r) := by
  split
  · rename_i hp
    split
    · nlinarith only [hle, mul_le_of_le_one_right (sub_nonneg.mpr hle) hf']
    · rename_i hr'
      linarith only [hr', hp, mul_le_mul_of_nonneg_right hk hq,
        mul_le_of_le_one_right (hr.trans hle) hf']
  · split
    · linarith only [hle, mul_nonneg hr hf]
    · linarith only [hle]

theorem transfer_mean (a : Rule n d) (s : Fin n) (hP : symmetricChain P)
    (hQ : symmetricChain Q) (hR : Grid.LowerChain R) (hle : ∀ i j, R i j ≤ P i j)
    (hn : 2 ≤ n) (B t : ℕ) :
    a.exceptional P Q s (threshold (large B) n) t ≤
      a.exceptional R Q s (cutoff B n) t +
        2 * (1 - ∑ v : Fin t → Fin n, pathMass R s v) := by
  unfold Rule.exceptional mean
  rw [← sum_pathMass hP t s, ← Finset.sum_sub_distrib, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro v _
  exact transfer_point (Grid.mass_nonneg hR s v) (Grid.mass_mono hR hle s v)
    (pathMass_nonneg hQ s v) (cutoff_upper B hn) (a.valid t v).1 (a.valid t v).2

theorem certificate_sound (b : Table n d) (s : Fin n) (hn : 2 ≤ n) (hd : 0 < d)
    (hQ : symmetricChain Q) (h : Certified b Q s B) :
    LikelihoodControl (tableRule b) Q s (large B) := by
  refine ⟨h.1, ?_⟩
  intro P hP
  have hn' : 0 < n := by omega
  have hm : 0 < mesh n d := by unfold mesh; positivity
  obtain ⟨c, hc, hle, hl⟩ := Grid.lower_grid hP _ hm
  have bound (i : Fin (800*d)) :
      (tableRule b).exceptional P Q s (threshold (large B) n) i.val ≤
        (tableRule b).exceptional (Grid.matrix c) Q s (cutoff B n) i.val + 1/500 := by
    refine (transfer_mean _ _ hP hQ hc hle hn B i.val).trans (add_le_add le_rfl ?_)
    have he := Grid.mass_loss hc (by positivity) hl s i.val
    have he' : (i.val : ℝ) * (n / (mesh n d : ℝ)) ≤ 1/1000 := by
      rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by norm_num), mesh]
      have hi : (i.val : ℝ) ≤ 800 * d := by exact_mod_cast i.isLt.le
      push_cast
      linarith only [mul_le_mul_of_nonneg_right hi (Nat.cast_nonneg (α := ℝ) n)]
    linarith only [he, he']
  have hh := Finset.sum_le_sum (s := Finset.univ)
    fun i _ => mul_le_mul_of_nonneg_left (bound i) (w_nonneg hd i.val)
  simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul] at hh
  linarith only [hh, h.2 c hc, total d (800*d), pow_nonneg (q_nonneg hd) (800*d)]

end
end ryo.Test.Geo
end Unit29

section Unit30
-- ryo.MarkovSearch
/-! Completeness of the grid search. A randomized test with error 1/400
gives a Boolean prefix table passing every finite check. The two remaining
obligations concern different objects. The statistical test need not be
computable and the program need not implement that test. -/

open TCS500.Full.D
namespace ryo.Test.Geo
noncomputable section

variable {n d B : ℕ} {P Q R : Chain n}

def roundTable (a : Rule n d) : Table n d := fun i v => vote (a.score i.val v)

theorem roundTable_apply (a : Rule n d) (i : Fin (800*d)) (v : Fin i.val → Fin n) :
    (tableRule (roundTable a)).score i.val v = bit (vote (a.score i.val v)) := by
  simp only [tableRule, dif_pos i.isLt, roundTable]

theorem round_null (a : Rule n d) (s : Fin n) (hQ : symmetricChain Q)
    (i : Fin (800*d)) :
    1 - mean Q s ((tableRule (roundTable a)).score i.val) ≤
      2 * (1 - mean Q s (a.score i.val)) := by
  unfold mean
  rw [← sum_pathMass hQ i.val s, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib,
    Finset.mul_sum]
  refine Finset.sum_le_sum ?_
  intro v _
  rw [roundTable_apply]
  linarith only [mul_le_mul_of_nonneg_left (vote_reject (a.valid i.val v).2)
    (pathMass_nonneg hQ s v)]

theorem round_high (a : Rule n d) (s : Fin n) (hQ : symmetricChain Q)
    (hR : Grid.LowerChain R) (hle : ∀ i j, R i j ≤ P i j)
    (B : ℕ) (i : Fin (800*d)) :
    (tableRule (roundTable a)).exceptional R Q s (cutoff B n) i.val ≤
      2 * a.exceptional P Q s (threshold B n) i.val := by
  unfold Rule.exceptional mean
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum ?_
  intro v _
  have hr := Grid.mass_nonneg hR s v
  have hm := Grid.mass_mono hR hle s v
  have hp := hr.trans hm
  dsimp only
  split
  · rename_i high
    have hc : threshold B n ^ 2 * pathMass Q s v < pathMass P s v :=
      lt_of_le_of_lt (mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (Real.exp_pos _).le (cutoff_lower B n) _) (pathMass_nonneg hQ s v))
        (high.trans_le hm)
    rw [if_pos hc, roundTable_apply]
    have hv := vote_accept (a.valid i.val v).1
    linarith only [mul_le_mul_of_nonneg_left hv hr,
      mul_le_mul_of_nonneg_right hm (a.valid i.val v).1]
  · rw [mul_zero]
    split
    · exact mul_nonneg (by norm_num) (mul_nonneg hp (a.valid i.val v).1)
    · simp

def StatisticalBound (a : Rule n d) (Q : Chain n) (s : Fin n) (B : ℕ) : Prop :=
  (∑ i : Fin (800*d), w d i.val * (1 - mean Q s (a.score i.val))) ≤ 1/400 ∧
  ∀ P : Chain n, symmetricChain P →
    (∑ i : Fin (800*d), w d i.val * a.exceptional P Q s (threshold B n) i.val) ≤ 1/400

theorem certificate_complete (a : Rule n d) (s : Fin n) (hd : 0 < d)
    (hQ : symmetricChain Q) (h : StatisticalBound a Q s B) :
    Certified (roundTable a) Q s B := by
  constructor
  · have hh := Finset.sum_le_sum (s := Finset.univ)
      fun i _ => mul_le_mul_of_nonneg_left (round_null a s hQ i) (w_nonneg hd i.val)
    simp only [mul_left_comm _ (2 : ℝ), ← Finset.mul_sum] at hh
    linarith only [hh, h.1]
  · intro c hc
    obtain ⟨P, hP, hle⟩ := Grid.complete hc
    have hh := Finset.sum_le_sum (s := Finset.univ)
      fun i _ => mul_le_mul_of_nonneg_left (round_high a s hQ hc hle B i) (w_nonneg hd i.val)
    simp only [mul_left_comm _ (2 : ℝ), ← Finset.mul_sum] at hh
    linarith only [hh, h.2 P hP]

/-- The statistical target isolated from any machine. -/
def StatisticalTest (B : ℕ) : Prop :=
  ∀ n ≥ 2, ∀ ε : ℚ, 0 < ε → ε ≤ 1/4 → ∀ Q : Chain n, symmetricChain Q →
    ∀ s : Fin n, ∃ a : Rule n (horizon (large B) n ε), StatisticalBound a Q s B

/-- The search program only needs to work when at least one table passes. -/
def SearchProgram (B : ℕ) : Prop :=
  ∃ p : List Atlas500.B.ROp, Atlas500.B.ratProg p ∧
    ∀ n ≥ 2, ∀ ε : ℚ, 0 < ε → ε ≤ 1/4 → ∀ Q : Chain n, symmetricChain Q →
    ∀ s : Fin n, let d := horizon (large B) n ε
    (∃ b : Table n d, Certified b Q s B) →
    ∃ b : Table n d, Certified b Q s B ∧
      ∀ (hd : 0 < d) (hm : 800 * d ≤ ⌈(budget (large B) * n : ℚ)/ε⌉₊),
        ComputesVote p ε Q s ((tableRule b).schedule hd hm).mix

theorem markovIdentity_of_search (stat : StatisticalTest B) (prog : SearchProgram B) :
    markovIdentity := by
  apply markovIdentity_of_implementedLikelihoodTest
  obtain ⟨p, hrat, hp⟩ := prog
  refine ⟨p, large B, hrat, ?_⟩
  intro n hn ε he hs Q hQ s
  obtain ⟨a, ha⟩ := stat n hn ε he hs Q hQ s
  have hd := horizon_pos (large B) hn he
  obtain ⟨b, hb, run⟩ := hp n hn ε he hs Q hQ s
    ⟨roundTable a, certificate_complete a s hd hQ ha⟩
  exact ⟨tableRule b, certificate_sound b s hn hd hQ hb, run⟩

end
end ryo.Test.Geo
end Unit30

section Unit31
-- ryo.MarkovCoding
/-! Explicit finite indices for prefix tables and grid points. -/

namespace ryo.Test.Machine
noncomputable section
open scoped Classical
open Geo
variable {α : Type} {C : Context α} {n m : α → ℕ}

theorem N.sum (hn : N C n) (F : ∀ a, Fin (n a) → ℕ)
    (hF : ∀ {β : Type} (D : Context β) (g : β → α) (j : ∀ b, Fin (n (g b))),
      Ext C D g → N D (fun b => (j b).val) → N D (fun b => F (g b) (j b))) :
    N C (fun a => ∑ j, F a j) :=
  (R.sum hn (fun a j => ↑(F a j)) (fun D g j e hj => (hF D g j e hj).real)).congr
    fun a => by simp

theorem N.lt (h : N C m) (g : N C n) : Dec C (fun a => m a < n a) :=
  (h.real.lt g.real).congr fun _ => Nat.cast_lt

theorem N.digit (_hn : N C n) (hm : N C m) (hp : ∀ a, 0 < m a)
    (x : ∀ a, Fin (m a ^ n a)) (i : ∀ a, Fin (n a))
    (hx : N C (fun a => (x a).val)) (hi : N C (fun a => (i a).val)) :
    N C (fun a => (finFunctionFinEquiv.symm (x a) (i a)).val) :=
  (hx.div (hm.pow hi) (fun a => pow_pos (hp a) _)).mod hm hp

theorem N.encode (hn : N C n) (hm : N C m) (f : ∀ a, Fin (n a) → Fin (m a))
    (hf : ∀ {β : Type} (D : Context β) (g : β → α) (j : ∀ b, Fin (n (g b))),
      Ext C D g → N D (fun b => (j b).val) → N D (fun b => (f (g b) (j b)).val)) :
    N C (fun a => (finFunctionFinEquiv (f a)).val) := by
  simp only [finFunctionFinEquiv_apply]
  exact N.sum hn _ (fun D g j e hj => (hf D g j e hj).mul ((hm.lift e).pow hj))

def First {n : ℕ} (P : Fin n → Prop) (i : Fin n) := P i ∧ ∀ j : Fin n, j.val < i.val → ¬ P j

theorem first_exists {n : ℕ} {P : Fin n → Prop} (h : ∃ i, P i) : ∃ i, First P i := by
  let s := Finset.univ.filter P
  have hs : s.Nonempty := by simpa [s,Finset.Nonempty] using h
  refine ⟨s.min' hs, (Finset.mem_filter.mp (s.min'_mem hs)).2, ?_⟩
  intro j hj hp
  exact not_lt_of_ge (s.min'_le _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hp⟩)) hj

theorem N.select (hn : N C n) (P : ∀ a, Fin (n a) → Prop)
    (hP : ∀ {β : Type} (D : Context β) (g : β → α) (j : ∀ b, Fin (n (g b))),
      Ext C D g → N D (fun b => (j b).val) → Dec D (fun b => P (g b) (j b)))
    (i : ∀ a, Fin (n a)) (hi : ∀ a, First (P a) (i a)) :
    N C (fun a => (i a).val) := by
  have hd : R C (fun a => ∑ j : Fin (n a), if First (P a) j then (j.val : ℝ) else 0) := by
    apply R.sum hn (fun a j => if First (P a) j then (j.val : ℝ) else 0)
    intro β D g j e hj
    have hf := Dec.all (hn.lift e) (fun b l => l.val < (j b).val → ¬ P (g b) l)
      (fun E u l r hl => (hl.lt (hj.lift r)).imp (hP E _ l (e.comp r) hl).not)
    exact ((hP D g j e hj).and hf).ite hj.real (R.zero D)
  apply hd.congr
  intro a
  rw [Fintype.sum_eq_single (i a), if_pos (hi a)]
  intro j hj
  apply if_neg
  intro h
  rcases lt_or_gt_of_ne (show j.val ≠ (i a).val from fun he => hj (Fin.ext he)) with hlt|hlt
  · exact (hi a).2 j hlt h.1
  · exact h.2 _ hlt (hi a).1

def width (n d : ℕ) := 800*d * n^(800*d)

def position {n d : ℕ} (hn : 0 < n) (i : Fin (800*d)) (v : Fin i.val → Fin n) :
    Fin (width n d) :=
  ⟨i.val * n^(800*d) + (finFunctionFinEquiv v).val, by
    have hv := (finFunctionFinEquiv v).isLt.trans_le (Nat.pow_le_pow_right hn i.isLt.le)
    exact (Nat.add_lt_add_left hv _).trans_le (by
      rw [← Nat.succ_mul]
      exact Nat.mul_le_mul_right _ i.isLt)⟩

def decode {n d : ℕ} (hn : 0 < n) (k : Fin (2 ^ width n d)) : Table n d :=
  fun i v => decide ((finFunctionFinEquiv.symm k (position hn i v)).val = 1)

theorem decode_surj {n d : ℕ} (hn : 0 < n) (b : Table n d) :
    ∃ k, decode hn k = b := by
  let S := Σ i : Fin (800*d), Fin i.val → Fin n
  let f : S → Fin (width n d) := fun z => position hn z.1 z.2
  have inj : Function.Injective f := by
    rintro ⟨i,v⟩ ⟨j,w⟩ he
    have eq := congrArg Fin.val he
    simp only [f, position] at eq
    have hv := (finFunctionFinEquiv v).isLt.trans_le (Nat.pow_le_pow_right hn i.isLt.le)
    have hw := (finFunctionFinEquiv w).isLt.trans_le (Nat.pow_le_pow_right hn j.isLt.le)
    have hij : i = j := by
      have aux (a b x y M : ℕ) (hx : x < M) (h : a*M+x = b*M+y) : b ≤ a := by
        by_contra! hlt
        have h' := Nat.mul_le_mul_right M hlt
        rw [Nat.succ_mul] at h'
        omega
      exact Fin.ext (le_antisymm (aux _ _ _ _ _ hw eq.symm) (aux _ _ _ _ _ hv eq))
    subst j
    have he' : v = w := finFunctionFinEquiv.injective (Fin.ext (Nat.add_left_cancel eq))
    subst w
    rfl
  let g : S → Fin 2 := fun z => if b z.1 z.2 then 1 else 0
  refine ⟨finFunctionFinEquiv (Function.extend f g (fun _ => 0)), ?_⟩
  funext i v
  unfold decode
  rw [Equiv.symm_apply_apply]
  change decide ((Function.extend f g (fun _ => 0) (f ⟨i,v⟩)).val = 1) = _
  rw [inj.extend_apply]
  cases hb : b i v <;> simp [g,hb]

def gridDecode {n M : ℕ} (k : Fin (((M+1)^n)^n)) : Grid.Code n M :=
  fun i => finFunctionFinEquiv.symm (finFunctionFinEquiv.symm k i)

theorem grid_surj {n M : ℕ} (c : Grid.Code n M) : ∃ k, gridDecode k = c := by
  refine ⟨finFunctionFinEquiv (fun i => finFunctionFinEquiv (c i)), ?_⟩
  funext i
  simp [gridDecode]

end
end ryo.Test.Machine
end Unit31

section Unit32
-- ryo.MarkovPathProgram
/-! Exact evaluation of path masses and sums over all paths. -/

open TCS500.Full.D
namespace ryo.Test.Machine
noncomputable section
open scoped Classical
open Geo
variable {α β : Type} {C : Context α} {D : Context β} {n t : α → ℕ}
    {v : ∀ a, Fin (t a) → Fin (n a)} {P : ∀ a, Chain (n a)}
    {s : ∀ a, Fin (n a)}

def Word (C : Context α) (v : ∀ a, Fin (t a) → Fin (n a)) : Prop :=
  ∀ ⦃β : Type⦄ (D : Context β) (g : β → α) (j : ∀ b, Fin (t (g b))),
    Ext C D g → N D (fun b => (j b).val) → N D (fun b => (v (g b) (j b)).val)

def Mat (C : Context α) (P : ∀ a, Chain (n a)) : Prop :=
  ∀ ⦃β : Type⦄ (D : Context β) (g : β → α) (i j : ∀ b, Fin (n (g b))),
    Ext C D g → N D (fun b => (i b).val) → N D (fun b => (j b).val) →
    R D (fun b => P (g b) (i b) (j b))

theorem Word.lift {u : β → α} (h : Word C v) (e : Ext C D u) :
    Word D (fun b => v (u b)) := fun _ E _ j r => h E _ j (e.comp r)

theorem Mat.lift {u : β → α} (h : Mat C P) (e : Ext C D u) :
    Mat D (fun b => P (u b)) := fun _ E _ i j r => h E _ i j (e.comp r)

theorem Word.get (h : Word C v) (i : ∀ a, Fin (t a)) (hi : N C (fun a => (i a).val)) :
    N C (fun a => (v a (i a)).val) :=
  h C id i ⟨fun _ => rfl, le_rfl,fun _ _ h => h⟩ hi

theorem Mat.get (h : Mat C P) (i j : ∀ a, Fin (n a)) (hi : N C (fun a => (i a).val))
    (hj : N C (fun a => (j a).val)) : R C (fun a => P a (i a) (j a)) :=
  h C id i j ⟨fun _ => rfl, le_rfl,fun _ _ h => h⟩ hi hj

theorem N.eq {m : α → ℕ} (h : N C n) (g : N C m) : Dec C (fun a => n a = m a) :=
  (h.real.eq g.real).congr fun _ => Nat.cast_inj

theorem Word.pred (h : Word C v) (ht : N C t) (hs : N C (fun a => (s a).val))
    (i : ∀ a, Fin (t a)) (hi : N C (fun a => (i a).val)) :
    N C (fun a => (((s a :: List.ofFn (v a)).getD (i a).val (s a))).val) := by
  have hp := R.sum ht (fun a j =>
      if (i a).val = j.val + 1 then ((v a j).val : ℝ) else 0)
    (fun D g j e hj => (((hi.lift e).eq (hj.add (N.const D 1))).ite (h D g j e hj).real (R.zero D)).congr (fun b => by congr 1))
  apply ((hi.eq (N.const C 0)).ite hs.real hp).congr
  intro a
  cases he : (i a).val with
  | zero => simp [he]
  | succ k =>
    have hk := (i a).isLt
    rw [he] at hk
    let j : Fin (t a) := ⟨k,by omega⟩
    rw [if_neg (by omega), Fintype.sum_eq_single j]
    · simp [he,j,List.getD_eq_getElem?_getD, show k < t a by omega]
    · intro l hl
      rw [if_neg (by intro he; exact hl (Fin.ext (Nat.succ.inj he).symm))]

theorem Mat.path (h : Mat C P) (ht : N C t) (hs : N C (fun a => (s a).val))
    (hv : Word C v) : R C (fun a => pathMass (P a) (s a) (v a)) := by
  unfold pathMass
  apply R.prod ht (fun a i => P a ((s a :: List.ofFn (v a)).getD i.val (s a)) (v a i))
  intro β D g i e hi
  exact h D g _ _ e ((hv.lift e).pred (ht.lift e) (hs.lift e) i hi) (hv D g i e hi)

theorem Mat.mean (h : Mat C P) (hn : N C n) (ht : N C t) (hs : N C (fun a => (s a).val))
    (F : ∀ a, (Fin (t a) → Fin (n a)) → ℝ)
    (hF : ∀ {β : Type} (D : Context β) (g : β → α) (v : ∀ b, Fin (t (g b)) → Fin (n (g b))),
      Ext C D g → Word D v → R D (fun b => F (g b) (v b))) :
    R C (fun a => Test.mean (P a) (s a) (F a)) := by
  have hx := R.sum (hn.pow ht) (fun a j =>
    pathMass (P a) (s a) (finFunctionFinEquiv.symm j) * F a (finFunctionFinEquiv.symm j))
  refine (hx ?_).congr ?_
  · intro β D g j e hj
    have hv : Word D (fun b => finFunctionFinEquiv.symm (j b)) := by
      intro γ E u l r hl
      exact N.digit (ht.lift (e.comp r)) (hn.lift (e.comp r))
        (fun c => Nat.zero_lt_of_lt (s (g (u c))).isLt) _ l (hj.lift r) hl
    exact ((h.lift e).path (ht.lift e) (hs.lift e) hv).mul (hF D g _ e hv)
  · intro a
    exact Equiv.sum_comp finFunctionFinEquiv.symm (fun v => pathMass (P a) (s a) v * F a v)

end
end ryo.Test.Machine
end Unit32

section Unit33
-- ryo.MarkovCheckProgram
/-! Programs evaluating the two certificate inequalities by exhaustive finite sums. -/

open TCS500.Full.D
namespace ryo.Test.Machine
noncomputable section
open scoped Classical
open Geo
variable {α β : Type} {C : Context α} {D : Context β} {n d M : α → ℕ}
    {Q P : ∀ a, Chain (n a)} {s : ∀ a, Fin (n a)}

theorem R.rat (C : Context α) (a b : ℕ) : R C (fun _ => (a : ℝ) / b) := by
  simpa using R.lit C ((a : ℚ)/b)

theorem N.mesh (hn : N C n) (hd : N C d) : N C (fun a => Geo.mesh (n a) (d a)) :=
  ((N.const C 800000).mul hd).mul hn

theorem N.length (hd : N C d) : N C (fun a => 800 * d a) := (N.const C 800).mul hd

theorem N.width (hn : N C n) (hd : N C d) : N C (fun a => width (n a) (d a)) :=
  hd.length.mul (hn.pow hd.length)

theorem N.weights (hd : N C d) (hpos : ∀ a, 0 < d a) {i : α → ℕ} (hi : N C i) :
    R C (fun a => w (d a) (i a)) := by
  have hp : R C (fun a => p (d a)) := by
    have h : R C (fun _ => (100 : ℝ)) := by simpa using R.lit C 100
    exact (R.one C).div (h.mul hd.real) (fun a => by have := hpos a; positivity)
  exact (((R.one C).sub hp).pow hi).mul hp

theorem Mat.grid (hn : N C n) (hm : N C M) (hpos : ∀ a, 0 < M a)
    (k : ∀ a, Fin (((M a+1)^n a)^n a)) (hk : N C (fun a => (k a).val)) :
    Mat C (fun a => Grid.matrix (gridDecode (k a))) := by
  intro β D g i j e hi hj
  have hb := (hm.lift e).add (N.const D 1)
  have hrow := N.digit (hn.lift e) (hb.pow (hn.lift e))
    (fun _ => pow_pos (Nat.succ_pos _) _) _ i (hk.lift e) hi
  have hcell := N.digit (hn.lift e) hb (fun _ => Nat.succ_pos _) _ j hrow hj
  exact hcell.real.div (hm.lift e).real (fun b => by exact_mod_cast (hpos (g b)).ne')

theorem Mat.lower (h : Mat C P) (hn : N C n) :
    Dec C (fun a => Grid.LowerChain (P a)) := by
  have ha := Dec.all hn (fun a i => ∀ j, 0 ≤ P a i j ∧ P a i j = P a j i) (by
    intro β D g i e hi
    apply Dec.all (hn.lift e) (fun b j => 0 ≤ P (g b) (i b) j ∧ P (g b) (i b) j = P (g b) j (i b))
    intro γ E u j r hj
    have h1 := h E _ _ _ (e.comp r) (hi.lift r) hj
    have h2 := h E _ _ _ (e.comp r) hj (hi.lift r)
    exact ((R.zero E).le h1).and (h1.eq h2))
  have hb := Dec.all hn (fun a i => ∑ j, P a i j ≤ 1) (by
    intro β D g i e hi
    exact (R.sum (hn.lift e) (fun b j => P (g b) (i b) j)
      (fun E _ j r hj => h E _ _ j (e.comp r) (hi.lift r) hj)).le (R.one D))
  exact ha.and hb

theorem score (hn : N C n) (hd : N C d) (hpos : ∀ a, 0 < n a)
    (k : ∀ a, Fin (2 ^ width (n a) (d a))) (hk : N C (fun a => (k a).val))
    (i : ∀ a, Fin (800 * d a)) (hi : N C (fun a => (i a).val))
    (v : ∀ a, Fin (i a).val → Fin (n a)) (hv : Word C v) :
    R C (fun a => (tableRule (decode (hpos a) (k a))).score (i a).val (v a)) := by
  have hc := N.encode hi hn v (fun D g j e hj => hv D g j e hj)
  have hp := (hi.mul (hn.pow hd.length)).add hc
  have hb := N.digit (hn.width hd) (N.const C 2) (fun _ => by decide) k
    (fun a => position (hpos a) (i a) (v a)) hk hp
  apply (hb.eq (N.const C 1)).real.congr
  intro a
  simp [tableRule, (i a).isLt, bit, decode]

theorem check_null (hn : N C n) (hd : N C d) (hpos : ∀ a, 0 < n a)
    (hp : ∀ a, 0 < d a) (hq : Mat C Q) (hs : N C (fun a => (s a).val))
    (k : ∀ a, Fin (2 ^ width (n a) (d a))) (hk : N C (fun a => (k a).val)) :
    Dec C (fun a => (∑ i : Fin (800*d a), w (d a) i.val *
      (1 - mean (Q a) (s a) ((tableRule (decode (hpos a) (k a))).score i.val))) ≤ 1/100) := by
  have h := R.sum hd.length (fun a i => w (d a) i.val *
      (1 - mean (Q a) (s a) ((tableRule (decode (hpos a) (k a))).score i.val))) (by
    intro β D g i e hi
    refine ((hd.lift e).weights (fun b => hp (g b)) hi).mul ((R.one D).sub ?_)
    apply (hq.lift e).mean (hn.lift e) hi (hs.lift e)
      (fun b => (tableRule (decode (hpos (g b)) (k (g b)))).score (i b).val)
    intro γ E u v r hv
    exact score (hn.lift (e.comp r)) (hd.lift (e.comp r)) _ _ (hk.lift (e.comp r))
      (fun c => i (u c)) (hi.lift r) v hv)
  exact h.le (by simpa using R.rat C 1 100)

theorem check_high (B : ℕ) (hn : N C n) (hd : N C d) (hpos : ∀ a, 0 < n a)
    (hp : ∀ a, 0 < d a) (hq : Mat C Q) (hs : N C (fun a => (s a).val))
    (k : ∀ a, Fin (2 ^ width (n a) (d a))) (hk : N C (fun a => (k a).val))
    (hP : Mat C P) :
    Dec C (fun a => (∑ i : Fin (800*d a), w (d a) i.val *
      (tableRule (decode (hpos a) (k a))).exceptional (P a) (Q a) (s a) (cutoff B (n a)) i.val)
       ≤ 1/200) := by
  have h := R.sum hd.length (fun a i => w (d a) i.val *
      (tableRule (decode (hpos a) (k a))).exceptional (P a) (Q a) (s a) (cutoff B (n a)) i.val) (by
    intro β D g i e hi
    refine ((hd.lift e).weights (fun b => hp (g b)) hi).mul ?_
    unfold Rule.exceptional
    apply (hP.lift e).mean (hn.lift e) hi (hs.lift e) (fun b v =>
      if cutoff B (n (g b)) ^ 2 * pathMass (Q (g b)) (s (g b)) v < pathMass (P (g b)) (s (g b)) v
      then (tableRule (decode (hpos (g b)) (k (g b)))).score (i b).val v else 0)
    intro γ E u v r hv
    have hqv := (hq.lift (e.comp r)).path (hi.lift r) (hs.lift (e.comp r)) hv
    have hpv := (hP.lift (e.comp r)).path (hi.lift r) (hs.lift (e.comp r)) hv
    have two : R E (fun _ => (2 : ℝ)) := by simpa using R.lit E 2
    have cut := (two.pow ((N.const E B).mul (hn.lift (e.comp r)))).pow (N.const E 2)
    have hvote := score (hn.lift (e.comp r)) (hd.lift (e.comp r)) (fun c => hpos (g (u c)))
      _ (hk.lift (e.comp r)) (fun c => i (u c)) (hi.lift r) v hv
    exact (((cut.mul hqv).lt hpv).ite hvote (R.zero E)).congr (fun _ => by congr 1))
  exact h.le (by simpa using R.rat C 1 200)

end
end ryo.Test.Machine
end Unit33

section Unit34
-- ryo.MarkovSelection
/-! Choose the first valid prefix table and evaluate its majority decision.
The order depends on the table's code, never on the observed path. -/

open TCS500.Full.D
namespace ryo.Test.Machine
noncomputable section
open scoped Classical
open Geo
variable {α : Type} {C : Context α} {n d m : α → ℕ}
    {Q : ∀ a, Chain (n a)} {s : ∀ a, Fin (n a)}

theorem check_certified (B : ℕ) (hn : N C n) (hd : N C d) (hpos : ∀ a, 0 < n a)
    (hp : ∀ a, 0 < d a) (hq : Mat C Q) (hs : N C (fun a => (s a).val))
    (k : ∀ a, Fin (2 ^ width (n a) (d a))) (hk : N C (fun a => (k a).val)) :
    Dec C (fun a => Certified (decode (hpos a) (k a)) (Q a) (s a) B) := by
  have hm := hn.mesh hd
  have hmpos (a : α) : 0 < mesh (n a) (d a) := by
    unfold mesh
    have := hpos a
    have := hp a
    positivity
  let F (a : α) (c : Grid.Code (n a) (mesh (n a) (d a))) :=
    Grid.LowerChain (Grid.matrix c) →
      (∑ i : Fin (800*d a), w (d a) i.val *
        (tableRule (decode (hpos a) (k a))).exceptional (Grid.matrix c)
          (Q a) (s a) (cutoff B (n a)) i.val) ≤ 1/200
  have hc := Dec.all (((hm.add (N.const C 1)).pow hn).pow hn)
    (fun a j => F a (gridDecode j)) (by
      intro β D g j e hj
      have hP := Mat.grid (hn.lift e) (hm.lift e) (fun b => hmpos (g b)) j hj
      exact (hP.lower (hn.lift e)).imp
        (check_high B (hn.lift e) (hd.lift e) (fun b => hpos (g b))
          (fun b => hp (g b)) (hq.lift e) (hs.lift e) _ (hk.lift e) hP))
  refine (check_null hn hd hpos hp hq hs k hk).and (hc.congr ?_)
  intro a
  change (∀ j, F a (gridDecode j)) ↔ ∀ c, F a c
  constructor
  · intro h c
    obtain ⟨j,rfl⟩ := grid_surj c
    exact h j
  · exact fun h j => h _

def pick {n d B : ℕ} {Q : Chain n} {s : Fin n} (hn : 0 < n)
    (h : ∃ b : Table n d, Certified b Q s B) : Fin (2 ^ width n d) := by
  have hex : ∃ k : Fin (2 ^ width n d), Certified (decode hn k) Q s B := by
    obtain ⟨b,hb⟩ := h
    obtain ⟨k,rfl⟩ := decode_surj hn b
    exact ⟨k,hb⟩
  exact Classical.choose (first_exists hex)

theorem pick_first {n d B : ℕ} {Q : Chain n} {s : Fin n} (hn : 0 < n)
    (h : ∃ b : Table n d, Certified b Q s B) :
    First (fun k : Fin (2 ^ width n d) => Certified (decode hn k) Q s B) (pick hn h) := by
  unfold pick
  exact Classical.choose_spec _

theorem pick_program (B : ℕ) (hn : N C n) (hd : N C d) (hpos : ∀ a, 0 < n a)
    (hp : ∀ a, 0 < d a) (hq : Mat C Q) (hs : N C (fun a => (s a).val))
    (h : ∀ a, ∃ b : Table (n a) (d a), Certified b (Q a) (s a) B) :
    N C (fun a => (pick (hpos a) (h a)).val) := by
  apply N.select ((N.const C 2).pow (hn.width hd))
    (fun a k => Certified (decode (hpos a) k) (Q a) (s a) B) _
    (fun a => pick (hpos a) (h a)) (fun a => pick_first _ _)
  intro β D g j e hj
  exact check_certified B (hn.lift e) (hd.lift e) (fun b => hpos (g b)) (fun b => hp (g b))
    (hq.lift e) (hs.lift e) j hj

theorem mix_formula {n d m : ℕ} (a : Rule n d) (hd : 0 < d) (hm : 800*d ≤ m)
    (v : Fin m → Fin n) :
    (a.schedule hd hm).mix v = q d ^ (800*d) + ∑ i : Fin (800*d),
      w d i.val * a.score i.val (firstSteps (by omega) v) := by
  unfold Schedule.mix Rule.schedule
  dsimp only
  rw [Fin.sum_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ, Fin.val_zero, Fin.val_succ,
    Nat.succ_ne_zero, if_true, if_false, mul_one]
  rfl

theorem mix_program (hn : N C n) (hd : N C d) (hpos : ∀ a, 0 < n a)
    (hp : ∀ a, 0 < d a) (hm : ∀ a, 800 * d a ≤ m a)
    (k : ∀ a, Fin (2 ^ width (n a) (d a))) (hk : N C (fun a => (k a).val))
    (v : ∀ a, Fin (m a) → Fin (n a)) (hv : Word C v) :
    R C (fun a => ((tableRule (decode (hpos a) (k a))).schedule (hp a) (hm a)).mix (v a)) := by
  have hq : R C (fun a => q (d a)) := by
    have h : R C (fun _ => (100 : ℝ)) := by simpa using R.lit C 100
    exact (R.one C).sub ((R.one C).div (h.mul hd.real) (fun a => by have := hp a; positivity))
  have hx := R.sum hd.length (fun a i => w (d a) i.val *
    (tableRule (decode (hpos a) (k a))).score i.val
      (firstSteps (i.isLt.le.trans (hm a)) (v a))) (by
    intro β D g i e hi
    refine ((hd.lift e).weights (fun b => hp (g b)) hi).mul ?_
    apply score (hn.lift e) (hd.lift e) (fun b => hpos (g b)) _ (hk.lift e) i hi
      (fun b => firstSteps ((i b).isLt.le.trans (hm (g b))) (v (g b)))
    intro γ E u j r hj
    exact hv E _ (fun c => Fin.castLE ((i (u c)).isLt.le.trans (hm (g (u c)))) (j c))
      (e.comp r) hj)
  exact ((hq.pow hd.length).add hx).congr fun _ => (mix_formula _ _ _ _).symm

theorem R.vote {f : α → ℝ} (h : R C f) : R C (fun a => bit (Test.vote (f a))) := by
  have half : R C (fun _ => (1 : ℝ) / 2) := by simpa using R.rat C 1 2
  apply (half.le h).real.congr
  intro a
  simp [bit,Test.vote]

end
end ryo.Test.Machine
end Unit34

section Unit35
-- ryo.MarkovScreen
/-! Exact rational evaluation of the finite row screen. Guard all denominators,
since the rational program must run even on candidates with zeros. -/

open TCS500.Full.D
namespace ryo.Test.Machine
noncomputable section
open scoped Classical

variable {α : Type} {C : Context α} {n T m : α → ℕ}
    {Q U : ∀ a, Chain (n a)}

theorem R.total_div {f g : α → ℝ} (hf : R C f) (hg : R C g) :
    R C (fun a => f a / g a) := by
  have hz := hg.eq (R.zero C)
  have h := hf.div (hz.ite (R.one C) hg) (by
    intro a
    by_cases e : g a = 0 <;> simp [e])
  apply (hz.ite (R.zero C) h).congr
  intro a
  by_cases e : g a = 0 <;> simp [e]

theorem R.diff_ratio {f g : α → ℝ} (hf : R C f) (hg : R C g) :
    R C (fun a => (f a - g a)^2 / (f a + g a)) :=
  ((hf.sub hg).pow (N.const C 2)).total_div (hf.add hg)

theorem R.numeral (C : Context α) (k : ℕ) : R C (fun _ => (k : ℝ)) :=
  (N.const C k).real

theorem Dec.eachWord (hn : N C n) (hm : N C m) (hp : ∀ a, 0 < m a)
    (F : ∀ a, (Fin (n a) → Fin (m a)) → Prop)
    (hF : ∀ {β : Type} (D : Context β) (g : β → α) (w : ∀ b, Fin (n (g b)) → Fin (m (g b))),
      Ext C D g → Word D w → Dec D (fun b => F (g b) (w b))) :
    Dec C (fun a => ∀ w, F a w) := by
  have h := Dec.all (hm.pow hn) (fun a j => F a (finFunctionFinEquiv.symm j)) (by
    intro β D g j e hj
    apply hF D g _ e
    intro γ E h i r hi
    exact (hn.lift (e.comp r)).digit (hm.lift (e.comp r)) (fun c => hp _)
      (fun c => j (h c)) i (hj.lift r) hi)
  apply h.congr
  intro a
  constructor
  · intro ha w
    simpa using ha (finFunctionFinEquiv w)
  · exact fun ha j => ha _

theorem Mat.tri (hn : N C n) (hr : Mat C U) (hq : Mat C Q)
    (i : ∀ a, Fin (n a)) (hi : N C (fun a => (i a).val)) :
    R C (fun a => Test.tri (U a) (Q a) (i a)) := by
  unfold Test.tri
  apply R.sum hn
  intro β D g j e hj
  exact (hr D g (fun b => i (g b)) j e (hi.lift e) hj).diff_ratio
    (hq D g (fun b => i (g b)) j e (hi.lift e) hj)

variable {u v : ∀ a, Fin (n a) → Fin (m a)}

theorem R.clip_sq (hu : Word C u) (hv : Word C v)
    (i : ∀ a, Fin (n a)) (hi : N C (fun a => (i a).val)) :
    R C (fun a => clipVec (fun j => (u a j).val) (fun j => (v a j).val) (i a) ^ 2) := by
  simp_rw [clipVec_sq]
  have x := hu.get i hi
  have y := hv.get i hi
  apply (((x.lt y).ite x.real y.real).pow (N.const C 2) |>.total_div y.real).congr
  intro a
  by_cases h : (u a (i a)).val < (v a (i a)).val
  · simp [h,min_eq_left h.le]
  · simp [h,min_eq_right (not_lt.mp h)]

theorem R.clip_energy (hn : N C n) (hq : Mat C Q) (hu : Word C u) (hv : Word C v) :
    R C (fun a => clipEnergy (Q a) (fun j => (u a j).val) (fun j => (v a j).val)) := by
  unfold clipEnergy
  apply R.sum hn
  intro β D g i e hi
  apply R.sum (hn.lift e)
  intro γ E h j r hj
  have h1 := (R.clip_sq (hu.lift e) (hv.lift e) i hi).lift r
  have h2 := R.clip_sq (hu.lift (e.comp r)) (hv.lift (e.comp r)) j hj
  exact (hq E _ (fun c => i (h c)) j (e.comp r) (hi.lift r) hj).mul (h1.diff_ratio h2)

theorem check_screen (hn : N C n) (ht : N C T) (hq : Mat C Q) (hr : Mat C U) :
    Dec C (fun a => Screen (Q a) (U a) (T a)) := by
  have hm := ((N.const C 2).mul ht).add (N.const C 2)
  have hp (a) : 0 < 2*T a + 2 := by omega
  unfold Screen
  apply Dec.eachWord hn hm hp
  intro β D g u e hu
  apply Dec.eachWord (hn.lift e) (hm.lift e) (fun b => hp _)
  intro γ E h v r hv
  have hw := hu.lift r
  have hN := hn.lift (e.comp r)
  have hQ := hq.lift (e.comp r)
  have hU := hr.lift (e.comp r)
  have hT := ht.lift (e.comp r)
  have hA : R E (fun _ => 100000) := by simpa using R.numeral E 100000
  have hB : R E (fun _ => 10000000) := by simpa using R.numeral E 10000000
  apply Dec.imp
  · apply Dec.all hN
    intro δ G k i t hi
    exact (N.const G 0).lt (hv G k i t hi)
  apply Dec.imp
  · apply hT.real.le
    apply hA.mul
    apply R.sum hN
    intro δ G k i t hi
    exact R.clip_sq (hw.lift t) (hv.lift t) i hi
  apply ((R.clip_energy hN hQ hw hv).le (hA.mul hN.real)).imp
  apply (hB.mul hN.real).le
  apply R.sum hN
  intro δ G k i t hi
  exact (R.clip_sq (hw.lift t) (hv.lift t) i hi).mul
    (Mat.tri (hN.lift t) (hU.lift t) (hQ.lift t) i hi)

end
end ryo.Test.Machine
end Unit35

section Unit36
-- ryo.MarkovTape
/-! Input layout and exact geometric horizon on the benchmark tape. -/

open TCS500.Full.D
namespace ryo.Test.Machine
noncomputable section
open Geo

variable {k n m : ℕ}

def block (P : Fin k → Fin n → ℝ) :=
  (List.ofFn (fun i => List.ofFn (P i))).flatten

theorem block_len (P : Fin k → Fin n → ℝ) : (block P).length = k*n := by
  induction k with
  | zero => simp [block]
  | succ k ih =>
    rw [block, List.ofFn_succ, List.flatten_cons, List.length_append, List.length_ofFn,
      Nat.succ_mul, Nat.add_comm]
    exact congrArg (· + n) (ih (fun i => P i.succ))

theorem block_read (P : Fin k → Fin n → ℝ) (tail : List ℝ) (i : Fin k) (j : Fin n) :
    (block P ++ tail)[i.val*n+j.val]? = some (P i j) := by
  induction k with
  | zero => exact i.elim0
  | succ k ih =>
    rw [block, List.ofFn_succ, List.flatten_cons, List.append_assoc]
    refine Fin.cases ?_ (fun l => ?_) i
    · simp only [Fin.val_zero, zero_mul, zero_add]
      rw [List.getElem?_append_left (by simp), List.getElem?_ofFn, dif_pos j.isLt]
    · rw [Fin.val_succ, Nat.succ_mul, List.getElem?_append_right (by rw [List.length_ofFn]; omega),
        List.length_ofFn, show l.val*n+n+j.val-n=l.val*n+j.val by omega]
      exact ih (fun i => P i.succ) l

theorem tape_matrix (ε : ℚ) (Q : Chain n) (s : Fin n) (v : Fin m → Fin n)
    (i j : Fin n) : (tape ε Q s v)[3+i.val*n+j.val]?.getD 0 = Q i j := by
  rw [tape, List.append_assoc, List.append_assoc, List.getElem?_append_right (by simp; omega)]
  simp only [List.length_cons,List.length_nil]
  rw [show 3+i.val*n+j.val-3 = i.val*n+j.val by omega]
  exact congrArg (fun x : Option ℝ => x.getD 0) (block_read Q _ i j)

theorem tape_start (ε : ℚ) (Q : Chain n) (s : Fin n) (v : Fin m → Fin n) :
    (tape ε Q s v)[3+n*n]?.getD 0 = s.val := by
  rw [tape, List.append_assoc, List.getElem?_append_right (by
    rw [List.length_append, show (List.ofFn (fun i => List.ofFn (Q i))).flatten.length = n*n
      from block_len Q]; simp)]
  rw [List.length_append, show (List.ofFn (fun i => List.ofFn (Q i))).flatten.length = n*n
    from block_len Q]
  simp

theorem tape_path (ε : ℚ) (Q : Chain n) (s : Fin n) (v : Fin m → Fin n) (i : Fin m) :
    (tape ε Q s v)[3+n*n+1+i.val]?.getD 0 = (v i).val := by
  have hl : (List.ofFn (fun i => List.ofFn (Q i))).flatten.length = n*n := block_len Q
  rw [tape, List.getElem?_append_right (by simp [hl]; omega)]
  simp only [List.length_append, List.length_cons, List.length_nil,hl]
  rw [show 3+n*n+1+i.val-(3+n*n+1)=i.val by omega, List.getElem?_ofFn, dif_pos i.isLt]
  rfl

theorem ceil_real_rat (r : ℚ) : ⌈(r : ℝ)⌉₊ = ⌈r⌉₊ := by
  apply le_antisymm
  · rw [Nat.ceil_le]
    exact_mod_cast Nat.le_ceil r
  · rw [Nat.ceil_le]
    exact_mod_cast Nat.le_ceil (r : ℝ)

structure Input (B : ℕ) where
  n : ℕ
  hn : 2 ≤ n
  ε : ℚ
  he : 0 < ε
  hs : ε ≤ 1/4
  Q : Chain n
  hQ : symmetricChain Q
  s : Fin n
  pass : ∃ b : Table n (horizon (large B) n ε), Certified b Q s B
  path : Fin ⌈(budget (large B) * n : ℚ) / ε⌉₊ → Fin n

namespace Input
variable {B : ℕ}

def ctx (B : ℕ) : Context (Input B) where
  tape a := tape a.ε a.Q a.s a.path
  size := 0
  ok _ _ := True
  stable := by intros; trivial

def d (a : Input B) := horizon (large B) a.n a.ε
def count (a : Input B) := ⌈(budget (large B) * a.n : ℚ) / a.ε⌉₊

theorem pos (a : Input B) : 0 < a.n := lt_of_lt_of_le (by decide : 0 < 2) a.hn
theorem dpos (a : Input B) : 0 < a.d := horizon_pos _ a.hn a.he
theorem fits (a : Input B) : 800*a.d ≤ a.count := horizon_fits _ a.hn a.he a.hs

theorem size_program (B : ℕ) : N (ctx B) Input.n := by
  apply (N.const (ctx B) 0).read.congr
  intro a
  simp [ctx,tape]

theorem eps_program (B : ℕ) : R (ctx B) (fun a => a.ε) := by
  have h1 : R (ctx B) (fun a => (a.ε.num : ℝ)) := by
    apply (N.const (ctx B) 1).read.congr
    intro a
    simp [ctx,tape]
  have h2 : R (ctx B) (fun a => (a.ε.den : ℝ)) := by
    apply (N.const (ctx B) 2).read.congr
    intro a
    simp [ctx,tape]
  exact (h1.div h2 (fun a => by exact_mod_cast a.ε.den_pos.ne')).congr (fun a => (Rat.cast_def _).symm)

theorem horizon_program (B : ℕ) : N (ctx B) Input.d := by
  have c := ((N.const (ctx B) (large B)).add (N.const _ 101)).mul (size_program B)
  apply (c.real.div (eps_program B) (fun a => by exact_mod_cast a.he.ne')).ceil.congr
  intro a
  rw [d, horizon, ← ceil_real_rat]
  push_cast
  rfl

theorem matrix_program (B : ℕ) : Mat (ctx B) Input.Q := by
  intro β D g i j e hi hj
  apply (((N.const D 3).add (hi.mul ((size_program B).lift e))).add hj).read.congr
  intro b
  rw [e.tape]
  exact tape_matrix _ _ _ _ _ _

theorem start_program (B : ℕ) : N (ctx B) (fun a => a.s.val) := by
  have h := size_program B
  exact ((N.const (ctx B) 3).add (h.mul h)).read.congr (fun a => tape_start _ _ _ _)

theorem path_program (B : ℕ) : Word (ctx B) (fun a => a.path) := by
  intro β D g j e hj
  have h := (size_program B).lift e
  apply ((((N.const D 3).add (h.mul h)).add (N.const D 1)).add hj).read.congr
  intro b
  rw [e.tape]
  exact tape_path _ _ _ _ _

end Input
end
end ryo.Test.Machine
end Unit36

section Unit37
-- ryo.MarkovFixedProgram
/-! A uniform finite search for a decision table on paths of exactly the
benchmark sample length. Only the known reference, start, precision and
observed path are read from the tape. -/

open TCS500.Full.D
namespace ryo.Test
noncomputable section
open scoped Classical
open Machine

namespace FixedSearch

variable {α : Type} {C : Context α} {n T : α → ℕ}
  {Q U : ∀ a, Chain (n a)} {s : ∀ a, Fin (n a)}

def bits {n T : ℕ} (k : Fin (2 ^ (n ^ T))) (v : Fin T → Fin n) :=
  decide ((finFunctionFinEquiv.symm k (finFunctionFinEquiv v)).val = 1)

theorem bits_surj {n T : ℕ} (b : (Fin T → Fin n) → Bool) : ∃ k, bits k = b := by
  let d : Fin (n ^ T) → Fin 2 := fun i => if b (finFunctionFinEquiv.symm i) then 1 else 0
  refine ⟨finFunctionFinEquiv d, ?_⟩
  funext v
  simp only [bits, Equiv.symm_apply_apply, d]
  cases b v <;> simp

theorem evaluate (hn : N C n) (ht : N C T)
    (k : ∀ a, Fin (2 ^ (n a ^ T a))) (hk : N C (fun a => (k a).val))
    (v : ∀ a, Fin (T a) → Fin (n a)) (hv : Word C v) :
    R C (fun a => bit (bits (k a) (v a))) := by
  have hc := N.encode ht hn v (fun D g j e hj => hv D g j e hj)
  have hb := N.digit (hn.pow ht) (N.const C 2) (fun _ => by decide) k
    (fun a => finFunctionFinEquiv (v a)) hk hc
  apply (hb.eq (N.const C 1)).real.congr
  intro a
  simp [bit,bits]

theorem deficit (hn : N C n) (ht : N C T) (hr : Mat C U) :
    Dec C (fun a => ∀ i, (T a : ℝ) * (1 - ∑ j, U a i j) ≤ 1) := by
  apply Dec.all hn
  intro β D g i e hi
  have h := R.sum (hn.lift e) (fun b j => U (g b) (i b) j)
    (fun E _ j r hj => hr E _ _ j (e.comp r) (hi.lift r) hj)
  exact ((ht.lift e).real.mul ((R.one D).sub h)).le (R.one D)

theorem certify (hn : N C n) (ht : N C T) (hpos : ∀ a, 0 < T a)
    (hq : Mat C Q) (hs : N C (fun a => (s a).val))
    (k : ∀ a, Fin (2 ^ (n a ^ T a))) (hk : N C (fun a => (k a).val)) :
    Dec C (fun a => FixedCert (Q a) (s a) (bits (k a))) := by
  have hm := ((N.const C 100).mul ht).mul hn
  have hmpos (a : α) : 0 < 100 * T a * n a := by
    have := hpos a
    have := Nat.zero_lt_of_lt (s a).isLt
    positivity
  have null := hq.mean hn ht hs (fun a v => 1 - bit (bits (k a) v)) (by
    intro β D g v e hv
    exact (R.one D).sub (evaluate (hn.lift e) (ht.lift e) _ (hk.lift e) v hv))
  let F (a : α) (c : Grid.Code (n a) (100 * T a * n a)) :=
    Grid.LowerChain (Grid.matrix c) →
    (∀ i, (T a:ℝ)*(1-∑ j, Grid.matrix c i j) ≤ 1) →
    Screen (Q a) (Grid.matrix c) (T a) →
    mean (Grid.matrix c) (s a) (fun v => bit (bits (k a) v)) ≤ 1/8
  have hc := Dec.all (((hm.add (N.const C 1)).pow hn).pow hn)
    (fun a j => F a (gridDecode j)) (by
      intro β D g j e hj
      have hn' := hn.lift e
      have ht' := ht.lift e
      have hP := Mat.grid hn' (hm.lift e) (fun b => hmpos (g b)) j hj
      refine (hP.lower hn').imp ((deficit hn' ht' hP).imp
        ((check_screen hn' ht' (hq.lift e) hP).imp ?_))
      apply R.le _ (by simpa using R.rat D 1 8)
      apply hP.mean hn' ht' (hs.lift e) (fun b v => bit (bits (k (g b)) v))
      intro γ E u v r hv
      exact evaluate (hn'.lift r) (ht'.lift r) _ (hk.lift (e.comp r)) v hv)
  refine (null.le (by simpa using R.rat C 1 8)).and (hc.congr ?_)
  intro a
  change (∀ j, F a (gridDecode j)) ↔ ∀ c, F a c
  constructor
  · intro h c
    obtain ⟨j,rfl⟩ := grid_surj c
    exact h j
  · exact fun h j => h _

def pick {n T : ℕ} {Q : Chain n} {s : Fin n}
    (h : ∃ b : (Fin T → Fin n) → Bool, FixedCert Q s b) : Fin (2 ^ (n ^ T)) := by
  have hex : ∃ k : Fin (2 ^ (n ^ T)), FixedCert Q s (bits k) := by
    obtain ⟨b,hb⟩ := h
    obtain ⟨k,rfl⟩ := bits_surj b
    exact ⟨k,hb⟩
  exact Classical.choose (first_exists hex)

theorem pick_first {n T : ℕ} {Q : Chain n} {s : Fin n}
    (h : ∃ b : (Fin T → Fin n) → Bool, FixedCert Q s b) :
    First (fun k : Fin (2 ^ (n ^ T)) => FixedCert Q s (bits k)) (pick h) := by
  unfold pick
  exact Classical.choose_spec _

theorem pick_program (hn : N C n) (ht : N C T) (hpos : ∀ a, 0 < T a)
    (hq : Mat C Q) (hs : N C (fun a => (s a).val))
    (h : ∀ a, ∃ b : (Fin (T a) → Fin (n a)) → Bool, FixedCert (Q a) (s a) b) :
    N C (fun a => (pick (h a)).val) := by
  apply N.select ((N.const C 2).pow (hn.pow ht))
    (fun a k => FixedCert (Q a) (s a) (bits k)) _
    (fun a => pick (h a)) (fun a => pick_first _)
  intro β D g j e hj
  exact certify (hn.lift e) (ht.lift e) (fun b => hpos (g b)) (hq.lift e) (hs.lift e) j hj

structure Instance where
  n : ℕ
  hn : 2 ≤ n
  ε : ℚ
  he : 0 < ε
  hs : ε ≤ 1/4
  Q : Chain n
  hQ : symmetricChain Q
  s : Fin n
  pass : ∃ b : Path n (Samples n ε) → Bool, FixedCert Q s b
  path : Path n (Samples n ε)

def ctx : Context Instance where
  tape a := tape a.ε a.Q a.s a.path
  size := 0
  ok _ _ := True
  stable := by intros; trivial

def count (a : Instance) := Samples a.n a.ε

theorem count_pos (a : Instance) : 0 < count a := by
  have hn : 0 < a.n := lt_of_lt_of_le (by decide : 0 < 2) a.hn
  have he := a.he
  unfold count Samples
  exact Nat.ceil_pos.mpr (by positivity)

theorem size_program : N ctx Instance.n := by
  apply (N.const ctx 0).read.congr
  intro a
  simp [ctx,tape]

theorem eps_program : R ctx (fun a => a.ε) := by
  have h1 : R ctx (fun a => (a.ε.num : ℝ)) := by
    apply (N.const ctx 1).read.congr
    intro a
    simp [ctx,tape]
  have h2 : R ctx (fun a => (a.ε.den : ℝ)) := by
    apply (N.const ctx 2).read.congr
    intro a
    simp [ctx,tape]
  exact (h1.div h2 (fun a => by exact_mod_cast a.ε.den_pos.ne')).congr (fun a => (Rat.cast_def _).symm)

theorem count_program : N ctx count := by
  have c := (R.lit ctx 100000000000000).mul size_program.real
  apply (c.div eps_program (fun a => by exact_mod_cast a.he.ne')).ceil.congr
  intro a
  rw [count, Samples, ← ceil_real_rat]
  push_cast
  rfl

theorem matrix_program : Mat ctx Instance.Q := by
  intro β D g i j e hi hj
  apply (((N.const D 3).add (hi.mul (size_program.lift e))).add hj).read.congr
  intro b
  rw [e.tape]
  exact tape_matrix _ _ _ _ _ _

theorem start_program : N ctx (fun a => a.s.val) := by
  have h := size_program
  exact ((N.const ctx 3).add (h.mul h)).read.congr (fun a => tape_start _ _ _ _)

theorem path_program : Word ctx Instance.path := by
  intro β D g j e hj
  have h := size_program.lift e
  apply ((((N.const D 3).add (h.mul h)).add (N.const D 1)).add hj).read.congr
  intro b
  rw [e.tape]
  exact tape_path _ _ _ _ _

end FixedSearch

open FixedSearch in
theorem fixed_program : ∃ p : List Atlas500.B.ROp, Atlas500.B.ratProg p ∧
    ∀ n ≥ 2, ∀ ε : ℚ, 0 < ε → ε ≤ 1/4 → ∀ Q : Chain n, symmetricChain Q →
    ∀ s : Fin n, (∃ b : Path n (Samples n ε) → Bool, FixedCert Q s b) →
      ∃ b : Path n (Samples n ε) → Bool, FixedCert Q s b ∧
      ComputesVote p ε Q s (fun v => bit (b v)) := by
  have hk := FixedSearch.pick_program size_program count_program count_pos
    matrix_program start_program Instance.pass
  have hm := evaluate size_program count_program _ hk Instance.path path_program
  obtain ⟨c,hc⟩ := hm.vote 0 le_rfl
  refine ⟨c.program,c.program_rat,?_⟩
  intro n hn ε he hs Q hQ s h
  refine ⟨bits (FixedSearch.pick h), (FixedSearch.pick_first h).1, ?_⟩
  apply computesVote
  intro v
  let a : Instance := ⟨n,hn,ε,he,hs,Q,hQ,s,h,v⟩
  obtain ⟨r,hr,_,heq⟩ := hc a {} trivial
  exact ⟨r,hr,heq⟩

end
end ryo.Test
end Unit37

/-! TCS500 #347. A deterministic fixed-length test for symmetric Markov chains. -/
open TCS500.Full.D ryo.Test

theorem solution : TCS500.Full.D.markovIdentity := by
  apply markovIdentity_of_finiteVote
  obtain ⟨p,hr,hp⟩ := fixed_program
  refine ⟨p,100000000000000,hr,?_⟩
  intro n hn ε he hs Q hQ s
  have ht := samples_pos hn he
  obtain ⟨G⟩ := exists_green hQ ht
  have hex := fixed_complete hn ht hQ s G.cap G.cap_pos G.cap_le (G.pass_bound hQ ht hn s)
  obtain ⟨b,hb,run⟩ := hp n hn ε he hs Q hQ s hex
  refine ⟨fun v => bit (b v),?_,run,hb.1.trans (by norm_num),?_⟩
  · intro v
    dsimp only [bit]
    split <;> norm_num
  · intro P hP h
    exact fixed_sound hn he hP hQ s b hb h
