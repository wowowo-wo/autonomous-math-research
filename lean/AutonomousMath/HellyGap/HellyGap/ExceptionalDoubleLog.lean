import HellyGap.ExceptionalWeights

/-! # The double logarithm when triples are tested

Restrict the first solutions to a covering set of size at most
`2^(2^n)`. A hypothetical failure needs at most as many constraints,
one for each of those vertices. The initial sample size is `8 * 2^n`,
and `n` further majority steps suffice.
-/

namespace HellyGap

variable {V I : Type} {G : SimpleGraph V} {T J a n : ℕ}

namespace Majority
open scoped Classical

private def den (n : ℕ) := 5 * 2^(2^n)

private theorem den_succ (n : ℕ) : 5 * den (n+1) = den n * den n := by
  unfold den
  rw [Nat.pow_succ, Nat.mul_two, Nat.pow_add]
  ac_rfl

private theorem sample_bound (n m : ℕ) (le : m ≤ 2^(2^n)) :
    9^(8*2^n) * m < 10^(8*2^n) := by
  have lt : 9^8 * 2 < (10:ℕ)^8 := by decide
  have step := Nat.pow_lt_pow_left lt (show 2^n ≠ 0 from (Nat.pow_pos (by decide)).ne')
  rw [Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul] at step
  exact (Nat.mul_le_mul_left _ le).trans_lt step

variable [Fintype I]

/-- Each additional majority operation squares the guaranteed fraction
up to a factor of five. -/
private theorem repeat_majority (hg : G.Connected) (tr : ThreeBalls G T) (eq : EqualRadius G J)
    (x : I → V) (r : I → ℕ) (z : V) (b s : ℕ) (lo : ∀ i, b ≤ r i)
    (start : Weighted (fun i p => G.dist (x i) p ≤ r i+s) (fun p => G.dist z p ≤ b+s) 10)
    (n : ℕ) :
    Weighted (fun i p => G.dist (x i) p ≤ r i + (s+n*(2*T+J)))
      (fun p => G.dist z p ≤ b + (s+n*(2*T+J))) (den n) := by
  induction n with
  | zero => simpa [den] using start
  | succ n ih =>
    rw [Nat.succ_mul, ← Nat.add_assoc]
    exact amplify ih (den_succ n) (combine hg tr eq x r z b _ lo)

/-- When the denominator exceeds the number of constraints, unit weights
force every constraint to hold at once. -/
private theorem weighted_all {g : I → V → Prop} {A : V → Prop} {N : ℕ}
    (H : Weighted g A N) (big : Fintype.card I < N) : ∃ p, A p ∧ ∀ i, g i p := by
  obtain ⟨p, hp, bound⟩ := H (fun _ => 1)
  simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul, Nat.mul_one] at bound
  refine ⟨p, hp, fun i => ?_⟩
  by_contra no
  have one : 1 ≤ ∑ j, missed g (fun _ => 1) p j := by
    simpa [missed, no] using Finset.single_le_sum
      (f := fun j => missed g (fun _ => 1) p j) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ i)
  exact big.not_ge ((Nat.le_mul_of_pos_right N one).trans bound)

/-- Keep the fixed ball throughout the calculation. Only the points
within its initial enlarged radius need to be covered. -/
theorem anchored_constraints (hg : G.Connected) (tr : ThreeBalls G T) (eq : EqualRadius G J)
    (x : I → V) (r : I → ℕ) (z : V) (b : ℕ) (lo : ∀ i, b ≤ r i)
    (near : ∀ i, G.dist z (x i) ≤ b+r i)
    (comp : ∀ i j, G.dist (x i) (x j) ≤ r i+r j)
    (P : Finset V) (size : P.card ≤ 2^(2^n)) (count : Fintype.card I ≤ 2^(2^n))
    (cover : ∀ y, G.dist z y ≤ b + (T+2*(n+2)*(2*T+J)) → ∃ p ∈ P, G.dist y p ≤ a) :
    ∃ y, G.dist z y ≤ b + (T + (3*n+4)*(2*T+J) + a) ∧
      ∀ i, G.dist (x i) y ≤ r i + (T + (3*n+4)*(2*T+J) + a) := by
  let s := T + 2*(n+2)*(2*T+J)
  have tests : Small G x r z b s (8*2^n) := by
    have small := small_dyadic hg tr eq x r z b lo near comp (n+2)
    rw [show 2*2^(n+2) = 8*2^n by rw [Nat.pow_succ, Nat.pow_succ]; omega] at small
    exact small
  let S := P.filter (fun p => G.dist z p ≤ b + (s+a))
  let g := fun i p => G.dist (x i) p ≤ r i + (s+a)
  have sample (A : Finset I) (len : A.card ≤ 8*2^n) :
      ∃ p ∈ S, ∀ i ∈ A, g i p := by
    obtain ⟨v, hv, hi⟩ := tests A len
    obtain ⟨p, hp, hd⟩ := cover v hv
    have move (u : V) (R : ℕ) (h : G.dist u v ≤ R+s) :
        G.dist u p ≤ R+(s+a) :=
      (hg.dist_triangle.trans (Nat.add_le_add h hd)).trans (by omega)
    exact ⟨p, Finset.mem_filter.mpr ⟨hp, move _ _ hv⟩, fun i h => move _ _ (hi i h)⟩
  have start : Weighted g (fun p => G.dist z p ≤ b+(s+a)) 10 := by
    have small : S.card ≤ 2^(2^n) := (Finset.card_filter_le _ _).trans size
    have wgt := weighted_of_small g S (8*2^n) (sample_bound _ _ small) sample
    intro w
    obtain ⟨p, hp, hw⟩ := wgt w
    exact ⟨p, (Finset.mem_filter.mp hp).2, hw⟩
  have big : Fintype.card I < den n := by
    have := Nat.pow_pos (n := 2^n) (by decide : 0 < 2)
    unfold den
    omega
  obtain ⟨y, hz, hy⟩ := weighted_all (repeat_majority hg tr eq x r z b (s+a) lo start n) big
  have error : s+a+n*(2*T+J) = T + (3*n+4)*(2*T+J) + a := by
    unfold s
    simp only [Nat.add_mul, Nat.mul_assoc]
    omega
  rw [← error]
  exact ⟨y, hz, hy⟩

/-- Solve a family whose number of constraints and initial candidate count
are both bounded by the same double exponential. -/
theorem finite_constraints (hg : G.Connected) (tr : ThreeBalls G T) (eq : EqualRadius G J)
    (P : Finset V) (cover : ∀ y, ∃ p ∈ P, G.dist y p ≤ a)
    (size : P.card ≤ 2^(2^n)) (count : Fintype.card I ≤ 2^(2^n))
    (x : I → V) (r : I → ℕ) (comp : ∀ i j, G.dist (x i) (x j) ≤ r i+r j) :
    ∃ y, ∀ i, G.dist (x i) y ≤ r i + (T + (3*n+4)*(2*T+J) + a) := by
  obtain ⟨b, z, hz, lo, _⟩ := least_error hg x r comp
  have near (i : I) : G.dist z (x i) ≤ b+r i := by
    rw [SimpleGraph.dist_comm, Nat.add_comm]
    exact hz i
  obtain ⟨y, _, hy⟩ := anchored_constraints hg tr eq x r z b lo near comp P size count
    (fun v _ => cover v)
  exact ⟨y, hy⟩

end Majority

/-- A cover by at most `2^(2^n)` balls of radius `a` is sufficient.
The graph itself and the index type can both be infinite. -/
theorem double_log_cover (hg : G.Connected) (tr : ThreeBalls G T) (eq : EqualRadius G J)
    (P : Finset V) (cover : ∀ y, ∃ p ∈ P, G.dist y p ≤ a)
    (size : P.card ≤ 2^(2^n)) :
    AllRadii G (T + (3*n+4)*(2*T+J) + 2*a) := by
  classical
  intro I x r comp
  by_contra no
  have failed (p : ↥P) : ∃ i, r i + (T+(3*n+4)*(2*T+J)+2*a) < G.dist (x i) p.val := by
    by_contra none
    exact no ⟨p.val, fun i => Nat.le_of_not_gt (fun hi => none ⟨i, hi⟩)⟩
  choose i hi using failed
  have count : Fintype.card ↥P ≤ 2^(2^n) := by simpa using size
  obtain ⟨y, hy⟩ := Majority.finite_constraints hg tr eq P cover size count
    (fun p => x (i p)) (fun p => r (i p)) (fun p q => comp (i p) (i q))
  obtain ⟨v, hv, d⟩ := cover y
  let p : ↥P := ⟨v, hv⟩
  exact (hi p).not_ge ((hg.dist_triangle.trans (Nat.add_le_add (hy p) d)).trans (by omega))

/-- Double-logarithmic upper bound in the number of vertices. -/
theorem double_log_order [Finite V] (hg : G.Connected) (tr : ThreeBalls G T)
    (eq : EqualRadius G J) :
    hellyGap G ≤ T + (3*Nat.clog 2 (Nat.clog 2 (Nat.card V))+4)*(2*T+J) := by
  classical
  let := Fintype.ofFinite V
  have size : (Finset.univ : Finset V).card ≤ 2^(2^(Nat.clog 2 (Nat.clog 2 (Nat.card V)))) := by
    rw [Finset.card_univ, Fintype.card_eq_nat_card]
    exact (Nat.le_pow_clog (by decide : 1 < 2) _).trans
      (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_pow_clog (by decide : 1 < 2) _))
  have cover (y : V) : ∃ p ∈ (Finset.univ : Finset V), G.dist y p ≤ 0 :=
    ⟨y, Finset.mem_univ _, by simp⟩
  exact hellyGap_le (double_log_cover hg tr eq _ cover size)

end HellyGap
