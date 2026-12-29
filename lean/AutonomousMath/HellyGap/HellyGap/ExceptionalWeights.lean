import HellyGap.ExceptionalMajority
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Log

/-! # A finite weighted proof of majority amplification

Greedy elimination of possible solutions gives one solution missing at
most a tenth of an arbitrary integer weight distribution. Three choices
of weights then square the fraction of missed weight, up to a factor of
five. This gives a deterministic alternative to sampling and minimax for
finite families with bounded numbers of constraints and initial solutions.
-/

namespace HellyGap.Majority
open scoped Classical

variable {V I : Type} [Fintype I]

/-- Weight still missed at a vertex. -/
noncomputable def missed (g : I → V → Prop) (w : I → ℕ) (v : V) (i : I) : ℕ :=
  if g i v then 0 else w i

/-- For each weighting, one allowed point misses at most a fraction
`1/N` of the total weight. -/
def Weighted (g : I → V → Prop) (allowed : V → Prop) (N : ℕ) : Prop :=
  ∀ w : I → ℕ, ∃ p, allowed p ∧ N * (∑ i, missed g w p i) ≤ ∑ i, w i

private theorem some_constraint (g : I → V → Prop) (w : I → ℕ)
    (S : Finset V) (ne : S.Nonempty)
    (bad : ∀ p ∈ S, (∑ i, w i) < 10 * (∑ i, missed g w p i)) :
    ∃ i, 10 * (S.filter (g i)).card ≤ 9*S.card := by
  by_contra no
  have bound (i : I) : 10 * (∑ p ∈ S, missed g w p i) ≤ S.card * w i := by
    have count : 10 * (S.filter (fun p => ¬g i p)).card ≤ S.card := by
      have ineq : ¬ 10 * (S.filter (g i)).card ≤ 9*S.card := fun h => no ⟨i,h⟩
      have sum := Finset.card_filter_add_card_filter_not (s := S) (g i)
      omega
    have total : (∑ p ∈ S, missed g w p i) =
        (S.filter (fun p => ¬g i p)).card * w i := by
      rw [← smul_eq_mul, ← Finset.sum_const, Finset.sum_filter]
      simp [missed, ite_not]
    rw [total, ← Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ count
  have lt := Finset.sum_lt_sum_of_nonempty ne bad
  rw [Finset.sum_const, smul_eq_mul, ← Finset.mul_sum, Finset.sum_comm,
    Finset.mul_sum, Finset.mul_sum] at lt
  exact (Finset.sum_le_sum (fun i _ => bound i)).not_gt lt

/-- Small subfamilies are solved inside `S`. If `k` successive deletions
by a factor 9/10 would exhaust `S`, there is a good weighted point. -/
theorem weighted_of_small (g : I → V → Prop) (S : Finset V) (k : ℕ)
    (size : 9^k * S.card < 10^k)
    (small : ∀ A : Finset I, A.card ≤ k → ∃ p ∈ S, ∀ i ∈ A, g i p) :
    Weighted g (· ∈ S) 10 := by
  intro w
  induction k generalizing S with
  | zero =>
    obtain ⟨p, hp, _⟩ := small ∅ (by simp)
    simp only [Nat.pow_zero, Nat.one_mul] at size
    have := Finset.card_pos.mpr (show S.Nonempty from ⟨p, hp⟩)
    omega
  | succ k ih =>
    by_cases ok : ∃ p ∈ S, 10 * (∑ i, missed g w p i) ≤ ∑ i, w i
    · exact ok
    obtain ⟨p, hp, _⟩ := small ∅ (by simp)
    have bad (v : V) (hv : v ∈ S) : (∑ i, w i) < 10 * (∑ i, missed g w v i) :=
      Nat.lt_of_not_ge fun h => ok ⟨v, hv, h⟩
    obtain ⟨i, hi⟩ := some_constraint g w S ⟨p, hp⟩ bad
    have shrunk : 9^k * (S.filter (g i)).card < 10^k := by
      rw [Nat.pow_succ, Nat.pow_succ, Nat.mul_assoc] at size
      have step := (Nat.mul_le_mul_left (9^k) hi).trans_lt size
      rw [Nat.mul_left_comm, Nat.mul_comm (10^k)] at step
      exact Nat.lt_of_mul_lt_mul_left step
    have rest (A : Finset I) (hA : A.card ≤ k) :
        ∃ v ∈ S.filter (g i), ∀ j ∈ A, g j v := by
      obtain ⟨v, hv, hj⟩ := small (insert i A) ((Finset.card_insert_le i A).trans
        (Nat.succ_le_succ hA))
      exact ⟨v, Finset.mem_filter.mpr ⟨hv, hj i (Finset.mem_insert_self _ _)⟩,
        fun j hj' => hj j (Finset.mem_insert_of_mem hj')⟩
    obtain ⟨v, hv, win⟩ := ih (S.filter (g i)) shrunk rest
    exact ⟨v, (Finset.mem_filter.mp hv).1, win⟩

private theorem missed_linear (g : I → V → Prop) (w w' : I → ℕ) (p : V) (n : ℕ) :
    (∑ i, missed g (fun j => w j + n*w' j) p i) =
      (∑ i, missed g w p i) + n * (∑ i, missed g w' p i) := by
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  unfold missed
  split <;> simp

/-- Select the first point under the original weights, the second under
weights amplified on failures of the first, and the last under the sum of
the two failure weights. Only the majority constraints need to be kept. -/
theorem amplify {g f : I → V → Prop} {A B : V → Prop} {N M : ℕ}
    (old : Weighted g A N) (step : 5*M = N*N)
    (combine : ∀ p q u, A p → A q → A u →
      ∃ y, B y ∧ ∀ i, Majority (g i p) (g i q) (g i u) → f i y) :
    Weighted f B M := by
  intro w
  obtain ⟨p, hp, dp⟩ := old w
  obtain ⟨q, hq, dq⟩ := old (fun i => w i + N * missed g w p i)
  rw [missed_linear, Finset.sum_add_distrib, ← Finset.mul_sum, Nat.mul_add] at dq
  obtain ⟨u, hu, du⟩ := old (fun i => missed g w p i + 1 * missed g w q i)
  rw [missed_linear, Nat.one_mul, Finset.sum_add_distrib] at du
  simp only [Nat.one_mul] at du
  have du' := Nat.mul_le_mul_left N du
  rw [Nat.mul_add N (∑ i, missed g w p i) (∑ i, missed g w q i)] at du'
  obtain ⟨y, hy, solved⟩ := combine p q u hp hq hu
  have bound : (∑ i, missed f w y i) ≤ (∑ i, missed g (missed g w p) q i) +
      ((∑ i, missed g (missed g w p) u i) + (∑ i, missed g (missed g w q) u i)) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro i _
    have good := solved i
    unfold missed
    unfold Majority at good
    split_ifs <;> grind
  refine ⟨y, hy, ?_⟩
  apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 5)
  rw [← Nat.mul_assoc, step, Nat.mul_assoc]
  have last := Nat.mul_le_mul_left N (Nat.mul_le_mul_left N bound)
  rw [Nat.mul_add, Nat.mul_add] at last
  omega

end HellyGap.Majority
