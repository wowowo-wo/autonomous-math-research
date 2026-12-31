import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
Deterministic carving by a geometric average. At a vertex the first radius
containing its entire unit ball has index k, or h if there is no such index.
Only the last two indices below k can make partial intersections.
-/
namespace RootedBallCounts.Carving

open Finset
noncomputable section
variable {V : Type*} {h : ℕ} {r : ℝ}

def weight (r : ℝ) (j : ℕ) : ℝ := r ^ j - r ^ (j + 1)

def hit (k j : ℕ) : ℝ := if k ≤ j then 1 else 0

def charge (k j : ℕ) : ℝ := hit (k - 2) j - hit k j

theorem tail (k h : ℕ) (le : k ≤ h) (r : ℝ) :
    ∑ j ∈ range h, weight r j * hit k j = r ^ k - r ^ h := by
  induction h, le using Nat.le_induction with
  | base =>
    rw [sub_self]
    apply sum_eq_zero
    intro j hj
    simp [hit, Nat.not_le_of_gt (mem_range.mp hj)]
  | succ n le ih =>
    rw [sum_range_succ, ih]
    simp [weight, hit, le]

theorem total (h : ℕ) (r : ℝ) : ∑ j ∈ range h, weight r j = 1 - r ^ h := by
  simpa [hit] using tail 0 h (Nat.zero_le _) r

theorem weighted_charge (k : ℕ) (le : k ≤ h) (hr : 0 < r) (hr' : r < 1) :
    ∑ j ∈ range h, weight r j * (r^2 * charge k j) ≤
      (1-r^2) * ((∑ j ∈ range h, weight r j * hit k j) + r^h) := by
  simp only [charge, mul_left_comm (weight r _) (r^2), ← mul_sum, mul_sub, sum_sub_distrib]
  rw [tail k h le, tail (k-2) h (by omega)]
  have hp : r^2 * r^(k-2) ≤ r^k := by
    rw [← pow_add]
    exact pow_le_pow_of_le_one hr.le hr'.le (by omega)
  linarith

def cost (S : Finset V) (k : V → ℕ) (j : ℕ) := ∑ x ∈ S, charge (k x) j

def rest (S : Finset V) (k : V → ℕ) (j : ℕ) := S.filter fun x => j < k x

theorem hit_count (S : Finset V) (k : V → ℕ) (j : ℕ) :
    ∑ x ∈ S, hit (k x) j = (S.card : ℝ) - (rest S k j).card := by
  have eq : ∑ x ∈ S, ((1 : ℝ) - hit (k x) j) = ((rest S k j).card : ℝ) := by
    calc
      _ = ∑ x ∈ rest S k j, (1 : ℝ) := by
        rw [rest, sum_filter]
        apply sum_congr rfl
        intro x _
        by_cases h : k x ≤ j
        · simp [hit, h, Nat.not_lt_of_ge h]
        · simp [hit, h, Nat.lt_of_not_ge h]
      _ = _ := by simp
  rw [sum_sub_distrib, sum_const, nsmul_eq_mul, mul_one] at eq
  linarith

/-- A radius with small charge relative to the number of vertices retired.
The tail correction e satisfies e = r^h / (1-r^h). -/
theorem choose_index (S : Finset V) (k : V → ℕ) (hpos : 0 < h)
    (le : ∀ x, k x ≤ h) (hr : 0 < r) (hr' : r < 1) (e : ℝ)
    (he : (1-r^h) * e = r^h) :
    ∃ j ∈ range h, r^2 * cost S k j ≤
      (1-r^2) * (S.card - (rest S k j).card + S.card * e : ℝ) := by
  let f := fun (x : V) j => r^2 * charge (k x) j
  let g := fun (x : V) j => (1-r^2) * (hit (k x) j + e)
  have avg : ∑ j ∈ range h, weight r j * (∑ x ∈ S, f x j) ≤
      ∑ j ∈ range h, weight r j * (∑ x ∈ S, g x j) := by
    simp only [mul_sum]
    rw [sum_comm, sum_comm (s := range h)]
    apply sum_le_sum
    intro x _
    simp only [f, g, mul_left_comm (weight r _) (1-r^2), ← mul_sum, mul_add,
      sum_add_distrib, ← sum_mul, total, he]
    simpa only [mul_add] using weighted_charge _ (le x) hr hr'
  obtain ⟨j, hj, hle⟩ := exists_le_of_sum_le (nonempty_range_iff.mpr hpos.ne') avg
  have hw : 0 < weight r j := by
    rw [weight, pow_succ, sub_pos]
    exact mul_lt_of_lt_one_right (pow_pos hr _) hr'
  have hle' := le_of_mul_le_mul_left hle hw
  simp only [f, g, ← mul_sum, sum_add_distrib, hit_count, sum_const, nsmul_eq_mul] at hle'
  exact ⟨j, hj, hle'⟩

/-- A legal sequence of indices and its total charge. The active set is
updated after each choice, ignoring all subsequent cuts at covered vertices. -/
inductive Run (h : ℕ) : Finset V → List (V → ℕ) → List ℕ → ℝ → Prop
  | nil (S : Finset V) : Run h S [] [] 0
  | cons {S k ks j js c} : j < h → Run h (rest S k j) ks js c →
      Run h S (k :: ks) (j :: js) (cost S k j + c)

theorem carving (S : Finset V) (ks : List (V → ℕ)) (hpos : 0 < h)
    (le : ∀ k ∈ ks, ∀ x, k x ≤ h) (hr : 0 < r) (hr' : r < 1) (e : ℝ)
    (he0 : 0 ≤ e) (he : (1-r^h) * e = r^h) :
    ∃ js c, Run h S ks js c ∧ r^2 * c ≤
      (1-r^2) * S.card * (1 + ks.length * e : ℝ) := by
  have hp : 0 ≤ 1-r^2 := sub_nonneg.mpr (pow_le_one₀ hr.le hr'.le)
  induction ks generalizing S with
  | nil =>
    refine ⟨[], 0, Run.nil S, ?_⟩
    simpa using mul_nonneg hp (Nat.cast_nonneg (α := ℝ) S.card)
  | cons k ks ih =>
    obtain ⟨j, hj, hstep⟩ := choose_index S k hpos (le k (by simp)) hr hr' e he
    obtain ⟨js, c, run, bound⟩ := ih (rest S k j) (fun t ht => le t (List.mem_cons_of_mem _ ht))
    refine ⟨_, _, Run.cons (mem_range.mp hj) run, ?_⟩
    have hsize : ((rest S k j).card : ℝ) ≤ S.card :=
      Nat.cast_le.mpr (card_le_card (filter_subset _ _))
    have htail := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsize hp)
      (mul_nonneg (Nat.cast_nonneg (α := ℝ) ks.length) he0)
    simp only [List.length_cons, Nat.cast_add, Nat.cast_one]
    linarith

end
end RootedBallCounts.Carving
