import HellyGap.Exceptional
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! # The exponential budget for the many-ball example

Shift all coordinates up by `L` and multiply both sides of the budget
inequality by `k * 2^L`. All quantities are then natural numbers. The time
and space coordinates have respective upper bounds `T` and `X`.
-/

namespace HellyGap.Many

def N (k : ℕ) := 2^k
def L (k : ℕ) := k * N k
def T (k : ℕ) := L k + 2*k
def X (k : ℕ) := L k + k

def M (k t : ℕ) := 2*k + (T k - t)
def A (k t : ℕ) := 2^t * M k t
def φ (k x : ℕ) := k * (2^x - 1)

variable {k t u r s x y : ℕ}

theorem pow_mono (h : x ≤ y) : 2^x ≤ 2^y :=
  Nat.pow_le_pow_right (by decide) h

theorem pow_pos (x : ℕ) : 0 < 2^x := Nat.pow_pos (by decide)

theorem φ_mono (k : ℕ) (h : x ≤ y) : φ k x ≤ φ k y :=
  Nat.mul_le_mul_left _ (Nat.sub_le_sub_right (pow_mono h) _)

theorem φ_le (k x : ℕ) : φ k x ≤ k * 2^x :=
  Nat.mul_le_mul_left _ (Nat.sub_le _ _)

theorem φ_add (k x r : ℕ) : φ k (x+r) ≤ 2^r * (φ k x + k) := by
  apply (φ_le _ _).trans
  have eq : φ k x + k = k * 2^x := by
    unfold φ
    rw [← Nat.mul_succ]
    exact congrArg (k * ·) (Nat.sub_add_cancel (pow_pos x))
  rw [eq, Nat.pow_add, ← Nat.mul_assoc, Nat.mul_comm (2^r)]

theorem φ_sub (k x r : ℕ) : 2^r * φ k (x-r) ≤ φ k x := by
  rcases le_total x r with h | h
  · simp [Nat.sub_eq_zero_of_le h, φ]
  unfold φ
  rw [Nat.mul_left_comm, Nat.mul_sub_left_distrib, ← Nat.pow_add,
    Nat.add_sub_of_le h, Nat.mul_one]
  exact Nat.mul_le_mul_left _ (Nat.sub_le_sub_left (pow_pos r) _)

theorem A_mono (hk : 2 ≤ k) (h : t ≤ u) : A k t ≤ A k u := by
  induction u, h using Nat.le_induction with
  | base => exact le_rfl
  | succ u _ ih =>
    apply ih.trans
    unfold A
    rw [Nat.pow_succ, Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ (by unfold M; omega)

theorem A_zero (k : ℕ) : L k ≤ A k 0 := by
  simp only [A, M, T, pow_zero, one_mul, Nat.sub_zero]
  omega

/-- Raising the target time by `s` offsets up to `r` units of time
difference, provided the charges are discounted by `2^r`. -/
theorem A_compare (hk : 2 ≤ k) (hr : s ≤ r) (ht : t+s ≤ u+r) :
    2^s * A k t ≤ 2^r * A k u := by
  rcases le_total t u with h | h
  · exact Nat.mul_le_mul (pow_mono hr) (A_mono hk h)
  unfold A
  rw [← Nat.mul_assoc, ← Nat.pow_add, ← Nat.mul_assoc, ← Nat.pow_add]
  exact Nat.mul_le_mul (pow_mono (by omega)) (by unfold M; omega)

/-- The contribution of all coordinates falling `k` or more units behind
time is small. Truncation at zero makes this valid also for `t < k`. -/
theorem baseline (k t : ℕ) : N k * φ k (t-k) ≤ k * 2^t := by
  rcases le_total t k with h | h
  · simp [Nat.sub_eq_zero_of_le h, φ]
  apply (Nat.mul_le_mul_left _ (φ_le _ _)).trans
  unfold N
  rw [Nat.mul_left_comm, ← Nat.pow_add, Nat.add_sub_of_le h]

/-- The whole coordinate box is allowed at the maximum time. -/
theorem full_budget {x : Fin (N k) → ℕ} (hx : ∀ i, x i ≤ X k) :
    ∑ i, φ k (x i) ≤ A k (T k) := by
  calc
    _ ≤ ∑ _ : Fin (N k), φ k (X k) :=
      Finset.sum_le_sum fun i _ => φ_mono k (hx i)
    _ = N k * φ k (T k - k) := by
      have key : T k - k = X k := by unfold X T; omega
      simp [key]
    _ ≤ k * 2^(T k) := baseline k _
    _ ≤ A k (T k) := by
      rw [Nat.mul_comm]
      exact Nat.mul_le_mul_left _ (by unfold M; omega)

/-- A time and a vector of `N` coordinates satisfying the shifted budget. -/
@[ext]
structure Vertex (k : ℕ) where
  t : ℕ
  x : Fin (N k) → ℕ
  time : t ≤ T k
  space : ∀ i, x i ≤ X k
  budget : ∑ i, φ k (x i) ≤ A k t

private def encode (p : Vertex k) :
    Fin (T k + 1) × (Fin (N k) → Fin (T k + 1)) :=
  (⟨p.t, Nat.lt_succ_of_le p.time⟩, fun i => ⟨p.x i, by
    have := p.space i
    unfold X at this
    unfold T
    omega⟩)

private theorem encode_injective (k : ℕ) : Function.Injective (encode (k := k)) := by
  intro p q h
  apply Vertex.ext
  · exact congrArg (fun a => a.1.val) h
  · exact funext fun i => congrArg (fun a => (a.2 i).val) h

instance (k : ℕ) : Finite (Vertex k) := Finite.of_injective encode (encode_injective k)

theorem order_le (k : ℕ) : Nat.card (Vertex k) ≤ (L k + 2*k + 1) ^ (N k + 1) := by
  have h := Nat.card_le_card_of_injective encode (encode_injective k)
  rwa [Nat.card_prod, Nat.card_fun, Nat.card_fin, Nat.card_fin, Nat.mul_comm,
    ← Nat.pow_succ] at h

def bottom (k : ℕ) : Vertex k :=
  ⟨0, fun _ => 0, Nat.zero_le _, fun _ => Nat.zero_le _, by simp [φ]⟩

instance (k : ℕ) : Nonempty (Vertex k) := ⟨bottom k⟩

/-- A vertex whose coordinates have been decreased by `r` consumes
at most `1 / 2^s` of the target budget. -/
theorem discounted (hk : 2 ≤ k) (p : Vertex k) (hr : s ≤ r)
    (ht : p.t + s ≤ u + r) : 2^s * (∑ i, φ k (p.x i - r)) ≤ A k u := by
  have h : 2^r * (∑ i, φ k (p.x i - r)) ≤ A k p.t := by
    rw [Finset.mul_sum]
    exact (Finset.sum_le_sum (fun _ _ => φ_sub _ _ _)).trans p.budget
  apply Nat.le_of_mul_le_mul_left _ (pow_pos r)
  rw [Nat.mul_left_comm]
  exact (Nat.mul_le_mul_left _ h).trans (A_compare hk hr ht)

end HellyGap.Many
