import RootedBallCounts.UpperMinorPadding
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Positivity

/-! The logarithmic estimate supplied by a sparse cut. The ambient order
N may exceed the number of vertices in the remaining large components. -/
namespace RootedBallCounts.Pieces
open Real SimpleGraph
noncomputable section
open scoped Classical

private theorem step {a n : ℕ} (hn : 2 ≤ n) (k : ℕ) (h : a ≤ n^k) : a+1 ≤ n^(k+1) := by
  rw [pow_succ]
  have p : 1 ≤ n^k := one_le_pow₀ (by omega)
  exact (Nat.add_le_add h p).trans (by rw [← mul_two]; exact Nat.mul_le_mul_left _ hn)

theorem count_log {a b k n d N : ℕ} (hn : 2 ≤ N) (nn : n ≤ N) (dn : d ≤ N) (bn : b ≤ N)
    (bound : a ≤ (d*n+1)^b * ((b*(n*n)+1)^k * (b*n*(b*n)+1)^k)) :
    log (max 1 (a:ℝ)) ≤ (3*(b:ℝ) + 9*k)*log N := by
  have h1 := step hn 2 (show d*n ≤ N^2 by rw [pow_two]; exact Nat.mul_le_mul dn nn)
  have h2 := step hn 3 (show b*(n*n) ≤ N^3 by
    rw [show N^3 = N*(N*N) by ring]; exact Nat.mul_le_mul bn (Nat.mul_le_mul nn nn))
  have h3 := step hn 4 (show b*n*(b*n) ≤ N^4 by
    rw [show N^4 = N*N*(N*N) by ring]
    exact Nat.mul_le_mul (Nat.mul_le_mul bn nn) (Nat.mul_le_mul bn nn))
  have le : a ≤ N^(3*b+9*k) := by
    apply bound.trans
    rw [show 3*b+9*k = (2+1)*b+((3+1)*k+(4+1)*k) by ring,
      pow_add,pow_add,pow_mul,pow_mul,pow_mul]
    exact Nat.mul_le_mul (Nat.pow_le_pow_left h1 _) (Nat.mul_le_mul
      (Nat.pow_le_pow_left h2 _) (Nat.pow_le_pow_left h3 _))
  have hN : (1:ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have logle := log_le_log (lt_of_lt_of_le zero_lt_one (le_max_left (1:ℝ) a))
    (max_le (one_le_pow₀ hN (n := 3*b+9*k)) (by exact_mod_cast le))
  rw [log_pow] at logle
  push_cast at logle
  exact logle

variable {V X D : Type*} [Fintype V] [Fintype X] [Fintype D]
variable {R N : ℕ} {A B : ℝ}

/-- The input A bounds directed edges per vertex, and B/R the probability
that any fixed edge is cut. The estimate is uniform in maximum degree. -/
theorem sparse_estimate [Nonempty V] (E : X → SimpleGraph V)
    (distinct : ∀ i j, Nonempty (E i ≃g E j) → i = j)
    (K : D → SimpleGraph V) (U : D → Set V) (allow : ∀ i, Allowed (E i) R K U)
    (rp : 0 < R) (rn : R ≤ N) (hn : 2 ≤ N)
    (nn : Fintype.card V ≤ N) (dn : Fintype.card D ≤ N)
    (big : ∀ i, substantial (E i) R) (a : 0 ≤ A) (b : 0 ≤ B)
    (pads : ∀ i, Nonempty (Padding (E i) R (B/R)))
    (sparse : ∀ i, ((arcs (E i)).card : ℝ) ≤ A * N) :
    log (max 1 (Fintype.card X : ℝ)) ≤ (12*A*B + 15)*((N:ℝ)/R)*log N := by
  let x := (N:ℝ)/R
  let k := ⌈A*B*x⌉₊
  let l := min (Fintype.card V) (k + Fintype.card V / R)
  have hr : (0:ℝ) < R := Nat.cast_pos.mpr rp
  have hx : 1 ≤ x := (one_le_div hr).mpr (Nat.cast_le.mpr rn)
  have cuts (i : X) : ((arcs (E i)).card : ℝ) * (B/R) ≤ k := by
    apply (mul_le_mul_of_nonneg_right (sparse i) (by positivity : 0 ≤ B/R)).trans
    rw [show A*N*(B/R) = A*B*x by unfold x; ring]
    exact Nat.le_ceil _
  have bd := padded_dictionary E distinct K U allow rp big pads cuts l le_rfl
  have base := count_log hn nn dn ((min_le_left _ _).trans nn) bd
  have kl : (k:ℝ) ≤ A*B*x+1 := (Nat.ceil_lt_add_one
    (mul_nonneg (mul_nonneg a b) (zero_le_one.trans hx))).le
  have ll : (l:ℝ) ≤ k+x := by
    have le : l ≤ k + Fintype.card V / R := min_le_right _ _
    have cast := (Nat.cast_le (α := ℝ)).mpr le
    rw [Nat.cast_add] at cast
    exact cast.trans (add_le_add le_rfl (Nat.cast_div_le.trans
      (div_le_div_of_nonneg_right (Nat.cast_le.mpr nn) hr.le)))
  apply base.trans
  apply mul_le_mul_of_nonneg_right _ (log_nonneg (by exact_mod_cast (show 1 ≤ N by omega)))
  change 3*(l:ℝ) + 9*k ≤ (12*A*B+15)*x
  linarith only [hx,kl,ll]

end
end RootedBallCounts.Pieces
