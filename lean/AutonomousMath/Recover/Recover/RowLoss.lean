import Recover.Predictor

/-! # A stopped estimate for one row -/
namespace Recover
open Finset Real
open scoped Classical
variable {X : Type} [Fintype X]

noncomputable def loss (d : Table X) (x : X) (v : X → ℝ) (y : X) : ℝ :=
  if v y = d x y then 0 else 1

omit [Fintype X] in
theorem exp_loss (d : Table X) (x : X) (v : X → ℝ) (y : X) :
    exp (-loss d x v y) ≤ 1 - loss d x v y / 2 := by
  have h := Real.add_one_le_exp 1
  unfold loss
  split
  · simp
  · rw [Real.exp_neg]
    exact (inv_le_comm₀ (exp_pos _) (by norm_num)).mpr (by norm_num; linarith)

noncomputable def rowExp (E m n : ℝ) := exp (E / (2*n) - m)

theorem row_sum (d : Table X) (x : X) (v : X → ℝ) (E m : ℝ)
    (hn : 0 < (Fintype.card X:ℝ)) :
    ∑ y, rowExp (E + err d x v) (m + loss d x v y) (Fintype.card X) ≤
      (Fintype.card X:ℝ) * rowExp E m (Fintype.card X) := by
  let n : ℝ := Fintype.card X
  have hn' : 0 < n := hn
  have a : ∑ y, (1 - loss d x v y / 2) = n - err d x v / 2 := by
    rw [sum_sub_distrib, ← sum_div]
    simp [n, loss, err]
  have s : ∑ y, exp (-loss d x v y) ≤ n * exp (-(err d x v / (2*n))) := by
    refine (sum_le_sum (fun y _ => exp_loss d x v y)).trans ?_
    rw [a]
    refine le_trans (b := n * (-(err d x v / (2*n)) + 1)) ?_
      (mul_le_mul_of_nonneg_left (add_one_le_exp _) hn'.le)
    exact le_of_eq (by field_simp; ring)
  let z := (E + err d x v) / (2*n) - m
  calc
    _ = exp z * ∑ y, exp (-loss d x v y) := by
      rw [mul_sum]
      refine sum_congr rfl fun y _ => ?_
      rw [← exp_add]
      unfold rowExp
      congr 1
      dsimp [z,n]
      ring
    _ ≤ exp z * (n * exp (-(err d x v / (2*n)))) :=
      mul_le_mul_of_nonneg_left s (exp_pos _).le
    _ = _ := by
      rw [mul_left_comm, ← exp_add]
      unfold rowExp
      congr 2
      dsimp [z,n]
      ring

theorem stop_loss {E n : ℝ} {m t D : ℕ} (hn : 0 < n) (hD : 0 < D)
    (ht : t = D*(1+m)) :
    E ≤ t * (2*n/D * (1 + rowExp E m n)) := by
  have hd : (0:ℝ) < D := by exact_mod_cast hD
  have u := add_one_le_exp (E / (2*n) - (m:ℝ))
  have l : E/(2*n) ≤ (1+m:ℝ) * (1+rowExp E m n) := by
    unfold rowExp
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) m) (exp_pos (E/(2*n)-m)).le]
  have := (div_le_iff₀ (by positivity : 0 < 2*n)).mp l
  rw [ht, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  convert this using 1
  field_simp

end Recover
