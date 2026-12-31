import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Nat.Log
import RootedBallCounts.LowerWindows

/-! Uniform lower estimates in integer powers. All logarithms in this file
are floor logarithms in base two. -/

namespace RootedBallCounts.Caterpillar

private theorem half_pow (m : ℕ) : (m/2 + 1)^m ≤ m.factorial^2 := by
  have hh : (m/2 + 1)^(m-m/2) ≤ m.factorial := by
    calc
      _ ≤ (m/2).factorial * (m/2 + 1)^(m-m/2) :=
        Nat.le_mul_of_pos_left _ (Nat.factorial_pos _)
      _ ≤ (m/2 + (m-m/2)).factorial := Nat.factorial_mul_pow_le_factorial
      _ = m.factorial := by rw [show m/2 + (m-m/2) = m by omega]
  calc
    _ ≤ (m/2 + 1)^((m-m/2)*2) := Nat.pow_le_pow_right (by omega) (by omega)
    _ ≤ _ := by rw [Nat.pow_mul]; exact Nat.pow_le_pow_left hh 2

private theorem absorb {x y n : ℕ} (hy : 0 < y) (h₁ : y^2 ≤ n) (h₂ : n ≤ y*x) :
    n ≤ x^2 := by
  rw [Nat.pow_two] at h₁ ⊢
  exact h₂.trans (Nat.mul_le_mul_right x (Nat.le_of_mul_le_mul_left (h₁.trans h₂) hy))

private theorem width_le (R p : ℕ) : width R p ≤ (p+11)*(R+1) := by
  unfold width
  rw [Nat.mul_add, Nat.mul_one, Nat.add_mul]
  omega

private theorem block_estimate {n m p R : ℕ}
    (h : n ≤ 4 * m * width R p) (hs : (8*(p+11))^2 ≤ n) :
    n^m ≤ (m.factorial * (R+1)^m)^4 := by
  have hh : n ≤ (8*(p+11))*((m/2+1)*(R+1)) := by
    calc
      n ≤ 4*m*width R p := h
      _ ≤ (8*(m/2+1))*((p+11)*(R+1)) :=
        Nat.mul_le_mul (by omega) (width_le _ _)
      _ = _ := by ac_rfl
  have hb := absorb (by omega) hs hh
  have hv : ((m/2+1)*(R+1))^m ≤ (m.factorial * (R+1)^m)^2 := by
    rw [Nat.mul_pow, Nat.mul_pow]
    exact Nat.mul_le_mul (half_pow m)
      (Nat.le_mul_of_pos_right _ (Nat.pow_pos (by omega)) |>.trans_eq (Nat.pow_two _).symm)
  calc
    n^m ≤ (((m/2+1)*(R+1))^2)^m := Nat.pow_le_pow_left hb m
    _ = (((m/2+1)*(R+1))^m)^2 := by rw [← Nat.pow_mul, Nat.mul_comm 2 m, Nat.pow_mul]
    _ ≤ ((m.factorial * (R+1)^m)^2)^2 := Nat.pow_le_pow_left hv 2
    _ = _ := (Nat.pow_mul _ 2 2).symm

theorem total_estimate {n m p R : ℕ} (h : n ≤ 4 * m * width R p)
    (hs : (8*(p+11))^2 ≤ n) : n^n ≤ (m.factorial * (R+1)^m)^(16 * width R p) := by
  have hn : n > 0 := Nat.lt_of_lt_of_le (Nat.pow_pos (by omega)) hs
  calc
    n^n ≤ n^(m * (4 * width R p)) :=
      Nat.pow_le_pow_right hn (h.trans_eq (by ac_rfl))
    _ = (n^m)^(4 * width R p) := Nat.pow_mul _ _ _
    _ ≤ ((m.factorial * (R+1)^m)^4)^(4 * width R p) :=
      Nat.pow_le_pow_left (block_estimate h hs) _
    _ = _ := by rw [← Nat.pow_mul, ← Nat.mul_assoc]


private theorem square_step (u : ℕ) (hu : 24 ≤ u) :
    (u+8)^2 ≤ u^2 * 2 := by
  have h := Nat.mul_le_mul_right u hu
  rw [Nat.pow_two, Nat.pow_two, Nat.mul_add, Nat.add_mul, Nat.add_mul]
  omega

private theorem log_scale (a : ℕ) (ha : 20 ≤ a) :
    (8*(a+12))^2 ≤ 2^a := by
  induction a, ha using Nat.le_induction with
  | base => decide
  | succ a ha ih =>
    rw [Nat.pow_succ, show 8*(a+1+12) = 8*(a+12)+8 by omega]
    exact (square_step _ (by omega)).trans (Nat.mul_le_mul_right _ ih)

/-- Integer parameters for a uniform range of radii. The estimate on the
last line is equivalent to a lower bound on the logarithm of the count. -/
theorem parameters {n R : ℕ} (hn : 2^20 ≤ n) (hr : 32*R ≤ n) :
    ∃ m p : ℕ, 1 ≤ m ∧ 2*(m * width R p) ≤ n ∧ m ≤ 2^p ∧
      p = Nat.log 2 n + 1 ∧ n^n ≤ (m.factorial * (R+1)^m)^(16 * width R p) := by
  let p := Nat.log 2 n + 1
  let B := width R p
  let m := n / (2*B)
  have hn' : n ≠ 0 := by omega
  have hs : (8*(p+11))^2 ≤ n :=
    (log_scale _ (Nat.le_log_of_pow_le (by decide) hn)).trans (Nat.pow_log_le_self _ hn')
  have hp : 8*(p+11) ≤ n := by
    rw [Nat.pow_two] at hs
    exact (Nat.le_mul_of_pos_right _ (by omega : 0 < 8*(p+11))).trans hs
  have hw : B = 9*R + p + 2 := rfl
  have hB : 0 < 2*B := by omega
  have hm : 1 ≤ m := (Nat.le_div_iff_mul_le hB).mpr (by omega)
  have h₂ : 2*(m*B) ≤ n := by
    rw [show 2*(m*B) = 2*B*m by ac_rfl]
    exact Nat.mul_div_le _ _
  have h₃ : m ≤ 2^p := by
    have hmn : m ≤ n := Nat.div_le_self _ _
    exact hmn.trans (Nat.lt_pow_succ_log_self (by decide : 1 < 2) n).le
  have h₄ : n ≤ 4*m*B := by
    have hh : n < 2*B*(m+1) := Nat.lt_mul_div_succ _ hB
    calc
      n ≤ 2*B*(m+1) := hh.le
      _ ≤ 2*B*(2*m) := Nat.mul_le_mul_left _ (by omega)
      _ = (2*2)*m*B := by ac_rfl
      _ = 4*m*B := rfl
  exact ⟨m,p,hm,h₂,h₃,rfl,total_estimate h₄ hs⟩

end RootedBallCounts.Caterpillar
