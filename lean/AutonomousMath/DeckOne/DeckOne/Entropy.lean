import DeckOne.Mode
import DeckOne.Loss
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp

/-! Passing from the binomial power to binary entropy. Logarithms are natural. -/
namespace DeckOne
open Real
noncomputable section

def binary (p : ℝ) : ℝ := -(p * log p + (1-p) * log (1-p))

def ideal (m k : ℕ) : ℝ := (m : ℝ)^2 * binary (k / (m : ℝ))

variable {m k : ℕ}

theorem ideal_eq (hp : 1 ≤ k) (hs : 2*k ≤ m) :
    ideal m k = m * ((m:ℝ) * log m - k * log k - ((m-k : ℕ) : ℝ) * log (m-k : ℕ)) := by
  have p : (0:ℝ) < m := Nat.cast_pos.mpr (by omega)
  have a : (0:ℝ) < k := Nat.cast_pos.mpr hp
  have c : (0:ℝ) < (m-k : ℕ) := Nat.cast_pos.mpr (by omega)
  have e : 1 - (k:ℝ)/m = ((m-k : ℕ):ℝ)/m := by
    rw [Nat.cast_sub (by omega : k ≤ m),sub_div,div_self p.ne']
  unfold ideal binary
  rw [e,log_div a.ne' p.ne',log_div c.ne' p.ne']
  rw [Nat.cast_sub (by omega : k ≤ m)]
  field_simp
  ring

theorem ideal_bracket (hp : 1 ≤ k) (hs : 2*k ≤ m) :
    log (base m k) ≤ ideal m k ∧
    ideal m k ≤ log (base m k) + m * log ((4*k+2 : ℕ):ℝ) := by
  have a : 0 < m := by omega
  have b : 0 < m-k := by omega
  have c : 0 < m.choose k := Nat.choose_pos (by omega)
  obtain ⟨u,v⟩ := mode_entropy hp hs
  have w : 0 < m.choose k * k^k * (m-k)^(m-k) :=
    Nat.mul_pos (Nat.mul_pos c (Nat.pow_pos hp)) (Nat.pow_pos b)
  have l := log_le_log (Nat.cast_pos.mpr w) (Nat.cast_le.mpr u)
  have r := log_le_log (Nat.cast_pos.mpr (Nat.pow_pos a)) (Nat.cast_le.mpr v)
  simp only [Nat.cast_mul,Nat.cast_pow] at l r
  rw [log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity),
    log_pow,log_pow,log_pow] at l
  rw [log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity),
    log_mul (by positivity) (by positivity),log_pow,log_pow,log_pow] at r
  rw [ideal_eq hp hs,base,Nat.cast_pow,log_pow]
  have h : (0:ℝ) ≤ m := Nat.cast_nonneg _
  constructor
  · exact mul_le_mul_of_nonneg_left (by linarith only [l]) h
  · rw [← mul_add]
    apply mul_le_mul_of_nonneg_left _ h
    simpa only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] using
      (show m * log (m : ℝ) - k * log k - ((m-k : ℕ):ℝ) * log (m-k : ℕ) ≤
        log (m.choose k) + log (4 * (k:ℝ)+2) from by
          push_cast at r
          linarith only [r])

end
end DeckOne
