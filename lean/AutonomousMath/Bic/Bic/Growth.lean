import Bic.ThickMatching
import Mathlib.Tactic.Positivity

/-! # A hierarchy of radii for a single contact with a parabola -/
noncomputable section
namespace Bic.Rank

/-- Exponent of the relative precision after adjoining m more pairs. -/
def exponent : ℕ → ℕ
  | 0 => 1
  | m+1 => 2 * exponent m + 1

lemma exponent_pos (n : ℕ) : 0 < exponent n := by
  cases n <;> simp [exponent]

lemma exponent_eq (n : ℕ) : exponent n + 1 = 2^(n+1) := by
  induction n with
  | zero => norm_num [exponent]
  | succ n ih => rw [exponent, pow_succ _ (n+1), ← ih]; omega

variable {X : Type*} [PseudoMetricSpace X] {L q e : ℝ} {m : ℕ}
variable {a b : ℝ → X} {u : ℝ}

/-- At each radius the central pair has a definite swap gain against
the pair with times shifted in opposite directions. -/
def Contact (a b : ℝ → X) (u L q e : ℝ) : Prop :=
  ∀ r : ℝ, 0 < r → r ≤ L*q / 8 →
    dist (a (u-r)) (a u) ≤ r + e ∧ dist (b (u+r)) (b u) ≤ r + e ∧
    512 * q * r^2 / L ≤ dist (a (u-r)) (b (u+r)) + dist (a u) (b u) -
      dist (a (u-r)) (b u) - dist (a u) (b (u+r)) + 2*e

lemma shrink (hq : 0 < q) (hq' : q ≤ 1/4) (m : ℕ) :
    8 * q ^ exponent (m+1) ≤ q ^ exponent m := by
  have hu : q ^ exponent m ≤ 1 := pow_le_one₀ hq.le (by linarith)
  have hu' : q ^ exponent m ≤ 1/4 := by
    exact le_trans (by simpa only [pow_one] using pow_le_pow_of_le_one hq.le (by linarith : q ≤ 1) (exponent_pos m)) hq'
  rw [exponent, pow_succ, mul_comm 2, pow_mul]
  nlinarith [mul_le_mul_of_nonneg_left hq' (sq_nonneg (q ^ exponent m)),
    pow_pos hq (exponent m)]

def Contact.block (h : Contact a b u L q e) (hL : 0 < L)
    (hq : 0 < q) (hq' : q ≤ 1/4)
    (hu : L*q ≤ dist (a u) (b u)) (hm : e ≤ L * q ^ exponent m) :
    Block (a u) (b u) (L * q ^ exponent m) m := by
  induction m with
  | zero => exact Block.start (by simpa [exponent] using hu)
  | succ m ih =>
    let s := L * q ^ exponent m
    let t := L * q ^ exponent (m+1)
    have hs : 0 < s := mul_pos hL (pow_pos hq _)
    have ht : 0 < t := mul_pos hL (pow_pos hq _)
    have hsize : 8*t ≤ s := by
      unfold t s
      linarith only [mul_le_mul_of_nonneg_left (shrink hq hq' m) hL.le]
    have he' : e ≤ t := hm
    have hm' : s ≤ L*q := by
      apply mul_le_mul_of_nonneg_left _ hL.le
      simpa only [pow_one] using
        pow_le_pow_of_le_one hq.le (by linarith : q ≤ 1) (exponent_pos m)
    obtain ⟨ha,hb,hg⟩ := h (s/8) (by linarith) (by linarith)
    have eq : 512 * q * (s/8)^2 / L = 8*t := by
      unfold s t
      rw [exponent, pow_succ q (2*exponent m), mul_comm 2 (exponent m), pow_mul]
      apply (div_eq_iff hL.ne').mpr
      ring
    refine (ih (show e ≤ s by linarith only [he',ht,hsize])).grow
      (a := a (u-s/8)) (b := b (u+s/8)) ht.le (by linarith only [ht,hsize]) ?_ ?_ ?_
    · linarith only [ha, he', hsize]
    · linarith only [hb, he', hsize]
    · linarith only [eq, hg, he', ht]

end Bic.Rank
