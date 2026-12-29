import IntervalLink.CutPack

/-! # A geometric grid and the sum of the packing charges -/

noncomputable section

namespace IntervalLink.Cut

open Finset

variable {V : Type*} {d : V → V → ℝ} {S A : Finset V} {t z r : ℝ}

def budget (d : V → V → ℝ) (S : Finset V) (z t : ℝ) : ℕ :=
  capacity d S (z * t / 3) - capacity d S (20 * t)

theorem charge [DecidableEq V] (hd : Metric d) (ht : 0 < t) (hz : 0 < z) (hz' : z ≤ 1)
    (ha : A ⊆ S) (hs : Separated d (z * t) A)
    (hw : ∀ x ∈ A, ∃ y ∈ S, z * t < d x y ∧ d x y ≤ 8 * t) :
    A.card ≤ 2 * budget d S z t := by
  have h := mul_le_mul_of_nonneg_right hz' ht.le
  have hc := pack_bound hd (mul_pos hz ht) (show z * t ≤ 8 * t by linarith) ha hs hw
  have hh := antitone_capacity d S (show 2 * (8 * t) + 4 * (z * t) / 3 ≤ 20 * t by linarith)
  unfold budget
  omega

def grid (r z : ℝ) (j : ℕ) : ℝ := r * (1 + z) ^ j

theorem grid_pos (hr : 0 < r) (hz : 0 < z) (j : ℕ) : 0 < grid r z j :=
  mul_pos hr (pow_pos (by linarith) _)

theorem grid_succ (r z : ℝ) (j : ℕ) : grid r z (j + 1) = grid r z j * (1 + z) := by
  simp only [grid, pow_succ, mul_assoc]

/-- Number of grid steps needed to pass from the fine radius to the coarse one. -/
def window (z : ℝ) : ℕ := ⌈Real.log (60 / z) / Real.log (1 + z)⌉₊

theorem ceil_pow {x p : ℝ} (hx : 0 < x) (hp : 1 < p) :
    x ≤ p ^ ⌈Real.log x / Real.log p⌉₊ := by
  rw [← Real.log_le_log_iff hx (pow_pos (by linarith) _), Real.log_pow]
  exact (div_le_iff₀ (Real.log_pos hp)).mp (Nat.le_ceil _)

private theorem telescope (f g : ℕ → ℕ) (L m n : ℕ) (hf : ∀ i, f i ≤ m)
    (hg : ∀ i, g i + f (L + i) ≤ f i) : ∑ i ∈ range n, g i ≤ L * m := by
  have h := sum_le_sum (s := range n) (fun i _ => hg i)
  rw [sum_add_distrib] at h
  have hshift := sum_range_add f L n
  rw [Nat.add_comm L n, sum_range_add] at hshift
  have hstart : ∑ i ∈ range L, f i ≤ L * m := by
    simpa using sum_le_card_nsmul (range L) f m (fun i _ => hf i)
  omega

theorem sum_budget (d : V → V → ℝ) (S : Finset V) (hr : 0 < r)
    (hz : 0 < z) (hz' : z ≤ 1) (n : ℕ) :
    ∑ i ∈ range n, budget d S z (grid r z (i + 1)) ≤ window z * S.card := by
  let f := fun i => capacity d S (z * grid r z (i + 1) / 3)
  apply telescope f _ _ _ _ (fun _ => capacity_le _ _ _)
  intro i
  have ht := grid_pos hr hz (i + 1)
  have hlo := antitone_capacity d S
    (show z * grid r z (i + 1) / 3 ≤ 20 * grid r z (i + 1) by
      linarith [mul_le_mul_of_nonneg_right hz' ht.le])
  have hhi := antitone_capacity d S
    (show 20 * grid r z (i + 1) ≤ z * grid r z (window z + i + 1) / 3 by
      have hw : 60 / z ≤ (1 + z) ^ window z :=
        ceil_pow (div_pos (by norm_num) hz) (by linarith)
      have hmul := mul_le_mul_of_nonneg_right ((div_le_iff₀ hz).mp hw) ht.le
      unfold grid at hmul ⊢
      rw [Nat.add_assoc, pow_add _ (window z) (i + 1)]
      linarith only [hmul])
  unfold f budget
  omega

end IntervalLink.Cut
