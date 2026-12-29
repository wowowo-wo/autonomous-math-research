import ShiftGraphs.LogBasic
import ShiftGraphs.Lower
import ShiftGraphs.Fixed
import ShiftGraphs.Finite

/-! # Finite palette comparison in iterated logarithms -/

namespace ShiftGraphs

variable {A : Type} {D : A → A → Prop} {n r C q a j : ℕ}

theorem Proper.palette (h : Proper D j q) {p : ℕ} (le : q ≤ p) :
    Proper D j p := by
  obtain ⟨c, hc⟩ := h
  exact ⟨fun x => Fin.castLE le (c x),
    fun x y hxy he => hc x y hxy (Fin.castLE_injective le he)⟩

private theorem div_shift {x y z : ℕ} (hj : 1 ≤ j) (h : x ≤ y + z * j) :
    x / j ≤ y / j + z := by
  apply (Nat.div_le_iff_le_mul hj).mpr
  rw [Nat.add_mul, Nat.mul_comm (y / j)]
  have := Nat.mod_lt y hj
  have := Nat.mod_add_div y j
  omega

/-- A bounded-diameter coloring gives a proper coloring for every jump length. -/
theorem lower_log [LinearOrder A] (hn : 20 * (r + 1) * (C + r) < n)
    (hj : 1 ≤ j) (jr : j ≤ r) (h : Colors D n r C q) :
    Proper D j (tower (n / j + logstar q + 10 * r + 20)) := by
  apply (lower hn hj jr h).palette
  apply le_tower_iff.mpr
  apply lspow.trans
  have hiter := lsiterate (k := (n - 1 + j - 1) / j) (x := 2 * j * q)
  have hmul := lsmul (x := 2 * j) (y := q)
  have := logstar_le (2 * j)
  have hceil : (n - 1 + j - 1) / j ≤ n / j + 1 :=
    div_shift hj (by rw [Nat.one_mul]; omega)
  omega

/-- The loss from trimming the ends of a window is at most 4r+1 tower levels. -/
theorem upper_log (hs : Serial D) (hr : 1 ≤ r) (hn : 20 * r < n)
    (h : ∀ j : ℕ, 1 ≤ j → j ≤ r → Proper D j (tower (a + n / j))) :
    Colors D n r (30 * r) (tower (a + 10 * r * r + 30)) := by
  let b := a + 4 * r + 1
  have hstep (j : ℕ) (hj : 1 ≤ j) : a + n / j ≤ b + (n - 1 - 4 * r) / j := by
    have : n / j ≤ (n - 1 - 4 * r) / j + (4 * r + 1) :=
      div_shift hj (by have := Nat.le_mul_of_pos_right (4 * r + 1) hj; omega)
    unfold b
    omega
  have hu := upper hs hr (show 4 ≤ b by unfold b; omega) hn
    (fun j hj jr => (h j hj jr).palette (tower_mono (hstep j hj)))
  apply hu.palette
  apply le_tower_iff.mpr
  apply lspow.trans
  have ht := lspow (x := tower b) (k := 2)
  rw [logstar_tower] at ht
  have := Nat.le_mul_of_pos_left r hr
  rw [Nat.mul_assoc 10]
  unfold b at *
  omega

/-- Largest excess of jump palette height over the available reduction rounds.
Natural subtraction truncates negative excesses to zero. -/
noncomputable def gap (P : ℕ → ℕ) (n r : ℕ) : ℕ :=
  (Finset.range r).sup fun i => logstar (P (i + 1)) - n / (i + 1)

variable {P : ℕ → ℕ}

theorem gap_le_iff :
    gap P n r ≤ a ↔ ∀ j : ℕ, 1 ≤ j → j ≤ r → logstar (P j) ≤ a + n / j := by
  rw [gap, Finset.sup_le_iff]
  constructor
  · intro h j hj jr
    cases j with
    | zero => omega
    | succ i => exact Nat.sub_le_iff_le_add.mp (h i (Finset.mem_range.mpr jr))
  · intro h i hi
    exact Nat.sub_le_iff_le_add.mpr (h (i + 1) (Nat.succ_pos _) (Finset.mem_range.mp hi))

/-- For minimum palette sizes P and q the two heights differ by a bounded
amount at fixed radius, uniformly in the alphabet and window length. -/
theorem palette_bounds [LinearOrder A] (hs : Serial D) (hr : 1 ≤ r)
    (hC : 30 * r ≤ C) (hn : 20 * (r + 1) * (C + r) < n)
    (hP : ∀ j : ℕ, 1 ≤ j → j ≤ r → Proper D j (P j) ∧ ∀ p, Proper D j p → P j ≤ p)
    (hq : Colors D n r C q ∧ ∀ p, Colors D n r C p → q ≤ p) :
    gap P n r - (10 * r + 20) ≤ logstar q ∧
      logstar q ≤ gap P n r + 10 * r * r + 30 := by
  constructor
  · apply Nat.sub_le_iff_le_add.mpr
    apply gap_le_iff.mpr
    intro j hj jr
    have := le_tower_iff.mp ((hP j hj jr).2 _ (lower_log hn hj jr hq.1))
    omega
  · have hlen : 20 * r < n := by
      rw [Nat.mul_assoc] at hn
      have := Nat.le_mul_of_pos_left (C + r) (show 0 < r + 1 by omega)
      omega
    apply le_tower_iff.mp
    apply hq.2
    apply Colors.diameter _ hC
    apply upper_log hs hr hlen
    intro j hj jr
    exact (hP j hj jr).1.palette (le_tower_iff.mpr (gap_le_iff.mp le_rfl j hj jr))

end ShiftGraphs
