import MergeRanks.Basic

/-!
# Counting the components outside a chosen sample

The smallest of the selected component sizes controls the total size of
the remaining components. The rank gap forces the selected components
to use all but two places in the sample.
-/

namespace MergeRanks

theorem small_mass {u k p : ℕ} (hu : 2 ≤ u) (hk : 3 ≤ k)
    (h : (u - 1) * p ≤ k - 3) : p ≤ (k - 3) / (u - 1) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
  simp only [Nat.add_sub_cancel_left] at h ⊢
  apply (Nat.le_div_iff_mul_le (by omega : 0 < u - 1)).mpr
  rwa [Nat.mul_comm]

theorem counts {n k a s m u v b p : ℕ} (hk : 3 ≤ k) (hn : 2 * k ≤ n + 1)
    (ha : 1 ≤ a) (has : a ≤ s) (hu : 2 ≤ u) (hb : u ≤ b) (hv : b < v)
    (hm : s + m < k) (hl : (u - 1) * p ≤ m) (ht : n ≤ a + s + m + (b - u) * p)
    (hgap : 2 * k + (v - 2 * u) * ((k - 3) / (u - 1)) ≤ n + 1) :
    a = 1 ∧ s = 1 ∧ m = k - 2 ∧ (k - 3) / (u - 1) < p := by
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hn
  rw [hd, Nat.add_le_add_iff_left] at hgap
  have outside : b - u ≤ (u - 1) + (v - 2 * u) := by omega
  have bound := Nat.mul_le_mul_right p outside
  rw [Nat.add_mul] at bound
  have large : (k - 3) / (u - 1) < p := by
    by_contra! hp
    have := Nat.mul_le_mul_left (v - 2 * u) hp
    omega
  have full : k - 3 < (u - 1) * p :=
    lt_of_not_ge fun h => (not_le_of_gt large) (small_mass hu hk h)
  omega

end MergeRanks
