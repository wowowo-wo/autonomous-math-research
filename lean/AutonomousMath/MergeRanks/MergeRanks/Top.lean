import MergeRanks.Mass
import MergeRanks.Numbers

/-! The largest components away from a prescribed vertex exhaust
all but two places in a sample. One further component still exceeds
the size threshold set by the rank gap. -/

namespace MergeRanks
open Finset

theorem large_piece {V : Type*} [DecidableEq V] [Fintype V] {W : Finset V}
    {f : V → V} {y : V} {a u v k : ℕ} (hy : y ∈ W) (ha : 1 ≤ a)
    (ht : a + W.card = Fintype.card V) (has : a ≤ mass W f (f y))
    (hk : 3 ≤ k) (hn : 2 * k ≤ Fintype.card V + 1) (hu : 2 ≤ u)
    (hb : u < (W.image f).card) (hv : (W.image f).card < v)
    (hgap : 2 * k + (v - 2 * u) * ((k - 3) / (u - 1)) ≤ Fintype.card V + 1)
    (hsmall : ∀ C ⊆ W.image f, f y ∈ C → C.card = u → (chunk W f C).card < k) :
    a = 1 ∧ ∃ C ⊆ W.image f, f y ∉ C ∧ C.card = u - 1 ∧ (chunk W f C).card = k - 2 ∧
      ∃ z ∈ W.image f, z ∉ C ∧ (k - 3) / (u - 1) < mass W f z := by
  have fy := mem_image_of_mem f hy
  have nc := card_erase_add_one fy
  have enough : u - 1 < ((W.image f).erase (f y)).card := by omega
  obtain ⟨C, ce, cu, z, hz, lower, upper⟩ := mass_top (mass W f) enough
  have cw := ce.trans (erase_subset _ _)
  have ny : f y ∉ C := fun h => (mem_erase.mp (ce h)).1 rfl
  have small := hsmall (insert (f y) C) (insert_subset fy cw)
    (mem_insert_self _ _) (by rw [card_insert_of_notMem ny]; omega)
  rw [chunk_count, sum_insert ny] at small
  have rest : ((W.image f).erase (f y)).card - (u - 1) = (W.image f).card - u := by
    omega
  rw [rest] at upper
  have total := (add_sum_erase _ (mass W f) fy).trans (sum_mass W f)
  have bound : Fintype.card V ≤ a + mass W f (f y) + C.sum (mass W f) +
      ((W.image f).card - u) * mass W f z := by
    rw [← ht, ← total, ← Nat.add_assoc, Nat.add_assoc (a + mass W f (f y))]
    exact Nat.add_le_add_left upper _
  obtain ⟨one, _, size, large⟩ := counts hk hn ha has hu hb.le hv small lower bound hgap
  obtain ⟨ze, nz⟩ := mem_sdiff.mp hz
  exact ⟨one, C, cw, ny, cu, (chunk_count W f C).trans size, z, mem_of_mem_erase ze, nz, large⟩

end MergeRanks
