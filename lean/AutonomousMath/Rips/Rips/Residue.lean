import Rips.Split
import Rips.Budget

namespace Rips
open Finset Classical
noncomputable section
variable {m L : ℕ} {r : Fin m → ℝ}

def remCost (L : ℕ) (r : Fin m → ℝ) (S : Finset (Fin m)) (i t : Fin m) :=
  ∑ j ∈ S.filter (fun j => t ≤ j), prob L (r j) (r i)

theorem rem_nn (pos : ∀ i, 0 < r i) (hl : 1 ≤ L) (S : Finset (Fin m)) (i t : Fin m) :
    0 ≤ remCost L r S i t :=
  sum_nonneg fun j _ => prob_nn _ _ _ hl (pos j) (pos i)

theorem rem_le (pos : ∀ i, 0 < r i) (hl : 1 ≤ L) (S : Finset (Fin m)) (i t : Fin m) :
    remCost L r S i t ≤ total L r i t :=
  sum_le_sum_of_subset_of_nonneg (filter_subset_filter _ (subset_univ _))
    (fun j _ _ => prob_nn _ _ _ hl (pos j) (pos i))

theorem rem_erase (L : ℕ) (r : Fin m → ℝ) (S : Finset (Fin m)) (i t a : Fin m)
    (ha : a ∈ S) (ht : t ≤ a) :
    remCost L r (S.erase a) i t + prob L (r a) (r i) = remCost L r S i t := by
  unfold remCost
  rw [filter_erase]
  exact sum_erase_add _ _ (mem_filter.mpr ⟨ha,ht⟩)

theorem rem_last (L : ℕ) (r : Fin m → ℝ) (S : Finset (Fin m)) (i a : Fin m)
    (hmax : ∀ j ∈ S, j ≤ a) : env 8 (remCost L r (S.erase a) i a) = 8 := by
  have ht : ((S.erase a).filter fun j => a ≤ j) = ∅ := by
    apply eq_empty_of_forall_notMem
    intro j hj
    obtain ⟨h,h'⟩ := mem_filter.mp hj
    obtain ⟨ne,hs⟩ := mem_erase.mp h
    exact ne (le_antisymm (hmax j hs) h')
  simp [remCost,ht,env]

end
end Rips
