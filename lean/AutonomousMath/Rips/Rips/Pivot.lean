import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Basic

namespace Rips
open Finset Classical
noncomputable section
variable {X : Type} [Fintype X] [Nonempty X]

def near (w : X → ℤ) (k : ℕ) : Finset X :=
  univ.filter fun x => ∀ y, w y ≤ w x + k

def lead (w : X → ℤ) (S : Finset X) : Prop :=
  ∀ x ∈ S, ∀ y ∉ S, w y < w x

omit [Fintype X] [Nonempty X] in
theorem unique_lead (w : X → ℤ) {S T : Finset X} (hs : lead w S)
    (ht : lead w T) (e : S.card = T.card) : S = T := by
  apply eq_of_subset_of_card_le _ e.ge
  intro x hx
  by_contra h
  have sub : T ⊆ S := by
    intro y hy
    by_contra g
    exact (hs x hx y g).not_ge (ht y hy x h).le
  exact h ((eq_of_subset_of_card_le sub e.le).symm ▸ hx)

theorem choose_set (w : X → ℤ) (k h : ℕ) (hh : h < (near w k).card) :
    ∃ S : Finset X, S.card = h ∧ S ⊆ near w k ∧
      ∃ z ∉ S, ∀ x, w x ≤ w z := by
  obtain ⟨z,_,hz⟩ := exists_max_image univ w univ_nonempty
  have hm (x) := hz x (mem_univ x)
  have hzn : z ∈ near w k := mem_filter.mpr ⟨mem_univ _, fun y => by have := hm y; omega⟩
  obtain ⟨S,hs,e⟩ := exists_subset_card_eq
    (show h ≤ ((near w k).erase z).card by rw [card_erase_of_mem hzn];omega)
  exact ⟨S,e,hs.trans (erase_subset _ _),z,fun hz => (mem_erase.mp (hs hz)).1 rfl,hm⟩

omit [Nonempty X] in
theorem shift_lead (w : X → ℤ) (k : ℕ) {S : Finset X} (hs : S ⊆ near w k)
    (a : X → ℕ) (ha : ∀ x ∈ S, 0 < a x) (hz : ∀ x ∉ S, a x = 0) :
    lead (fun x => w x + (a x : ℤ)*(k+1)) S := by
  intro x hx y hy
  dsimp only
  rw [hz y hy, Nat.cast_zero, zero_mul, add_zero]
  have ha' : (1:ℤ) ≤ a x := by exact_mod_cast ha x hx
  have hm := mul_le_mul_of_nonneg_right ha' (show 0 ≤ (k:ℤ)+1 by omega)
  rw [one_mul] at hm
  have ht := (mem_filter.mp (hs hx)).2 y
  omega

end
end Rips
