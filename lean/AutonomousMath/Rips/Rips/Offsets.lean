import Rips.Decode
import Rips.Heights
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Finset.Sigma

namespace Rips
open Finset Classical
noncomputable section
variable {X : Type} [Fintype X]

def offsets (S : Finset X) (B : ℕ) : Finset (X → ℕ) :=
  Fintype.piFinset fun x => if x ∈ S then Icc 1 B else {0}

theorem offsets_card (S : Finset X) (B : ℕ) : (offsets S B).card = B^S.card := by
  rw [offsets,Fintype.card_piFinset]
  simp only [apply_ite Finset.card,Nat.card_Icc,card_singleton,Nat.add_sub_cancel]
  rw [← prod_filter]
  simp

theorem offsets_mem {S : Finset X} {B : ℕ} {f : X → ℕ} (h : f ∈ offsets S B) :
    (∀ x ∈ S, 0 < f x) ∧ (∀ x ∉ S, f x = 0) ∧ (∀ x, f x ≤ B) := by
  have t := Fintype.mem_piFinset.mp h
  refine ⟨fun x hx => ?_,fun x hx => ?_,fun x => ?_⟩
  · exact (mem_Icc.mp (by simpa [hx] using t x : f x ∈ Icc 1 B)).1
  · simpa [hx] using t x
  by_cases hx : x ∈ S
  · exact (mem_Icc.mp (by simpa [hx] using t x : f x ∈ Icc 1 B)).2
  simp [show f x = 0 by simpa [hx] using t x]

theorem weight_nonneg (M : ℕ) (a : X → ℕ) : 0 ≤ weight M a :=
  prod_nonneg fun _ _ => by positivity

end
end Rips
