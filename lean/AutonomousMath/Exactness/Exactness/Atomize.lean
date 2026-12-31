import Exactness.Recover
import Mathlib.SetTheory.Cardinal.Order

namespace Exactness
open Classical Finset
noncomputable section

variable {X I : Type}
structure Row (I : Type) where
  weight : I → ℝ
  pos : ∀ i, 0 ≤ weight i
  total : HasSum weight 1

def Close (p q : Row I) (δ : ℝ) :=
  ∀ J : Finset I, ∑ i ∈ J, p.weight i ≤ (∑ i ∈ J, q.weight i) + δ

theorem atom_total [LinearOrder I] [IsWellOrder I (· < ·)] (μ : Charge X) (C : I → Set X)
    (i : I) (h : μ.mass (C i) = 1) : HasSum (atom μ C) 1 := by
  have sm := summable_of_sum_le (atom_nonneg μ C) (atom_sum_le μ C)
  have eq : ∑' j, atom μ C j = 1 := by
    apply le_antisymm (Real.tsum_le_of_sum_le (atom_nonneg μ C) (atom_sum_le μ C))
    rw [← h,← show cover C {i} = C i by ext; simp [cover]]
    exact recovered μ C i {i} (by simp) _ fun F _ =>
      sm.sum_le_tsum F (fun j _ => atom_nonneg μ C j)
  exact eq ▸ sm.hasSum

theorem atomize (C : I → Set X) (μ : I → Charge X) (h : ∀ i, (μ i).mass (C i) = 1) :
    ∃ p : I → Row I, (∀ i j, Disjoint (C i) (C j) → (p i).weight j = 0) ∧
      ∀ i j δ, (∀ A, (μ i).mass A ≤ (μ j).mass A + δ) → Close (p i) (p j) δ := by
  let ord : LinearOrder I := WellOrderingRel.isWellOrder.linearOrder
  let wo : IsWellOrder I (· < ·) := WellOrderingRel.isWellOrder
  refine ⟨fun i => ⟨atom (μ i) C,atom_nonneg _ _,atom_total _ _ i (h i)⟩,?_,?_⟩
  · intro i j dis
    apply le_antisymm _ (atom_nonneg _ _ _)
    apply (atom_le (μ i) C ∅ j).trans
    exact ((μ i).mono (show remnant C ∅ j ⊆ C j from fun _ a => a.1)).trans_eq
      ((μ i).off (h i) dis)
  exact fun i j _ e F => cut_le (μ i) (μ j) C F e

end
end Exactness
