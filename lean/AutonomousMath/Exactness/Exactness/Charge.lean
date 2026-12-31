import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Data.Finset.Max

namespace Exactness
open Classical Finset
noncomputable section

structure Charge (X : Type) where
  mass : Set X → ℝ
  pos : ∀ A, 0 ≤ mass A
  all : mass Set.univ = 1
  add : ∀ A B, Disjoint A B → mass (A ∪ B) = mass A + mass B

variable {X : Type} (μ : Charge X)

theorem Charge.empty : μ.mass ∅ = 0 := by
  have h := μ.add ∅ ∅ (by simp)
  rw [Set.union_empty] at h
  linarith

theorem Charge.incr (A B : Set X) :
    μ.mass (A ∪ B) = μ.mass A + μ.mass (B \ A) := by
  rw [← μ.add _ _ (by exact Set.disjoint_sdiff_right)]
  congr 1
  ext x
  simp only [Set.mem_union,Set.mem_sdiff]
  tauto

theorem Charge.mono {A B : Set X} (h : A ⊆ B) : μ.mass A ≤ μ.mass B := by
  have e := μ.incr A B
  rw [Set.union_eq_self_of_subset_left h] at e
  linarith [μ.pos (B \ A)]

theorem Charge.le_one (A : Set X) : μ.mass A ≤ 1 :=
  (μ.mono (Set.subset_univ A)).trans_eq μ.all

theorem Charge.off {A B : Set X} (h : μ.mass A = 1) (dis : Disjoint A B) :
    μ.mass B = 0 := by
  have e := μ.le_one (A ∪ B)
  rw [μ.add A B dis,h] at e
  linarith [μ.pos B]

end
end Exactness
