import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Set.Pairwise.Basic

/-! Incidence conditions on the labels of a product of Kneser graphs. -/

namespace Multicoloring.Kneser

structure Design (Ω ι : Type) [DecidableEq Ω] (r : ℕ) where
  labels : ι → Finset Ω
  realize : ∀ (t : ι) (J : Finset Ω), J ⊆ labels t → ∃ s, labels s ∩ labels t = J
  avoid : ∀ (t u : ι) (a : Ω), a ∈ labels t → a ∉ labels u →
    ∃ s, labels s ∩ labels t = {a} ∧ Disjoint (labels s) (labels u)
  mate : ∀ (t s s' : ι), labels s ∩ labels t = labels s' ∩ labels t →
    ∃ u, Disjoint (labels s) (labels u) ∧ Disjoint (labels s') (labels u) ∧
      labels t ⊆ labels s ∪ labels u ∧ labels t ⊆ labels s' ∪ labels u
  split : ∀ (t : ι) (J L : Finset Ω), J ⊆ labels t → L ⊆ labels t → Disjoint J L →
    ∃ s u, labels s ∩ labels t = J ∧ labels u ∩ labels t = L ∧ Disjoint (labels s) (labels u)
  cover : ∀ (s u : ι), Disjoint (labels s) (labels u) →
    ∃ C : Finset ι, C.card = r ∧ (↑C : Set ι).Pairwise (fun i j => Disjoint (labels i) (labels j)) ∧
      s ∈ C ∧ u ∈ C ∧ ∀ a, ∃ i ∈ C, a ∈ labels i
  ne : ∀ s, (labels s).Nonempty
  separate : ∀ (a b : Ω), a ≠ b → ∃ t, a ∈ labels t ∧ b ∉ labels t
  repartition : ∀ s u t, Disjoint (labels s) (labels u) →
    ∃ v w, Disjoint (labels v) (labels w) ∧ labels v ∪ labels w = labels s ∪ labels u ∧
      Disjoint (labels w) (labels t)

end Multicoloring.Kneser
