import Rips.Filtration
import Rips.Last

namespace Rips
open Classical Finset
variable {X : Type} {m : ℕ}

def Touch (A : Finset (Finset X)) (f g : X → X) :=
  ∀ s ∈ A, s.image f ∪ s.image g ∈ A

variable [Fintype X] [MetricSpace X] {π : Fin m → X → X} {r : Fin m → ℝ}

theorem F_chain (hlate : ∀ i j, i ≤ j → ∀ x, π j (π i x) = π j x)
    (hearly : ∀ i j, i ≤ j → ∀ x, π i (π j x) = π j x)
    (pos : ∀ i, 0 < r i) (strict : StrictMono r) (t : ℝ) :
    Relation.ReflTransGen (Touch (F π r t)) id (proj π r t) := by
  cases h : last r t with
  | none =>
    rw [proj_none π r t h]
  | some i =>
    rw [proj_some π r t i h]
    have le := ((last_some r t i).mp h).1
    clear h
    induction i using WellFoundedLT.induction with
    | ind i ih =>
      refine Relation.ReflTransGen.tail ?_ (show Touch (F π r t) (pre π i) (π i) from
        F_contiguous hlate hearly pos strict.monotone t i le)
      unfold pre
      split
      · exact .refl
      · rename_i e
        let j : Fin m := ⟨i.val-1,by omega⟩
        have lt : j < i := by change i.val-1 < i.val; omega
        exact ih j lt ((strict lt).le.trans le)

theorem F_nonempty {t : ℝ} (s : Finset X) (hs : s ∈ F π r t) : s.Nonempty := by
  rcases mem_union.mp hs with a|a
  · obtain ⟨x,_,rfl⟩ := mem_image.mp a
    exact singleton_nonempty _
  obtain ⟨i,_,e⟩ := mem_biUnion.mp a
  rcases mem_union.mp e with b|b
  · exact (mem_active.mp b).1
  obtain ⟨v,_,hv⟩ := mem_biUnion.mp b
  exact nonempty_iff_ne_empty.mpr (mem_erase.mp hv).1

theorem F_subset_full (π : Fin m → X → X) (r : Fin m → ℝ) (t : ℝ) :
    F π r t ⊆ full π r := by
  intro s hs
  rcases mem_union.mp hs with a|a
  · exact mem_union_left _ a
  obtain ⟨i,_,e⟩ := mem_biUnion.mp a
  exact mem_union_right _ (mem_biUnion.mpr ⟨i,mem_univ _,e⟩)

theorem full_eventually (s : Finset X) (hs : s ∈ full π r) : ∃ t, s ∈ F π r t := by
  rcases mem_union.mp hs with a|a
  · exact ⟨0,mem_union_left _ a⟩
  obtain ⟨i,_,e⟩ := mem_biUnion.mp a
  exact ⟨r i,mem_union_right _ (mem_biUnion.mpr
    ⟨i,mem_filter.mpr ⟨mem_univ _,le_rfl⟩,e⟩)⟩

end Rips
