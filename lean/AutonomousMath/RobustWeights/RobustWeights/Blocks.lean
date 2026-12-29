import RobustWeights.Components

/-! # Counting components with reciprocal shares -/


namespace RobustWeights
noncomputable section
open Finset Equiv

open scoped Classical
variable {X : Type*} [Fintype X] {d : X → X → ℝ} {t : ℝ}

theorem block_mass (m : Metric d) (t : ℝ) (x : X) :
    ∑ y ∈ block d t x, part d y t = 1 := by
  have h : ∑ y ∈ block d t x, part d y t = ∑ _ ∈ block d t x, part d x t := by
    exact sum_congr rfl fun y hy => by unfold part; rw [(mem_block.mp hy).block_eq m]
  rw [h,sum_const,nsmul_eq_mul,part,mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (card_pos d t x).ne')]

theorem blocks_disjoint (m : Metric d) (s : Finset X)
    (h : ∀ x ∈ s, ∀ y ∈ s, x ≠ y → ¬ Link d t x y) :
    (s : Set X).PairwiseDisjoint (block d t) := by
  intro x hx y hy ne
  refine disjoint_left.mpr ?_
  intro a ha hb
  exact h x hx y hy ne ((mem_block.mp ha).trans ((mem_block.mp hb).symm m))

theorem block_count (m : Metric d) (s : Finset X)
    (h : ∀ x ∈ s, ∀ y ∈ s, x ≠ y → ¬ Link d t x y) :
    ∑ y ∈ s.biUnion (block d t), part d y t = (s.card : ℝ) := by
  rw [Finset.sum_biUnion (blocks_disjoint m s h)]
  simp [block_mass m]

theorem separated (m : Metric d) (s : Finset X)
    (h : ∀ x ∈ s, ∀ y ∈ s, x ≠ y → ¬ Link d t x y) : (s.card : ℝ) ≤ mass d t := by
  rw [← block_count m s h]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun y _ _ => (part_pos d y t).le)

theorem mass_one [Nonempty X] (m : Metric d) (t : ℝ) : 1 ≤ mass d t := by
  obtain ⟨x⟩ := ‹Nonempty X›
  simpa using separated (t := t) m {x} (by simp)

theorem representatives (m : Metric d) (t : ℝ) : ∃ s : Finset X,
    (s.card : ℝ) = mass d t ∧ ∀ x ∈ s, ∀ y ∈ s, x ≠ y → ¬ Link d t x y := by
  let pick (s : Finset X) (h : s.Nonempty) := Classical.choose h
  let f (x : X) := pick (block d t x) ⟨x,in_block d t x⟩
  have fi (x : X) : Link d t x (f x) := mem_block.mp (Classical.choose_spec _)
  have same {x y : X} (h : Link d t x y) : f x = f y := by
    unfold f
    congr 1
    exact h.block_eq m
  let s := univ.image f
  have sep : ∀ x ∈ s, ∀ y ∈ s, x ≠ y → ¬ Link d t x y := by
    intro x hx y hy ne fl
    obtain ⟨a,_,rfl⟩ := mem_image.mp hx
    obtain ⟨b,_,rfl⟩ := mem_image.mp hy
    exact ne (same (((fi a).trans fl).trans ((fi b).symm m)))
  refine ⟨s,?_,sep⟩
  have all : s.biUnion (block d t) = univ := by
    exact eq_univ_of_forall fun x => mem_biUnion.mpr
      ⟨f x,mem_image_of_mem _ (mem_univ _),mem_block.mpr ((fi x).symm m)⟩
  rw [← block_count m s sep,all]
  rfl

end
end RobustWeights
