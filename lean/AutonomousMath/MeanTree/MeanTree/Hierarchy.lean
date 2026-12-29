import MeanTree.Basic

/-! # A small hierarchy representing a finite ultrametric similarity

The vertices below are clusters marked by their heights. A leaf label
can be attached at the vertex determined by its diagonal entry.
-/
namespace MeanTree
noncomputable section
open scoped Classical
open Finset

variable {I : Type} {s : Kernel I} {b : ℝ}

def node (s : Kernel I) (x y : I) : Set I × ℝ :=
  ({z | s x y ≤ s x z}, s x y)

def nodes (s : Kernel I) (A : Finset I) : Finset (Set I × ℝ) :=
  (A ×ˢ A).image fun p => node s p.1 p.2

theorem node_self (hu : Ultra s) (x y : I) : x ∈ (node s x y).1 := by
  change s x y ≤ s x x
  simpa using hu x x y

theorem node_other (s : Kernel I) (x y : I) : y ∈ (node s x y).1 := le_refl (s x y)

theorem node_below (hs : Similar s b) (hu : Ultra s) {x y u v : I}
    (hh : s x y ≤ s u v) {z : I} (hz : z ∈ (node s x y).1) (hz' : z ∈ (node s u v).1) :
    (node s u v).1 ⊆ (node s x y).1 := by
  change s x y ≤ s x z at hz
  change s u v ≤ s u z at hz'
  have h : s x y ≤ s x u := (le_min hz (hh.trans hz')).trans (hu _ _ _)
  intro w hw
  change s u v ≤ s u w at hw
  rw [hs.symm u w] at hw
  exact (le_min h (hh.trans hw)).trans (hu _ _ _)

theorem node_eq (hs : Similar s b) (hu : Ultra s) {x y u v : I}
    (hh : s x y = s u v) {z : I} (hz : z ∈ (node s x y).1) (hz' : z ∈ (node s u v).1) :
    node s x y = node s u v :=
  Prod.ext (Set.Subset.antisymm (node_below hs hu hh.ge hz' hz)
    (node_below hs hu hh.le hz hz')) hh

theorem node_symm (hs : Similar s b) (hu : Ultra s) (x y : I) :
    node s x y = node s y x :=
  node_eq hs hu (hs.symm x y) (node_self hu x y) (node_other s y x)

theorem node_mem {A : Finset I} (s : Kernel I) {x y : I} (hx : x ∈ A) (hy : y ∈ A) :
    node s x y ∈ nodes s A :=
  mem_image.mpr ⟨(x,y),mem_product.mpr ⟨hx,hy⟩,rfl⟩

theorem node_insert (hs : Similar s b) (hu : Ultra s) {A : Finset I} {x u : I}
    (huA : u ∈ A) (hmax : ∀ y ∈ A, s x y ≤ s x u) :
    nodes s (insert x A) ⊆ insert (node s x x) (insert (node s x u) (nodes s A)) := by
  have one (y : I) (hy : y ∈ A) : node s x y ∈ insert (node s x u) (nodes s A) := by
    rcases (hmax y hy).eq_or_lt with h|h
    · exact mem_insert.mpr (.inl (node_eq hs hu h (node_self hu x y) (node_self hu x u)))
    have hyu : s x y = s u y := by
      have a := hu u y x
      rw [hs.symm u x, hs.symm y x, min_eq_right h.le] at a
      apply le_antisymm a
      have h' := hu x y u
      rw [hs.symm y u] at h'
      exact (min_le_iff.mp h').resolve_left (not_le.mpr h)
    rw [node_eq hs hu hyu (node_other s x y) (node_other s u y)]
    exact mem_insert_of_mem (node_mem s huA hy)

  intro p hp
  obtain ⟨⟨i,j⟩,hij,rfl⟩ := mem_image.mp hp
  obtain ⟨hi,hj⟩ := mem_product.mp hij
  dsimp only at hi hj
  change node s i j ∈ _
  rcases mem_insert.mp hi with rfl|hiA <;> rcases mem_insert.mp hj with rfl|hjA
  · exact mem_insert_self _ _
  · exact mem_insert_of_mem (one _ hjA)
  · rw [node_symm hs hu i j]
    exact mem_insert_of_mem (one _ hiA)
  · exact mem_insert_of_mem (mem_insert_of_mem (node_mem s hiA hjA))

theorem nodes_size (hs : Similar s b) (hu : Ultra s) (A : Finset I) (hA : A.Nonempty) :
    (nodes s A).card + 1 ≤ 2 * A.card := by
  induction A using Finset.induction_on with
  | empty => simp at hA
  | @insert x A hx ih =>
    by_cases h : A.Nonempty
    · obtain ⟨u,huA,hmax⟩ := exists_max_image A (s x) h
      have h1 := card_le_card (node_insert hs hu huA hmax)
      have h2 := card_insert_le (node s x x) (insert (node s x u) (nodes s A))
      have h3 := card_insert_le (node s x u) (nodes s A)
      rw [card_insert_of_notMem hx]
      have := ih h
      omega
    · simp [not_nonempty_iff_eq_empty.mp h, nodes]

/-- An encoding by cluster heights. Clusters which meet are nested.
The highest cluster containing a given pair has exactly its similarity. -/
structure Represents (s : Kernel I) (V : Finset (Set I × ℝ)) : Prop where
  nested : ∀ p ∈ V, ∀ q ∈ V, p.2 ≤ q.2 → ∀ i ∈ p.1, i ∈ q.1 → q.1 ⊆ p.1
  height : ∀ p ∈ V, ∀ q ∈ V, p.1 ⊆ q.1 → q.2 ≤ p.2
  pair : ∀ i j, ∃ p ∈ V, i ∈ p.1 ∧ j ∈ p.1 ∧ p.2 = s i j ∧
    ∀ q ∈ V, i ∈ q.1 → j ∈ q.1 → q.2 ≤ p.2

theorem node_bound (hs : Similar s b) (hu : Ultra s) {i j x y : I}
    (hi : i ∈ (node s x y).1) (hj : j ∈ (node s x y).1) :
    s x y ≤ s i j := by
  change s x y ≤ s x i at hi
  change s x y ≤ s x j at hj
  rw [hs.symm x i] at hi
  rw [hs.symm x j] at hj
  exact (le_min hi hj).trans (hu _ _ _)

theorem represented [Fintype I] (hs : Similar s b) (hu : Ultra s) :
    Represents s (nodes s univ) where
  nested p hp q hq h i hi hj := by
    obtain ⟨⟨x,y⟩,_,rfl⟩ := mem_image.mp hp
    obtain ⟨⟨u,v⟩,_,rfl⟩ := mem_image.mp hq
    exact node_below hs hu h hi hj
  height p hp q hq pq := by
    obtain ⟨⟨x,y⟩,_,rfl⟩ := mem_image.mp hp
    obtain ⟨⟨u,v⟩,_,rfl⟩ := mem_image.mp hq
    exact node_bound hs hu (pq (node_self hu x y)) (pq (node_other s x y))
  pair i j := by
    refine ⟨node s i j,node_mem s (mem_univ _) (mem_univ _),node_self hu i j,
      node_other s i j,rfl,?_⟩
    intro q hq hi hj
    obtain ⟨⟨u,v⟩,_,rfl⟩ := mem_image.mp hq
    exact node_bound hs hu hi hj

end
end MeanTree
