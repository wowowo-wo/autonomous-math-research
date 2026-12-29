import MergeRanks.Extension
import MergeRanks.Isolated

/-!
# A contradiction from one more large component

Each label of the extra component has a neighbor there. Using just
those edges gives too many positive extensions under the competing graph.
-/
namespace MergeRanks
open Finset
variable {V : Type*} [DecidableEq V] [Fintype V] {G H : V → V → Prop}
  {S W C E T : Finset V} {f g : V → V} {x y z : V} {k u v : ℕ} {U : Finset ℕ}


omit [Fintype V] in
private theorem neighbor_in {B : Finset V} (h : Blocks H B f)
    (q : B.image f = {z}) (sz : 1 < B.card) (hx : x ∈ B) :
    ∃ y ∈ B, y ≠ x ∧ H x y := by
  obtain ⟨j,hj,nj⟩ := exists_mem_notMem_of_card_lt_card
    (show ({x} : Finset V).card < B.card by simpa using sz)
  have eq (i : V) (hi : i ∈ B) : f i = z :=
    mem_singleton.mp (q ▸ mem_image_of_mem f hi : f i ∈ ({z} : Finset V))
  obtain ⟨i,hi,y,hy,ny,e⟩ := h.cross {x} (singleton_subset_iff.mpr hx)
    x (mem_singleton_self _) j hj nj ((eq x hx).trans (eq j hj).symm)
  rw [mem_singleton.mp hi] at e
  exact ⟨y,hy,by simpa using ny,e⟩

omit [Fintype V] in
theorem extra_piece (keep : Keep H k U x y)
    (hk : 3 ≤ k) (hu : 2 ≤ u) (huk : u < k-1) (ui : u ∈ U)
    (no : ∀ S : Finset V, S.card = k → x ∈ S → y ∈ S → ¬ Few H S u)
    (h : Blocks H W f) (nx : x ∉ W) (ny : f y ∉ C) (cs : C ⊆ W.image f) (cc : C.card = u-1)
    (tc : (chunk W f C).card = k-2)
    (hz : z ∈ W.image f) (nz : z ∉ C) (big : (k-3)/(u-1) < mass W f z) : False := by
  let B := chunk W f {z}
  let T := chunk W f C
  have qb : B.image f = {z} := chunk_image (singleton_subset_iff.mpr hz)
  have bc : B.card = mass W f z := by unfold B; rw [chunk_count,sum_singleton]
  have sb : 1 < B.card := by
    have hm : 1 ≤ (k-3)/(u-1) := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
    omega
  have db : Disjoint T B := by
    refine disjoint_left.mpr ?_
    intro i hi hj
    have eq := mem_singleton.mp (mem_chunk.mp hj).2
    exact nz (eq ▸ (mem_chunk.mp hi).2)
  have tn : Few H T (u-1) :=
    (h.chunk C).few (by rw [chunk_image cs,cc])
  have good (i : V) (hi : i ∈ B) : ∃ S : Finset V, S.card = k ∧ T ⊆ S ∧ i ∈ S ∧ Few H S u := by
    obtain ⟨j,hj,ne,a⟩ := neighbor_in (h.chunk {z}) qb sb hi
    have ni : i ∉ T := fun p => disjoint_left.mp db p hi
    have nj : j ∉ T := fun p => disjoint_left.mp db p hj
    have ht : T.card = k-2 := tc
    have sz : (insert j (insert i T)).card = k := by
      rw [card_insert_of_notMem (by simp [ne,nj]),card_insert_of_notMem ni]
      omega
    refine ⟨_,sz,(subset_insert _ _).trans (subset_insert _ _),by simp, ?_⟩
    exact ((tn.insert_one i).insert_adj (mem_insert_self _ _) a).mono (by omega)
  have lim := keep.bound u ui hu no T
    (show x ∉ T from fun p => nx (mem_chunk.mp p).1)
    (show y ∉ T from fun p => ny (mem_chunk.mp p).2) tc B (card_pos.mp (by omega)) good
  rw [card_union_of_disjoint db] at lim
  have ht : T.card = k-2 := tc
  omega

end MergeRanks
