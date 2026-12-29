import MergeRanks.Keep
import MergeRanks.Grow
import MergeRanks.Mass

/-! An edge and a vertex isolated from a large set give incompatible
tests whenever that set has a sample of exactly the observed rank. -/
namespace MergeRanks
open Finset
variable {V : Type*} [DecidableEq V] [Fintype V] {G H : V → V → Prop}
  {S W C E T : Finset V} {f g : V → V} {x y z : V} {k u v : ℕ} {U : Finset ℕ}


theorem add_isolated (hH : Symmetric H) (hc : Stable H S f)
    (nx : x ∉ S) (nn : ∀ i ∈ S, ¬ H x i) :
    ∃ g, Stable H (insert x S) g ∧ ((insert x S).image g).card = (S.image f).card + 1 := by
  have h : (S.image f).card < (univ : Finset V).card :=
    card_image_le.trans_lt (card_lt_card ⟨subset_univ _,fun s => nx (s (mem_univ x))⟩)
  obtain ⟨b,_,hb⟩ := exists_mem_notMem_of_card_lt_card h
  let g := fun i => if i = x then b else f i
  have eq (i : V) (hi : i ∈ S) : g i = f i := ite_eq_right (by rintro rfl; contradiction)
  refine ⟨g,?_,?_⟩
  · intro i hi j hj e
    rcases mem_insert.mp hi with rfl | ai <;> rcases mem_insert.mp hj with rfl | aj
    · rfl
    · exact (nn j aj e).elim
    · exact (nn i ai (hH e)).elim
    · rw [eq i ai, eq j aj, hc i ai j aj e]
  · rw [image_insert,image_congr eq,show g x = b by simp [g],card_insert_of_notMem hb]

theorem exclude_sample (keep : Keep H k U x y)
    (hH : Symmetric H) (hy : y ∈ S) (nx : x ∉ S)
    (nn : ∀ i ∈ S, ¬ H x i) (hk : S.card = k) (hu : u ∈ U)
    (hc : Stable H S f) (hr : (S.image f).card = u) (hf : Few H S u) : False := by
  obtain ⟨g,hg,he⟩ := add_isolated hH hc nx nn
  have ht := keep.left S hk hy nx u hu hf
  have := ht g hg
  omega

theorem exclude_union (keep : Keep H k U x y)
    (hH : Symmetric H) (hy : y ∈ W) (nx : x ∉ W)
    (nn : ∀ i ∈ W, ¬ H x i) (h : Blocks H W f) (hu : u ∈ U) (huk : u ≤ k)
    (sub : C ⊆ W.image f) (cy : f y ∈ C) (cc : C.card = u) :
    (chunk W f C).card < k := by
  by_contra! he
  have ii := chunk_image sub
  obtain ⟨S,hy',ss,hk,hi,hf⟩ := (h.chunk C).sample (mem_chunk.mpr ⟨hy,cy⟩)
    he (by rw [ii,cc];exact huk)
  have sw := ss.trans (chunk_sub _ _ _)
  rw [ii,cc] at hf
  exact exclude_sample keep hH hy' (fun p => nx (sw p))
    (fun i a => nn i (sw a)) hk hu (h.stable.restrict sw) (by rw [hi,ii,cc]) hf

theorem few_outside (keep : Keep H k U x y) (hH : Symmetric H)
    (hy : y ∈ W) (nx : x ∉ W) (nn : ∀ i ∈ W, ¬ H x i) (h : Blocks H W f)
    (hk : 3 ≤ k) : (W.image f).card < k-1 := by
  by_contra! he
  obtain ⟨C,hc,sub,cc⟩ := exists_subsuperset_card_eq
    (singleton_subset_iff.mpr (mem_image_of_mem f hy)) (show ({f y} : Finset V).card ≤ k-1 by
      rw [card_singleton];omega) he
  have ii := chunk_image sub
  have c : k-1 ≤ (chunk W f C).card := by
    have hc' := card_image_le (f:=f) (s:=chunk W f C)
    rwa [ii,cc] at hc'
  obtain ⟨S,hy',ss,sk,hi,_⟩ := (h.chunk C).sample (mem_chunk.mpr ⟨hy,hc (mem_singleton_self _)⟩)
    c (by rw [ii,cc])
  have sw := ss.trans (chunk_sub _ _ _)
  have n : x ∉ S := fun p => nx (sw p)
  obtain ⟨g,hg,hg'⟩ := add_isolated hH (h.stable.restrict sw) n (fun i a => nn i (sw a))
  have h1 := keep.first (insert x S) (by rw [card_insert_of_notMem n,sk];omega)
    (mem_insert_self _ _) (mem_insert_of_mem hy') g hg
  rw [hi,ii,cc] at hg'
  omega

end MergeRanks
