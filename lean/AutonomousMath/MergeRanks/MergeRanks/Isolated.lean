import MergeRanks.Exclude

/-! A sample through an isolated vertex and a specified second vertex
cannot pass the component test when every eligible union is too small. -/

namespace MergeRanks
open Finset

theorem isolated {V : Type*} [DecidableEq V] [Fintype V] {H : V → V → Prop}
    {f : V → V} {W : Finset V} {x y : V} {k u : ℕ}
    (hH : Symmetric H) (hh : Blocks H W f) (nx : x ∉ W) (wi : insert x W = univ)
    (hy : y ∈ W) (nn : ∀ i ∈ W, ¬ H x i) (hc : u ≤ (W.image f).card)
    (hsmall : ∀ C ⊆ W.image f, f y ∈ C → C.card = u → (chunk W f C).card < k) :
    ∀ S : Finset V, S.card = k → x ∈ S → y ∈ S → ¬ Few H S u := by
  intro S sk hx sy hf
  have sw : S.erase x ⊆ W := by
    intro z hz
    have h : z ∈ insert x W := by rw [wi]; exact mem_univ z
    exact (mem_insert.mp h).resolve_left (mem_erase.mp hz).1
  have ey : y ∈ S.erase x := mem_erase.mpr ⟨fun e => nx (e ▸ hy), sy⟩
  obtain ⟨g, hg, he⟩ := add_isolated hH (hh.stable.restrict sw)
    (notMem_erase x S) (fun i hi => nn i (sw hi))
  rw [insert_erase hx] at hg he
  have lt : ((S.erase x).image f).card < u := he.symm.trans_le (hf g hg)
  -- At least one of the added colors contributes a new vertex.
  obtain ⟨C, sub, cw, cu⟩ := exists_subsuperset_card_eq (image_subset_image sw) lt.le hc
  have strict : S.erase x ⊂ chunk W f C := by
    refine ⟨fun i hi => mem_chunk.mpr ⟨sw hi, sub (mem_image_of_mem f hi)⟩, ?_⟩
    intro back
    have bound := card_le_card (image_subset_image (f := f) back)
    rw [chunk_image cw, cu] at bound
    exact (not_le_of_gt lt) bound
  have hlt := hsmall C cw (sub (mem_image_of_mem f ey)) cu
  have bound := (card_erase_add_one hx).trans sk
  exact (not_lt_of_ge bound.ge) (lt_of_le_of_lt (card_lt_card strict) hlt)

end MergeRanks
