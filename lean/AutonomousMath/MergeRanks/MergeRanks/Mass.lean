import MergeRanks.Blocks
/-! Counting vertices by components and selecting large components. -/
namespace MergeRanks
open Finset
variable {V : Type*} [DecidableEq V] {S W C E : Finset V}
  {f : V → V} {x : V} {k : ℕ}

def mass (W : Finset V) (f : V → V) (i : V) : ℕ := (W.filter (fun x => f x = i)).card

theorem chunk_count (W : Finset V) (f : V → V) (C : Finset V) :
    (chunk W f C).card = ∑ i ∈ C, mass W f i := by
  have h (i : V) (hi : i ∈ C) :
      ((chunk W f C).filter (fun x => f x = i)) = W.filter (fun x => f x = i) := by
    ext z
    simp only [mem_filter,mem_chunk]
    exact ⟨fun p => ⟨p.1.1,p.2⟩, fun p => ⟨⟨p.1,p.2.symm ▸ hi⟩,p.2⟩⟩
  have h' := sum_fiberwise_of_maps_to (s:=chunk W f C) (t:=C) (g:=f)
    (fun _ e => (mem_chunk.mp e).2) (fun _ => (1:ℕ))
  simp only [sum_const, smul_eq_mul, mul_one] at h'
  rw [← h']
  exact sum_congr rfl (fun i hi => congrArg card (h i hi))

theorem sum_mass (W : Finset V) (f : V → V) : ∑ i ∈ W.image f, mass W f i = W.card := by
  rw [← chunk_count]
  exact congrArg card (Subset.antisymm (chunk_sub _ _ _)
    (fun _ h => mem_chunk.mpr ⟨h,mem_image_of_mem f h⟩))

theorem mass_pos (hx : x ∈ W.image f) : 0 < mass W f x := by
  obtain ⟨z,hz,rfl⟩ := mem_image.mp hx
  exact card_pos.mpr ⟨z,mem_filter.mpr ⟨hz,rfl⟩⟩

theorem captured (e : S ⊆ W) (h : ∀ i ∈ S, f i ∈ C) :
    S.card ≤ ∑ i ∈ C, mass W f i := by
  rw [← chunk_count]
  exact card_le_card (fun i hi => mem_chunk.mpr ⟨e hi,h i hi⟩)

theorem mass_top (w : V → ℕ) (h : k < E.card) :
    ∃ C ⊆ E, C.card = k ∧ ∃ z ∈ E \ C,
      k * w z ≤ C.sum w ∧ E.sum w ≤ C.sum w + (E.card-k)*w z := by
  obtain ⟨A,_,ha,he⟩ := exists_subsuperset_card_eq (empty_subset E) (by simp : (∅ : Finset V).card ≤ k) h.le
  obtain ⟨C,hC,hbest⟩ := exists_max_image (E.powersetCard k) (fun D => D.sum w)
    ⟨A,mem_powersetCard.mpr ⟨ha,he⟩⟩
  obtain ⟨cs,ck⟩ := mem_powersetCard.mp hC
  have hc : (E \ C).card = E.card-k := by rw [card_sdiff_of_subset cs, ck]
  obtain ⟨z,hz,hz'⟩ := exists_max_image (E \ C) w (card_pos.mp (by omega))
  refine ⟨C,cs,ck,z,hz,?_,?_⟩
  · have hu (i : V) (hi : i ∈ C) : w z ≤ w i := by
      have ni : z ∉ C.erase i := fun p => (mem_sdiff.mp hz).2 (mem_of_mem_erase p)
      have bound := hbest (insert z (C.erase i)) (mem_powersetCard.mpr
        ⟨insert_subset (mem_sdiff.mp hz).1 ((erase_subset _ _).trans cs), by
          rw [card_insert_of_notMem ni,card_erase_add_one hi,ck]⟩)
      rw [sum_insert ni] at bound
      exact Nat.le_of_add_le_add_right (bound.trans_eq (add_sum_erase C w hi).symm)
    simpa only [sum_const,smul_eq_mul,ck] using sum_le_sum hu
  · have hb := sum_le_card_nsmul (E \ C) w (w z) hz'
    rw [smul_eq_mul,hc] at hb
    exact (sum_sdiff cs (f:=w)).symm.trans_le (by rw [add_comm]; exact Nat.add_le_add_left hb _)

end MergeRanks
