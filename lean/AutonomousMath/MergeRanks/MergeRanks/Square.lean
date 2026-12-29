import MergeRanks.Witness
import MergeRanks.Top

/-!
# Comparing the edge sets of indistinguishable graphs

If x and y have disjoint closed neighborhoods, remove the smaller
one. The remaining components force either a distinguishing rank or
the exceptional configuration ruled out by the extension bound.
-/
namespace MergeRanks
open Finset
variable {V : Type*} [DecidableEq V] [Fintype V] {G H : V → V → Prop}
  {S W C E T : Finset V} {f g : V → V} {x y z : V} {k u v : ℕ} {U : Finset ℕ}


private theorem adjoining {b : ℕ} (lo : 2 ≤ b) (hi : b < k-1)
    (h2 : 2 ∈ U) (h1 : k-1 ∈ U) :
    ∃ u v, Consecutive U u v ∧ 2 ≤ u ∧ u ≤ b ∧ b < v := by
  let A := U.filter (fun i => i ≤ b)
  let B := U.filter (fun i => b < i)
  have a : A.Nonempty := ⟨2,mem_filter.mpr ⟨h2,lo⟩⟩
  have c : B.Nonempty := ⟨k-1,mem_filter.mpr ⟨h1,hi⟩⟩
  obtain ⟨hu,he⟩ := mem_filter.mp (A.max'_mem a)
  obtain ⟨hv,hg⟩ := mem_filter.mp (B.min'_mem c)
  refine ⟨A.max' a,B.min' c,⟨hu,hv,he.trans_lt hg,?_⟩,?_,he,hg⟩
  · intro w hw
    rcases le_or_gt w b with e|e
    · exact Or.inl (le_max' A w (mem_filter.mpr ⟨hw,e⟩))
    exact Or.inr (min'_le B w (mem_filter.mpr ⟨hw,e⟩))
  · exact le_max' A 2 (mem_filter.mpr ⟨h2,lo⟩)

private theorem clash (hH : Symmetric H)
    (keep : Keep H k U x y) (hu : ∀ u ∈ U, 1 ≤ u ∧ u < k)
    (hk : 3 ≤ k) (he : Enough (Fintype.card V) k U)
    (hy : y ∈ W) (nx : x ∉ W)
    (nn : ∀ i ∈ W, ¬ H x i) (h : Blocks H W f)
    {a : ℕ} (ha : 1 ≤ a) (ht : a + W.card = Fintype.card V)
    (has : a ≤ mass W f (f y)) : False := by
  obtain ⟨h1,h2,hk',hn,hgap⟩ := he
  have hw : k ≤ W.card := by
    have hr : mass W f (f y) ≤ W.card := card_filter_le _ _
    omega
  have small {i : ℕ} (hi : i ∈ U) : ∀ C ⊆ W.image f, f y ∈ C → C.card = i →
      (chunk W f C).card < k :=
    fun _ => exclude_union keep hH hy nx nn h hi (hu i hi).2.le
  have miss {i : ℕ} (hi : i ∈ U) : (W.image f).card ≠ i := by
    intro eq
    have lt := small hi (W.image f) Subset.rfl (mem_image_of_mem f hy) eq
    rw [chunk_count,sum_mass] at lt
    omega
  have lo : 2 ≤ (W.image f).card := by
    have hp := card_pos.mpr (show (W.image f).Nonempty from ⟨_,mem_image_of_mem f hy⟩)
    have := miss h1
    omega
  have hi := few_outside keep hH hy nx nn h hk
  obtain ⟨u,v,con,h2u,ub,bv⟩ := adjoining lo hi h2 hk'
  have lt : u < (W.image f).card := lt_of_le_of_ne ub (miss con.1).symm
  obtain ⟨one,C,cs,ny,cc,tc,z,hz,nz,big⟩ :=
    large_piece hy ha ht has hk hn h2u lt bv (hgap u v con h2u) (small con.1)
  have wi : insert x W = univ :=
    eq_of_subset_of_card_le (subset_univ _) (by rw [card_insert_of_notMem nx,card_univ];omega)
  exact extra_piece keep hk h2u (lt.trans hi) con.1
    (isolated hH h nx wi hy nn ub (small con.1)) h nx ny cs cc tc hz nz big

/-- Closed neighborhoods, independent of the loop convention. -/
noncomputable def hood (H : V → V → Prop) (x : V) : Finset V := by
  classical
  exact univ.filter (fun z => z = x ∨ H x z)

@[simp] theorem mem_hood : z ∈ hood H x ↔ z = x ∨ H x z := by
  classical
  simp [hood]

private theorem disjoint_clash (hH : Symmetric H)
    (keep : Keep H k U x y) (hu : ∀ u ∈ U, 1 ≤ u ∧ u < k)
    (hk : 3 ≤ k) (he : Enough (Fintype.card V) k U)
    (dis : Disjoint (hood H x) (hood H y))
    (le : (hood H x).card ≤ (hood H y).card) : False := by
  let W := univ \ hood H x
  have sub : hood H y ⊆ W := fun z hz =>
    mem_sdiff.mpr ⟨mem_univ _,fun h => disjoint_left.mp dis h hz⟩
  have hy : y ∈ W := sub (mem_hood.mpr (Or.inl rfl))
  have hx : x ∈ hood H x := mem_hood.mpr (Or.inl rfl)
  have nx : x ∉ W := fun p => (mem_sdiff.mp p).2 hx
  have nn (i : V) (hi : i ∈ W) : ¬ H x i := fun q =>
    (mem_sdiff.mp hi).2 (mem_hood.mpr (Or.inr q))
  obtain ⟨f,h⟩ := block_map hH W
  have has : (hood H x).card ≤ mass W f (f y) := by
    apply le.trans
    refine card_le_card (fun i hi => mem_filter.mpr ⟨sub hi,?_⟩)
    rcases mem_hood.mp hi with eq|e
    · rw [eq]
    exact (h.stable y hy i (sub hi) e).symm
  have ht : (hood H x).card + W.card = Fintype.card V := by
    unfold W
    rw [add_comm,card_sdiff_add_card_eq_card (subset_univ _),card_univ]
  exact clash hH keep hu hk he hy nx nn h (card_pos.mpr ⟨x,hx⟩) ht has

theorem Keep.two_step (keep : Keep H k U x y) (hH : Symmetric H) (ne : x ≠ y)
    (he : Enough (Fintype.card V) k U) (hk : 3 ≤ k)
    (hu : ∀ u ∈ U, 1 ≤ u ∧ u < k) : H x y ∨ ∃ z, H x z ∧ H z y := by
  by_contra! no
  have dis : Disjoint (hood H x) (hood H y) := by
    refine disjoint_left.mpr ?_
    intro z hz iz
    rcases mem_hood.mp hz with rfl|p <;> rcases mem_hood.mp iz with rfl|q
    · exact ne rfl
    · exact no.1 (hH q)
    · exact no.1 p
    · exact no.2 _ p (hH q)
  rcases le_total (hood H x).card (hood H y).card with le|le
  · exact disjoint_clash hH keep hu hk he dis le
  exact disjoint_clash hH keep.swap hu hk he dis.symm le

theorem Enough.square (he : Enough (Fintype.card V) k U) (hk : 3 ≤ k)
    (hu : ∀ u ∈ U, 1 ≤ u ∧ u < k) : Square V k U := by
  intro G H hG hH hs x y ne edge
  have keep := (keep_edge hG hk hu ne edge).transfer hG hH hs hu he.2.2.1
  exact keep.two_step hH ne he hk hu

end MergeRanks
