import Rips.Full
namespace Rips
open Classical Finset
noncomputable section
variable {X : Type} {m : ℕ}

theorem cone_card (p : X → X) (s : Finset X) : (cone p s).card ≤ 4^s.card - 1 := by
  unfold cone
  rw [card_erase_of_mem (mem_powerset.mpr (empty_subset _)),card_powerset]
  apply Nat.sub_le_sub_right
  rw [show (4:ℕ) = 2^2 by decide,← pow_mul]
  exact Nat.pow_le_pow_right (by decide) ((card_union_le _ _).trans (by
    have h : (s.image p).card ≤ s.card := card_image_le
    omega))

variable [Fintype X] (π : Fin m → X → X)

def changed (i : Fin m) := (univ.image (pre π i)).filter fun x => π i x ≠ x

variable [MetricSpace X] (r : Fin m → ℝ)

def bigPrior (i : Fin m) := (prior π r i).filter fun s => 2 ≤ s.card

def records (i : Fin m) := nonsing (π i) (r i) ∪
  ((changed π i).biUnion fun x => cone (π i) {x}) ∪
  (bigPrior π r i).biUnion (cone (π i))

private theorem prior_labels (i : Fin m) (s : Finset X) (hs : s ∈ prior π r i) :
    s.Nonempty ∧ s ⊆ univ.image (pre π i) := by
  unfold prior at hs
  split at hs
  · rename_i h
    obtain ⟨ne,x,sub⟩ := mem_active.mp hs
    rw [pre,ite_eq_right (Nat.ne_of_gt h)]
    exact ⟨ne,sub.trans (image_subset_image (subset_univ _))⟩
  · rename_i h
    obtain ⟨x,_,rfl⟩ := mem_image.mp hs
    rw [pre,ite_eq_left (show i.val = 0 by omega)]
    simp

omit [MetricSpace X] in
private theorem small_start (s : Finset X) (ne : s.Nonempty) (h : ¬2 ≤ s.card) :
    s ∈ start X := by
  have := card_pos.mpr ne
  obtain ⟨x,hx⟩ := card_eq_one.mp (show s.card = 1 by omega)
  exact mem_image.mpr ⟨x,mem_univ _,hx.symm⟩

theorem records_cover : full π r ⊆ start X ∪ univ.biUnion (records π r) := by
  intro s hs
  rcases mem_union.mp hs with e|e
  · exact mem_union_left _ e
  obtain ⟨i,hi,ha⟩ := mem_biUnion.mp e
  have recs (h : s ∈ records π r i) : s ∈ start X ∪ univ.biUnion (records π r) :=
    mem_union_right _ (mem_biUnion.mpr ⟨i,hi,h⟩)
  rcases mem_union.mp ha with h|h
  · by_cases b : 2 ≤ s.card
    · exact recs (mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨h,b⟩)))
    exact mem_union_left _ (small_start s (mem_active.mp h).1 b)
  obtain ⟨u,hu,hsu⟩ := mem_biUnion.mp h
  by_cases b : 2 ≤ u.card
  · exact recs (mem_union_right _ (mem_biUnion.mpr ⟨u,mem_filter.mpr ⟨hu,b⟩,hsu⟩))
  obtain ⟨ne,sub⟩ := prior_labels π r i u hu
  obtain ⟨x,_,rfl⟩ := mem_image.mp (small_start u ne b)
  by_cases c : π i x ≠ x
  · exact recs (mem_union_left _ (mem_union_right _ (mem_biUnion.mpr
      ⟨x,mem_filter.mpr ⟨sub (mem_singleton_self x),c⟩,hsu⟩)))
  obtain ⟨hne,he⟩ := mem_erase.mp hsu
  have ss : s ⊆ {x} := by simpa [not_not.mp c] using mem_powerset.mp he
  exact mem_union_left _ (small_start s (nonempty_iff_ne_empty.mpr hne)
    (by have := card_le_card ss; rw [card_singleton] at this; omega))

theorem records_card (i : Fin m) :
    (records π r i).card ≤ (∑ s ∈ nonsing (π i) (r i), 4^s.card) +
      3 * (changed π i).card + ∑ s ∈ bigPrior π r i, 4^s.card := by
  unfold records
  apply (card_union_le _ _).trans
  apply Nat.add_le_add
  · apply (card_union_le _ _).trans
    apply Nat.add_le_add
    · simpa using (sum_le_sum (s := nonsing (π i) (r i))
        fun s _ => Nat.one_le_pow s.card 4 (by decide))
    · apply card_biUnion_le.trans
      rw [Nat.mul_comm,← smul_eq_mul,← sum_const]
      exact sum_le_sum fun x _ => by simpa using cone_card (π i) {x}
  · exact card_biUnion_le.trans (sum_le_sum fun s _ => (cone_card _ s).trans (Nat.sub_le _ _))

end
end Rips
