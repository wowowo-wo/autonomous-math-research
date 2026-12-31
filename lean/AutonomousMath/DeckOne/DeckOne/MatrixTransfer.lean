import DeckOne.MatrixMove

/-! Unit transfers do not decrease the number of row-regular binary matrices with
prescribed column sums. We count switches separately at each possible overlap
of the selected columns. -/
namespace DeckOne.Margins
open Finset

variable {m k t : ℕ} {f : Fin m → ℕ} {B : Board m} {i j r : Fin m}

def slice (k : ℕ) (f : Fin m → ℕ) (i j : Fin m) (t : ℕ) :=
  (fiber k f).filter fun B => overlap i j B = t

def marked (S : Finset (Board m)) (i j : Fin m) : Finset ((_ : Board m) × Fin m) :=
  S.sigma fun B => col B i \ col B j

lemma mem_marked {S : Finset (Board m)} :
    (⟨B, r⟩ : (_ : Board m) × Fin m) ∈ marked S i j ↔ B ∈ S ∧ i ∈ B r ∧ j ∉ B r := by
  simp [marked]

lemma card_marked :
    (marked (slice k f i j t) i j).card = (slice k f i j t).card * (f i - t) := by
  unfold marked
  rw [card_sigma]
  calc
    _ = ∑ _B ∈ slice k f i j t, (f i - t) := by
      apply sum_congr rfl
      intro B hB
      obtain ⟨hm, ht⟩ := mem_filter.mp hB
      have hf := congrFun (mem_filter.mp hm).2 i
      unfold margin at hf
      unfold overlap at ht
      rw [card_sdiff, inter_comm, ht, hf]
    _ = _ := by simp

lemma swap_slice : slice k f j i t = slice k f i j t := by
  ext B
  unfold slice
  rw [mem_filter, mem_filter]
  unfold overlap
  rw [inter_comm]

def switch (i j : Fin m) (p : (_ : Board m) × Fin m) : (_ : Board m) × Fin m :=
  ⟨move i j p.1 p.2, p.2⟩

lemma switch_inj : Set.InjOn (switch i j) ↑(marked (slice k f i j t) i j) := by
  have hl : Set.LeftInvOn (switch j i) (switch i j) ↑(marked (slice k f i j t) i j) := by
    rintro ⟨B, r⟩ hp
    obtain ⟨_, hi, hj⟩ := mem_marked.mp hp
    simp [switch, undo hi hj]
  exact hl.injOn

lemma switch_maps :
    Set.MapsTo (switch i j) ↑(marked (slice k f i j t) i j)
      ↑(marked (slice k (shift i j f) j i t) j i) := by
  rintro ⟨B, r⟩ hp
  obtain ⟨hB, hi, hj⟩ := mem_marked.mp hp
  have hij : i ≠ j := fun he => hj (he ▸ hi)
  obtain ⟨hm, ht⟩ := mem_filter.mp hB
  obtain ⟨hr, hf⟩ := mem_filter.mp hm
  rw [swap_slice (i := i) (j := j)]
  apply mem_marked.mpr
  refine ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨move_rows hr hi hj, ?_⟩, ?_⟩, ?_⟩
  · rw [move_margin hi hj, hf]
  · rw [move_overlap hi hj, ht]
  · simp [move, hij]

lemma slice_le (h : f j + 1 < f i) :
    (slice k f i j t).card ≤ (slice k (shift i j f) j i t).card := by
  by_cases hs : (slice k f i j t).Nonempty
  · obtain ⟨B, hB⟩ := hs
    obtain ⟨hm, ht⟩ := mem_filter.mp hB
    have hf := congrFun (mem_filter.mp hm).2 j
    have htj : t ≤ f j := by
      rw [← ht, ← hf]
      exact card_le_card inter_subset_right
    have hij : j ≠ i := by
      rintro rfl
      omega
    have hle := card_le_card_of_injOn (switch i j)
      (switch_maps (k := k) (f := f) (i := i) (j := j) (t := t)) switch_inj
    rw [card_marked, card_marked, show shift i j f j = f j + 1 by simp [shift, hij]] at hle
    apply Nat.le_of_mul_le_mul_right (c := f j + 1 - t) _ (by omega)
    exact (Nat.mul_le_mul_left _ (by omega : f j + 1 - t ≤ f i - t)).trans hle
  simp [not_nonempty_iff_eq_empty.mp hs]

lemma partition (k : ℕ) (f : Fin m → ℕ) (i j : Fin m) :
    (fiber k f).card = ∑ t ∈ range (m+1), (slice k f i j t).card := by
  apply card_eq_sum_card_fiberwise (f := overlap i j)
  intro B _
  apply mem_range.mpr
  unfold overlap
  exact Nat.lt_succ_of_le (by simpa using card_le_univ (col B i ∩ col B j))

lemma transfer (h : f j + 1 < f i) :
    (fiber k f).card ≤ (fiber k (shift i j f)).card := by
  rw [partition k f i j, partition k (shift i j f) j i]
  exact sum_le_sum fun _ _ => slice_le h

end DeckOne.Margins
