import IntervalLink.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max

/-! # Sparsifying a family of edge constraints in deadline order -/

namespace IntervalLink.Cut

open Finset

variable {V W Z : Type*} [DecidableEq V] [LinearOrder W] [DecidableEq Z]

/-- Edge labels retain their original deadlines during contractions.
At any deadline, the retained edges imply all the color constraints due. -/
theorem contract (R : Finset V) (E : Finset Z) (due : Z → W) (a b : Z → V)
    (hactive : ∀ e ∈ E, a e ≠ b e → a e ∈ R ∧ b e ∈ R) :
    ∃ F ⊆ E, F.card ≤ R.card ∧ ∀ (p : W) (c : V → Prop),
      (∀ e ∈ F, due e ≤ p → (c (a e) ↔ c (b e))) →
      ∀ e ∈ E, due e ≤ p → (c (a e) ↔ c (b e)) := by
  induction R using Finset.strongInductionOn generalizing a b with
  | _ R ih =>
    let D := E.filter (fun e => a e ≠ b e)
    by_cases hD : D.Nonempty
    · obtain ⟨e, he, hmin⟩ := D.exists_min_image due hD
      obtain ⟨hee, hne⟩ := mem_filter.mp he
      obtain ⟨ha, hb⟩ := hactive e hee hne
      let f := fun x => if x = b e then a e else x
      have hf (x : V) (hx : x ∈ R) : f x ∈ R.erase (b e) := by
        unfold f
        split
        · exact mem_erase.mpr ⟨hne, ha⟩
        · exact mem_erase.mpr ⟨by assumption, hx⟩
      obtain ⟨F, hF, hcard, hkeep⟩ := ih _ (erase_ssubset hb) (f ∘ a) (f ∘ b) (by
        intro i hi hdiff
        obtain ⟨hai, hbi⟩ := hactive i hi (fun h => hdiff (congrArg f h))
        exact ⟨hf _ hai, hf _ hbi⟩)
      refine ⟨insert e F, insert_subset hee hF, ?_, ?_⟩
      · have := card_insert_le e F
        have := card_pos.mpr (show R.Nonempty from ⟨_, hb⟩)
        rw [card_erase_of_mem hb] at hcard
        omega
      intro p c hc i hi hp
      by_cases heq : a i = b i
      · rw [heq]
      have hdue := (hmin i (mem_filter.mpr ⟨hi, heq⟩)).trans hp
      have hec := hc e (mem_insert_self _ _) hdue
      have hf' (x : V) : c (f x) ↔ c x := by
        by_cases hx : x = b e
        · simpa [f, hx] using hec
        · simp [f, hx]
      have hnew : c (f (a i)) ↔ c (f (b i)) := hkeep p c (by
        intro j hj hjp
        exact (hf' _).trans ((hc j (mem_insert_of_mem hj) hjp).trans (hf' _).symm)) i hi hp
      exact (hf' _).symm.trans (hnew.trans (hf' _))
    · refine ⟨∅, empty_subset E, by simp, ?_⟩
      intro p c _ e he _
      have heq : a e = b e := by
        by_contra hne
        exact hD ⟨e, mem_filter.mpr ⟨he, hne⟩⟩
      rw [heq]

end IntervalLink.Cut
