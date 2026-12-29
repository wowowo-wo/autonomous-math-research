import HubLabels.Price
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith

/-!
# A prefix of prescribed price

Each step chooses a vertex belonging to every row in the current component.
The last vertex contributes only the remaining price and stays out of the cut.
-/

namespace HubLabels

open Finset

/-- Construct a cut and a prefix of price exactly `q` supported on every
row of the resulting component. The entries of `p` are the amounts counted
towards the prefix, including the possibly partial final entry. -/
theorem prefixCut {V : Type*} [DecidableEq V] (W : Finset V) (c : V → ℝ) (q : ℝ)
    (F : Finset V → Finset V) (H : V → Finset V)
    (hc : ∀ x, 0 < c x) (hq : 0 < q)
    (hF : ∀ S, S ⊆ W → price c S < q → (F S).Nonempty ∧ F S ⊆ W ∧ Disjoint (F S) S)
    (hnest : ∀ S T, S ⊆ T → T ⊆ W → price c T < q → F T ⊆ F S)
    (hrow : ∀ S, S ⊆ W → price c S < q → ∃ v ∈ F S, ∀ x ∈ F S, v ∈ H x) :
    ∃ Q ⊆ W, price c Q ≤ q ∧ ∃ p : V → ℝ, (∀ x, 0 ≤ p x ∧ p x ≤ c x) ∧
      price p W = q ∧ ∀ x ∈ F Q, ∀ y ∈ W, 0 < p y → y ∈ H x := by
  -- Each previously counted vertex stays in all rows indexed by F S.
  suffices extend : ∀ S ⊆ W, price c S < q → (∀ x ∈ F S, S ⊆ H x) →
      ∃ Q ⊆ W, price c Q ≤ q ∧ ∃ p : V → ℝ, (∀ x, 0 ≤ p x ∧ p x ≤ c x) ∧
        price p W = q ∧ ∀ x ∈ F Q, ∀ y ∈ W, 0 < p y → y ∈ H x by
    exact extend ∅ (empty_subset _) (by simpa [price] using hq) (fun _ _ => empty_subset _)
  intro S
  induction S using (measure fun T : Finset V => (W \ T).card).wf.induction with
  | h S ih =>
    intro hS hpS hrows
    obtain ⟨v, hv, hvrow⟩ := hrow S hS hpS
    obtain ⟨_, hsub, hd⟩ := hF S hS hpS
    have hvW := hsub hv
    have hvS := disjoint_left.mp hd hv
    have hT := insert_subset hvW hS
    by_cases hprice : c v + price c S < q
    · have hpT : price c (insert v S) < q := by
        unfold price
        rw [sum_insert hvS]
        exact hprice
      have hsmaller : (W \ insert v S).card < (W \ S).card := by
        rw [sdiff_insert]
        exact card_erase_lt_of_mem (mem_sdiff.mpr ⟨hvW, hvS⟩)
      apply ih (insert v S) hsmaller hT hpT
      intro x hx
      have hxS := hnest S _ (subset_insert v S) hT hpT hx
      exact insert_subset (hvrow x hxS) (hrows x hxS)
    · -- Count the remaining price at v without adding it to S.
      let p (y : V) := if y ∈ S then c y else if y = v then q - price c S else 0
      refine ⟨S, hS, hpS.le, p, ?_, ?_, ?_⟩
      · intro y
        by_cases hy : y ∈ S
        · simpa [p, hy] using (hc y).le
        by_cases hyv : y = v
        · subst y
          simp only [p, hvS, ↓reduceIte]
          exact ⟨sub_nonneg.mpr hpS.le, by linarith only [hprice]⟩
        · simpa [p, hy, hyv] using (hc y).le
      · have hfull : price p S = price c S := by
          exact sum_congr rfl fun y hy => by simp [p, hy]
        have hsupport : price p (insert v S) = price p W := by
          apply sum_subset hT
          intro y _ hy
          have hyv : y ≠ v := fun he => hy (mem_insert.mpr (Or.inl he))
          have hyS : y ∉ S := fun h => hy (mem_insert_of_mem h)
          simp [p, hyS, hyv]
        have hpv : p v = q - price c S := by simp [p, hvS]
        rw [← hsupport]
        change ∑ y ∈ insert v S, p y = q
        rw [sum_insert hvS, hpv]
        exact (congrArg (q - price c S + ·) hfull).trans (sub_add_cancel _ _)
      · intro x hx y _ hpos
        by_cases hy : y ∈ S
        · exact hrows x hx hy
        by_cases hyv : y = v
        · exact hyv.symm ▸ hvrow x hx
        simp [p, hy, hyv] at hpos

end HubLabels
