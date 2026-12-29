import Hierarchy.Canonical
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-!
# The pointwise lower bound on odd cliques

Number the vertices cyclically. Each row stores its owner and the next
half of the other vertices. For every priority order the last vertex
stores the whole graph in its canonical label.
-/

namespace Hierarchy

open Finset

/-- The owner and its next `k` cyclic successors. -/
def cyclicLabels (k : ℕ) (x : Fin (2 * k + 1)) : Finset (Fin (2 * k + 1)) :=
  (univ : Finset (Fin (k + 1))).image fun i => Fin.castLE (by omega) i + x

theorem cyclicLabels_card (k : ℕ) (x : Fin (2 * k + 1)) :
    (cyclicLabels k x).card = k + 1 := by
  unfold cyclicLabels
  rw [card_image_of_injective, card_univ, Fintype.card_fin]
  intro i j he
  exact Fin.castLE_injective _ (add_right_cancel he)

private theorem cyclic_mem {k : ℕ} (x y : Fin (2 * k + 1)) :
    y ∈ cyclicLabels k x ↔ (y - x).val ≤ k := by
  rw [cyclicLabels, mem_image]
  constructor
  · rintro ⟨i, _, rfl⟩
    rw [add_sub_cancel_right]
    exact Nat.le_of_lt_succ i.isLt
  · intro h
    exact ⟨⟨(y - x).val, Nat.lt_succ_of_le h⟩, mem_univ _, sub_add_cancel y x⟩

/-- One endpoint of every pair belongs to both labels. -/
theorem cyclicLabels_allPaths (k : ℕ) :
    AllPaths (SimpleGraph.completeGraph (Fin (2 * k + 1))) (cyclicLabels k) := by
  intro x y p
  have self (v : Fin (2 * k + 1)) : v ∈ cyclicLabels k v := by simp [cyclic_mem]
  by_cases h : (y - x).val ≤ k
  · exact (mem_sdiff.mp p.right).2 (mem_inter.mpr ⟨(cyclic_mem x y).mpr h, self y⟩)
  · have hrev : (x - y).val ≤ k := by
      rw [← neg_sub, Fin.val_neg]
      split <;> omega
    exact (mem_sdiff.mp p.left).2 (mem_inter.mpr ⟨self x, (cyclic_mem y x).mpr hrev⟩)

/-- All vertices are canonical hubs of a lowest-priority vertex in a clique. -/
theorem clique_full_row {V : Type*} [Fintype V] [Nonempty V] (r : V → ℕ) :
    ∃ x, hubs (SimpleGraph.completeGraph V) univ r x = univ := by
  obtain ⟨x, _, hx⟩ := exists_max_image univ r univ_nonempty
  refine ⟨x, eq_univ_of_forall fun v => hubs_mem.mpr ⟨mem_univ v, ?_⟩⟩
  have hstart : x ∈ univ.filter (fun y => r v ≤ r y) :=
    mem_filter.mpr ⟨mem_univ x, hx v (mem_univ v)⟩
  by_cases he : x = v
  · subst v
    exact .start hstart
  · exact .step (.start hstart) ((SimpleGraph.top_adj x v).mpr he)
      (mem_filter.mpr ⟨mem_univ v, le_rfl⟩)

/-- The exact pair of row sizes on a clique with `2 * k + 1` vertices. -/
theorem odd_clique (k : ℕ) (r : Fin (2 * k + 1) → ℕ) :
    ∃ x, (cyclicLabels k x).card = k + 1 ∧
      (hubs (SimpleGraph.completeGraph _) univ r x).card = 2 * k + 1 := by
  obtain ⟨x, hx⟩ := clique_full_row r
  exact ⟨x, cyclicLabels_card k x, by rw [hx, card_univ, Fintype.card_fin]⟩

/-- Every factor below two fails on all sufficiently large odd cliques,
even if one is free to choose the order after seeing the labels. -/
theorem pointwise_lower_bound (K : ℝ) (hK : K < 2) :
    ∃ k₀ : ℕ, ∀ k ≥ k₀,
      AllPaths (SimpleGraph.completeGraph _) (cyclicLabels k) ∧
      ∀ r : Fin (2 * k + 1) → ℕ, ∃ x,
        K * ((cyclicLabels k x).card : ℝ) <
          ((hubs (SimpleGraph.completeGraph _) univ r x).card : ℝ) := by
  obtain ⟨k₀, h₀⟩ := exists_nat_gt (1 / (2 - K))
  refine ⟨k₀, fun k hk => ⟨cyclicLabels_allPaths k, fun r => ?_⟩⟩
  obtain ⟨x, hlabel, hhubs⟩ := odd_clique k r
  have h : 1 < (k : ℝ) * (2 - K) :=
    (div_lt_iff₀ (sub_pos.mpr hK)).mp (h₀.trans_le (Nat.cast_le.mpr hk))
  refine ⟨x, ?_⟩
  rw [hlabel, hhubs]
  push_cast
  linarith only [h, hK]

end Hierarchy
