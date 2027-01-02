import Bic.Matching

/-! # Higher rank hyperbolicity from two real coordinates -/

noncomputable section
open Finset
namespace Bic.Rank

variable {X : Type*} [PseudoMetricSpace X]

private lemma two_of_three (P Q : Fin 3 → Prop) (h : ∀ i, P i ∨ Q i) :
    ∃ i j, i ≠ j ∧ ((P i ∧ P j) ∨ (Q i ∧ Q j)) := by
  rcases h 0 with h0 | h0 <;> rcases h 1 with h1 | h1
  · exact ⟨0, 1, by decide, .inl ⟨h0, h1⟩⟩
  · rcases h 2 with h2 | h2
    · exact ⟨0, 2, by decide, .inl ⟨h0, h2⟩⟩
    · exact ⟨1, 2, by decide, .inr ⟨h1, h2⟩⟩
  · rcases h 2 with h2 | h2
    · exact ⟨1, 2, by decide, .inl ⟨h1, h2⟩⟩
    · exact ⟨0, 2, by decide, .inr ⟨h0, h2⟩⟩
  · exact ⟨0, 1, by decide, .inr ⟨h0, h1⟩⟩

/-- When a common coordinate witnesses two oriented distances, exchange the two
targets. The signed coordinate differences have the same sum after the swap. -/
private lemma swap_targets {k : ℕ} {δ : ℝ} (x : Label k → X) (a b : Label k)
    (hne : a ≠ b) (u : X → ℝ) (hu : ∀ p q, |u p - u q| ≤ dist p q)
    (ha : dist (x a) (x (flip k a)) ≤ u (x a) - u (x (flip k a)) + δ)
    (hb : dist (x b) (x (flip k b)) ≤ u (x b) - u (x (flip k b)) + δ) :
    ∃ π : Equiv.Perm (Label k), π ≠ flip k ∧
      ∑ i, dist (x i) (x (flip k i)) ≤ ∑ i, dist (x i) (x (π i)) + 2*δ := by
  refine ⟨(Equiv.swap a b).trans (flip k), ?_, ?_⟩
  · intro he
    have he' := DFunLike.congr_fun he a
    rw [Equiv.trans_apply, Equiv.swap_apply_left] at he'
    exact hne ((flip k).injective he').symm
  · rw [← sub_le_iff_le_add', ← sum_sub_distrib,
      ← sum_subset (subset_univ {a, b}) ?_, sum_pair hne,
      Equiv.trans_apply, Equiv.trans_apply, Equiv.swap_apply_left, Equiv.swap_apply_right]
    · linarith only [ha, hb, (abs_sub_le_iff.mp (hu (x a) (x (flip k b)))).1,
        (abs_sub_le_iff.mp (hu (x b) (x (flip k a)))).1]
    · intro i _ hi
      simp only [mem_insert, mem_singleton, not_or] at hi
      rw [Equiv.trans_apply, Equiv.swap_apply_of_ne_of_ne hi.1 hi.2, sub_self]

/-- A nonexpanding map to the sup plane with additive error at most a quarter
gives the Jørgensen–Lang inequality for three pairs. -/
theorem jl_of_plane (f g : X → ℝ)
    (hl : ∀ x y, max |f x - f y| |g x - g y| ≤ dist x y)
    (hu : ∀ x y, dist x y ≤ max |f x - f y| |g x - g y| + 1/4) :
    JL X 3 (3/4 : ℝ) := by
  intro x
  let P (u : X → ℝ) (i : Fin 3) :=
    dist (x (i, false)) (x (i, true)) ≤ |u (x (i, false)) - u (x (i, true))| + 1/4
  have hp (i) : P f i ∨ P g i := by
    have h := hu (x (i, false)) (x (i, true))
    rw [max_add, le_max_iff] at h
    exact h
  obtain ⟨i, j, hij, h⟩ := two_of_three (P f) (P g) hp
  obtain ⟨u, hLip, hi, hj⟩ : ∃ u : X → ℝ, (∀ p q, |u p - u q| ≤ dist p q) ∧ P u i ∧ P u j := by
    rcases h with h | h
    · exact ⟨f, fun p q => (max_le_iff.mp (hl p q)).1, h⟩
    · exact ⟨g, fun p q => (max_le_iff.mp (hl p q)).2, h⟩
  have orient (m) (hm : P u m) : ∃ a : Label 3, a.1 = m ∧
      dist (x a) (x (flip 3 a)) ≤ u (x a) - u (x (flip 3 a)) + 3/4 := by
    dsimp [P] at hm
    rw [abs_eq_max_neg, neg_sub, max_add, le_max_iff] at hm
    rcases hm with hm | hm
    · refine ⟨(m, false), rfl, ?_⟩
      simp only [flip, Equiv.coe_fn_mk, Bool.not_false]
      linarith only [hm]
    · refine ⟨(m, true), rfl, ?_⟩
      simp only [flip, Equiv.coe_fn_mk, Bool.not_true]
      rw [dist_comm]
      linarith only [hm]
  obtain ⟨a, rfl, ha⟩ := orient i hi
  obtain ⟨b, rfl, hb⟩ := orient j hj
  exact swap_targets x a b (fun he => hij (congrArg Prod.fst he)) u hLip ha hb

end Bic.Rank
