import Mathlib.Combinatorics.Pigeonhole

namespace RootedBallCounts
open Finset
variable {V : Type*}

def starBound (m : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => m * starBound m n + 1

theorem stars (m : ℕ) (d : V → V → ℕ) (hd : ∀ x y, d x y < m)
    (sym : ∀ x y, d x y = d y x) (n : ℕ) (S : Finset V)
    (large : starBound m n < S.card) :
    ∃ T ⊆ S, T.card = n ∧ ∃ f : V → ℕ, (∀ x ∈ T, f x < m) ∧
      ∀ x ∈ T, ∀ y ∈ T, x ≠ y → d x y = f x ∨ d x y = f y := by
  classical
  induction n generalizing S with
  | zero => exact ⟨∅, empty_subset _, card_empty, fun _ => 0, by simp, by simp⟩
  | succ n ih =>
    obtain ⟨x, hx⟩ := card_pos.mp (Nat.zero_lt_of_lt large)
    rw [starBound] at large
    have lt : (range m).card * starBound m n < (S.erase x).card := by
      rw [card_range, card_erase_of_mem hx]
      omega
    obtain ⟨k, hk, h⟩ := exists_lt_card_fiber_of_mul_lt_card_of_maps_to
      (f := d x) (fun y _ => mem_range.mpr (hd x y)) lt
    obtain ⟨T, sub, card, f, hf, pairs⟩ := ih _ h
    have ht (y : V) (hy : y ∈ T) : y ≠ x ∧ y ∈ S ∧ d x y = k := by
      simpa [and_assoc] using sub hy
    have out : x ∉ T := fun hh => (ht x hh).1 rfl
    refine ⟨insert x T, insert_subset hx (fun y hy => (ht y hy).2.1),
      by rw [card_insert_of_notMem out, card], fun y => if y = x then k else f y, ?_, ?_⟩
    · intro y hy
      rcases mem_insert.mp hy with rfl | hy
      · simpa using mem_range.mp hk
      · simpa [(ht y hy).1] using hf y hy
    · intro y hy z hz ne
      rcases mem_insert.mp hy with rfl | hyT <;> rcases mem_insert.mp hz with rfl | hz
      · exact False.elim (ne rfl)
      · exact Or.inl (by simpa using (ht z hz).2.2)
      · exact Or.inr (by simpa using (sym y z).trans (ht y hyT).2.2)
      · simpa [(ht y hyT).1, (ht z hz).1] using pairs y hyT z hz ne

theorem four_same (m : ℕ) (d : V → V → ℕ) (hd : ∀ x y, d x y < m)
    (sym : ∀ x y, d x y = d y x) (S : Finset V)
    (large : starBound m (m*3+1) < S.card) :
    ∃ T ⊆ S, 3 < T.card ∧ ∃ k, ∀ x ∈ T, ∀ y ∈ T, x ≠ y → d x y = k := by
  classical
  obtain ⟨T, sub, card, f, hf, pairs⟩ := stars m d hd sym _ S large
  obtain ⟨k, _, h⟩ := exists_lt_card_fiber_of_mul_lt_card_of_maps_to
    (f := f) (t := range m) (s := T) (n := 3) (fun y hy => mem_range.mpr (hf y hy))
    (by rw [card_range, card]; omega)
  refine ⟨_, (filter_subset _ _).trans sub, h, k, ?_⟩
  intro x hx y hy ne
  obtain ⟨hx', ex⟩ := mem_filter.mp hx
  obtain ⟨hy', ey⟩ := mem_filter.mp hy
  exact (pairs x hx' y hy' ne).elim (·.trans ex) (·.trans ey)
end RootedBallCounts
