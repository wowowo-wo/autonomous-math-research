import IntervalLink.CutAcross

/-! # Balanced recursion on the ordered labels -/

noncomputable section

namespace IntervalLink.Cut

open Finset

variable {V : Type*} [LinearOrder V] {d : V → V → ℝ} {z : ℝ}

/-- Split off the first `m` labels in their original order. -/
theorem divide (S : Finset V) (m : ℕ) (hm : m ≤ S.card) :
    ∃ A B : Finset V, A ∪ B = S ∧ A.card = m ∧ A.card + B.card = S.card ∧
      ∀ x ∈ A, ∀ y ∈ B, x < y := by
  induction m generalizing S with
  | zero => exact ⟨∅, S, by simp⟩
  | succ m ih =>
    have hp : S.Nonempty := card_pos.mp (by omega)
    let a := S.min' hp
    have ha : a ∈ S := min'_mem _ _
    have hcard := card_erase_of_mem ha
    obtain ⟨A, B, he, hA, hab, hlt⟩ := ih (S.erase a) (by omega)
    have hne : a ∉ A := by
      intro h
      have : a ∈ S.erase a := he ▸ mem_union_left B h
      exact (mem_erase.mp this).1 rfl
    refine ⟨insert a A, B, ?_, ?_, ?_, ?_⟩
    · rw [insert_union, he, insert_erase ha]
    · rw [card_insert_of_notMem hne, hA]
    · rw [card_insert_of_notMem hne]
      omega
    · intro x hx y hy
      rcases mem_insert.mp hx with rfl | hx'
      · have h : y ∈ S.erase a := he ▸ mem_union_right A hy
        obtain ⟨hne', hy'⟩ := mem_erase.mp h
        exact lt_of_le_of_ne (min'_le S y hy') hne'.symm
      · exact hlt x hx' y hy

private theorem recursive_bound (hd : Metric d) (hz : 0 < z) (hz' : z ≤ 1 / 2)
    (h : ℕ) (S : Finset V) (hs : S.card ≤ 2 ^ h) :
    ∃ E : Finset (V × V), E.card ≤ (1 + 6 * window z) * S.card * h ∧
      ∀ x ∈ S, ∀ y ∈ S, x < y → ∀ c,
        ConstantOn d E x y ((2 + 8 * z) * d x y) c → (c x ↔ c y) := by
  induction h generalizing S with
  | zero =>
    rw [pow_zero] at hs
    refine ⟨∅, by simp, ?_⟩
    intro x hx y hy hlt
    exact (hlt.ne (card_le_one.mp hs x hx y hy)).elim
  | succ h ih =>
    obtain ⟨A, B, he, hsize, hsum, ha⟩ := divide S (S.card / 2) (by omega)
    have hA : A ⊆ S := he ▸ subset_union_left
    have hB : B ⊆ S := he ▸ subset_union_right
    rw [pow_succ] at hs
    obtain ⟨L, hL, left⟩ := ih A (by omega)
    obtain ⟨R, hR, right⟩ := ih B (by omega)
    obtain ⟨F, hF, bridge⟩ := across hd hA hB ha hz hz'
    let E := (L ∪ R) ∪ F
    have hle : L ⊆ E := subset_union_left.trans subset_union_left
    have hre : R ⊆ E := subset_union_right.trans subset_union_left
    have hfe : F ⊆ E := subset_union_right
    refine ⟨E, ?_, ?_⟩
    · refine (card_union_le _ _).trans ((Nat.add_le_add
        ((card_union_le _ _).trans (Nat.add_le_add hL hR)) hF).trans ?_)
      rw [← Nat.add_mul, ← Nat.mul_add, hsum, Nat.mul_succ]
    intro x hx y hy hlt c hc
    rw [← he, mem_union] at hx hy
    rcases hx with hx | hx <;> rcases hy with hy | hy
    · exact left x hx y hy hlt c (restrict_color hc hle le_rfl le_rfl le_rfl)
    · exact bridge x hx y hy c (restrict_color hc hfe le_rfl le_rfl le_rfl)
    · exact (hlt.not_ge (ha y hy x hx).le).elim
    · exact right x hx y hy hlt c (restrict_color hc hre le_rfl le_rfl le_rfl)

def depth (n : ℕ) : ℕ := ⌈Real.log n / Real.log 2⌉₊

theorem pow_depth (n : ℕ) : n ≤ 2 ^ depth n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact Nat.zero_le _
  have h : (n : ℝ) ≤ 2 ^ depth n := ceil_pow (by exact_mod_cast hn) (by norm_num)
  exact_mod_cast h

/-- One linear size estimate per level of the balanced recursion. -/
theorem balanced [Fintype V] (hd : Metric d) (hz : 0 < z) (hz' : z ≤ 1 / 2) :
    ∃ E : Finset (V × V), Serves d E (2 + 8 * z) ∧
      E.card ≤ (1 + 6 * window z) * Fintype.card V * depth (Fintype.card V) := by
  obtain ⟨E, hcard, he⟩ := recursive_bound hd hz hz' (depth (Fintype.card V))
    univ (by rw [card_univ]; exact pow_depth _)
  rw [card_univ] at hcard
  exact ⟨E, (fun x y => he x (mem_univ x) y (mem_univ y)), hcard⟩

end IntervalLink.Cut
