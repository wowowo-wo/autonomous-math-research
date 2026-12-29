import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Int.Basic
import Mathlib.Order.Interval.Finset.Nat

/-!
# Integer shifts with no short relation

Words of at most R signed indices realize every coefficient vector of
one-norm at most R. Assigning shifts one at a time then costs at most
one forbidden value per vector.
-/

namespace IntervalLink
open Finset

/-- No nontrivial integer relation of one-norm at most R. -/
def Independent {d : ℕ} (R : ℕ) (a : Fin (2*d) → ℕ) : Prop :=
  ∀ z : Fin (2*d) → ℤ, (∑ s, |z s|) ≤ (R : ℤ) →
    (∑ s, z s * (a s : ℤ)) = 0 → ∀ s, z s = 0

private def shift {n : ℕ} (w : Fin n → ℤ) (e : ℤ) (i : Fin n) : Fin n → ℤ :=
  Function.update w i (w i + e)

/-- Append either a blank or a single signed index to the previous word. -/
private theorem signed_words (n R : ℕ) :
    ∃ C : Finset (Fin n → ℤ), C.card ≤ (2*n+1)^R ∧
      ∀ z : Fin n → ℤ, (∑ i, |z i|) ≤ (R : ℤ) → z ∈ C := by
  classical
  induction R with
  | zero =>
    refine ⟨{fun _ => 0}, by simp, fun z hz => mem_singleton.mpr ?_⟩
    funext i
    have hi : |z i| ≤ ∑ j, |z j| :=
      single_le_sum (fun j _ => abs_nonneg (z j)) (mem_univ i)
    exact abs_eq_zero.mp (le_antisymm (hi.trans hz) (abs_nonneg _))
  | succ R ih =>
    obtain ⟨C, hC, hc⟩ := ih
    let next (w : Fin n → ℤ) :=
      insert w (univ.image (shift w 1) ∪ univ.image (shift w (-1)))
    refine ⟨C.biUnion next, ?_, ?_⟩
    · have hn (w : Fin n → ℤ) : (next w).card ≤ 2*n+1 := by
        apply (card_insert_le _ _).trans
        apply Nat.add_le_add_right
        rw [Nat.two_mul]
        apply (card_union_le _ _).trans
        exact Nat.add_le_add (card_image_le.trans (by simp)) (card_image_le.trans (by simp))
      calc
        _ ≤ ∑ w ∈ C, (next w).card := card_biUnion_le
        _ ≤ ∑ _w ∈ C, (2*n+1) := sum_le_sum fun w _ => hn w
        _ = C.card * (2*n+1) := by simp
        _ ≤ (2*n+1)^(R+1) := by rw [pow_succ]; exact Nat.mul_le_mul_right _ hC
    intro z hz
    by_cases bound : (∑ i, |z i|) ≤ (R : ℤ)
    · exact mem_biUnion.mpr ⟨z, hc z bound, mem_insert_self _ _⟩
    have h : ∃ i, z i ≠ 0 := by
      by_contra no
      have h0 (i : Fin n) : z i = 0 := by
        by_contra ne
        exact no ⟨i, ne⟩
      exact bound (by simp [h0])
    obtain ⟨i, hi⟩ := h
    let e : ℤ := if z i < 0 then -1 else 1
    let w := Function.update z i (z i - e)
    have wi : w i = z i - e := Function.update_self _ _ _
    have hi' : |w i| + 1 = |z i| := by
      rw [wi]
      unfold e
      split
      · rw [abs_of_nonpos (by omega), abs_of_nonpos (by omega)]
        omega
      · rw [abs_of_nonneg (by omega), abs_of_nonneg (by omega)]
        omega
    have hw : (∑ j, |w j|) ≤ (R : ℤ) := by
      have er : (∑ j ∈ univ.erase i, |w j|) = ∑ j ∈ univ.erase i, |z j| := by
        refine sum_congr rfl (fun j hj => ?_)
        rw [show w j = z j from Function.update_of_ne (mem_erase.mp hj).1 _ _]
      rw [← add_sum_erase _ _ (mem_univ i), er]
      rw [← add_sum_erase _ _ (mem_univ i)] at hz
      omega
    have back : shift w e i = z := by
      funext j
      by_cases hj : j = i
      · simp [hj, shift, wi]
      simp [shift, hj, w]
    refine mem_biUnion.mpr ⟨w, hc w hw, mem_insert_of_mem (mem_union.mpr ?_)⟩
    have he : e = 1 ∨ e = -1 := by unfold e; split <;> simp
    rcases he with pos | neg
    · rw [pos] at back
      exact Or.inl (mem_image.mpr ⟨i, mem_univ _, back⟩)
    · rw [neg] at back
      exact Or.inr (mem_image.mpr ⟨i, mem_univ _, back⟩)

/-- For each partial assignment, forbid the value that would cancel the
partial sum of a vector with nonzero coefficient at the next index. -/
private theorem avoid {n M : ℕ} (C : Finset (Fin n → ℤ)) (small : C.card < M)
    (S : Finset (Fin n)) :
    ∃ a : Fin n → ℕ, (∀ i, 1 ≤ a i ∧ a i ≤ M) ∧ ∀ z ∈ C,
      (∑ i ∈ S, z i * (a i : ℤ)) = 0 → ∀ i ∈ S, z i = 0 := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨fun _ => 1, fun _ => ⟨le_rfl, show 1 ≤ M by omega⟩, by simp⟩
  | @insert i S hi ih =>
    obtain ⟨a, ha, good⟩ := ih
    let f (z : Fin n → ℤ) : ℤ := ∑ j ∈ S, z j * (a j : ℤ)
    let root (z : Fin n → ℤ) := (-f z / z i).toNat
    have hcard : (C.image root).card < (Icc 1 M).card := by
      rw [Nat.card_Icc, Nat.add_sub_cancel]
      exact card_image_le.trans_lt small
    obtain ⟨x, hx, out⟩ := exists_mem_notMem_of_card_lt_card hcard
    let b := Function.update a i x
    have bi : b i = x := Function.update_self _ _ _
    refine ⟨b, ?_, ?_⟩
    · intro j
      by_cases hj : j = i
      · rw [hj, bi]
        exact mem_Icc.mp hx
      rw [show b j = a j from Function.update_of_ne hj _ _]
      exact ha j
    intro z hz eq
    have sub : (∑ j ∈ S, z j * (b j : ℤ)) = f z := by
      refine sum_congr rfl (fun j hj => ?_)
      have ne : j ≠ i := fun e => hi (e ▸ hj)
      rw [show b j = a j from Function.update_of_ne ne _ _]
    rw [sum_insert hi, sub, bi] at eq
    have zi : z i = 0 := by
      by_contra nz
      apply out
      refine mem_image.mpr ⟨z, hz, ?_⟩
      unfold root
      rw [neg_eq_of_add_eq_zero_left eq, Int.mul_ediv_cancel_left _ nz, Int.toNat_natCast]
    rw [zi, Int.zero_mul, Int.zero_add] at eq
    intro j hj
    rcases mem_insert.mp hj with rfl | hj
    · exact zi
    exact good z hz eq j hj

/-- The shifts can all be chosen in the prescribed range for every d and R,
including a zero-dimensional alphabet or zero-length words. -/
theorem shifts (d R : ℕ) :
    ∃ M : ℕ, 0 < M ∧ M ≤ 2 * (4*d+1)^R ∧ ∃ a : Fin (2*d) → ℕ,
      (∀ s, 1 ≤ a s ∧ a s ≤ M) ∧ Independent R a := by
  obtain ⟨C, hC, cover⟩ := signed_words (2*d) R
  rw [show 2*(2*d) = 4*d by omega] at hC
  have pos : 0 < (4*d+1)^R := Nat.pow_pos (by omega)
  let M := 2 * (4*d+1)^R
  have bound : C.card < M := by unfold M; omega
  obtain ⟨a, ha, good⟩ := avoid C bound univ
  exact ⟨M, by omega, le_rfl, a, ha, fun z hz eq i =>
    good z (cover z hz) eq i (mem_univ i)⟩

end IntervalLink
