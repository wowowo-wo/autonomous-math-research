import Recover.VertexRead

/-! # Three tests when a row reaches the neighbor limit -/

namespace Recover.Phase
open Finset
open scoped Classical
noncomputable section

variable {X : Type} [Fintype X] {U S : Domain X} {P : Goal X} {D : ℕ}
  {k : Account U P D} {N : X → Finset X} {A : Table X} {y w : X}

/-- Add an unknown pair to the batch to ensure that the next state is smaller,
even on inputs where the entire planned batch is already known. -/
private theorem batch_miss (s : Phase k S A) (hw : ¬Known S y w)
    (R : Finset (X × X)) (a : ℝ) (size : (R.card : ℝ) + 1 ≤ a) (W : Table X → Prop)
    (hit : ∀ d, W d → ∃ q ∈ R, A q.1 q.2 ≠ d q.1 q.2) :
    Plan P S (fun d => k.bill S d + a - reward (100 * D) (W d)) := by
  let Q := insert (y,w) R
  have cost : (Q.card : ℝ) ≤ a := by
    have m : (Q.card : ℝ) ≤ R.card + 1 := by exact_mod_cast card_insert_le (y,w) R
    exact m.trans size
  refine Plan.batch Q fun d _ => ?_
  have sub : readSet S Q d ⊆ S := read_sub
  have known : Known (readSet S Q d) y w := known_read (y,w) (mem_insert_self _ _)
  refine (s.go _ sub (unknown_lt sub hw known)).mono ?_
  intro e he
  by_cases yes : W e
  · obtain ⟨q,hq,bad⟩ := hit e yes
    have gain := s.miss sub he (known_read q (mem_insert_of_mem hq)) bad
    rw [reward, ite_eq_left yes]
    linarith only [cost, gain]
  · rw [reward, ite_eq_right yes, sub_zero]
    linarith only [cost, s.save sub he]

/-- Sample a neighbor, then perform its scan with probability 1/D. -/
private theorem vertex_scan (s : Phase k S A) (hw : ¬Known S y w)
    (b : ∀ z, (N z).card ≤ D) (c : (N y).card = D) :
    Plan P S (fun d => k.bill S d + 3 - reward 50 (manyScans D N A d y)) := by
  have ne : (N y).Nonempty := card_pos.mp (c.symm ▸ k.hd)
  refine Plan.lottery (N y) ne 3 (fun x d => reward 100 (Hit N A d x y)) _ ?_ ?_
  · intro x _
    refine Plan.thin D k.hd _ ?_ (resume s.go s.sub hw)
    have size : ((scan N x y).card : ℝ) + 1 ≤ 1 + 2 * (D : ℝ) := by
      rw [add_comm]
      exact add_le_add_right (by exact_mod_cast scan_size b x y) _
    refine (batch_miss s hw (scan N x y) _ size (fun d => Hit N A d x y)
      (fun _ h => hit_scan h)).mono ?_
    intro d _
    unfold reward
    split <;> linarith
  · intro d _
    rw [reward_sum, c]
    by_cases many : manyScans D N A d y
    · rw [reward, ite_eq_left many]
      have h : (D : ℝ) ≤ 2 * ((N y).filter fun x => Hit N A d x y).card := by
        unfold manyScans at many
        exact_mod_cast many
      linarith only [h]
    · rw [reward, ite_eq_right many, mul_zero]
      positivity

/-- A uniformly sampled entry finds an error often enough when reading all
error columns at the neighbors would be too expensive. -/
private theorem vertex_entry (s : Phase k S A) (hw : ¬Known S y w) :
    Plan P S (fun d => k.bill S d + 3 - reward 50 (¬affordable D A d y)) := by
  refine Plan.lottery univ ⟨y, mem_univ _⟩ 3
    (fun v d => reward (100 * D) (A y v ≠ d y v)) _ ?_ ?_
  · intro v _
    exact batch_miss s hw {(y,v)} 3 (by simp; norm_num) (fun d => A y v ≠ d y v)
      (fun _ h => ⟨(y,v),mem_singleton_self _,h⟩)
  · intro d _
    rw [reward_sum, card_univ]
    by_cases cheap : affordable D A d y
    · rw [reward, ite_eq_right (not_not.mpr cheap), mul_zero]
      positivity
    · rw [reward, ite_eq_left cheap]
      have h : (Fintype.card X : ℝ) ≤ (errors A d y).card * (D : ℝ) := by
        exact_mod_cast le_of_not_ge cheap
      rw [mul_left_comm, filter_congr_decidable univ (fun v => A y v ≠ d y v) _]
      change (Fintype.card X : ℝ) * 50 ≤ 100 * ((errors A d y).card * (D : ℝ))
      have := Nat.cast_nonneg (α := ℝ) (Fintype.card X)
      linarith

theorem vertex_case (s : Phase k S A) (h : ¬ Full S y)
    (b : ∀ z, (N z).card ≤ D) (c : (N y).card = D)
    (z : ∀ x ∈ N y, Known S x y ∧ ¬ Full S x ∧ Charge N A S x y) :
    Plan P S (k.bill S) := by
  obtain ⟨w,hw⟩ := not_forall.mp h
  refine Plan.triple _ _ _ (vertex_scan s hw b c) (vertex_read s h hw c z)
    (vertex_entry s hw) ?_
  intro d _
  by_cases many : manyScans D N A d y <;> by_cases cheap : affordable D A d y <;>
    norm_num [reward, many, cheap]

end
end Recover.Phase
