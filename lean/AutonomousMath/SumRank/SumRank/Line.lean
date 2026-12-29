import SumRank.LineSplit

/-! # The line test

The reverse implication holds with any symmetric unbounded table
vanishing on the diagonal in place of the distance on the line.
-/

namespace SumRank
noncomputable section
open Finset

variable {X Y : Type*} {d : X → X → ℝ} {e : Y → Y → ℝ} {n : ℕ} {B : ℝ}

namespace Line

private theorem reverseGap (sym : ∀ x y, d x y = d y x) {a b : Fin n → X}
    (g : Gap (fun i j => d (a i) (b j)) B) : Gap (fun i j => d (b i) (a j)) B := by
  intro q ne
  have changed : q.symm ≠ 1 := by
    intro eq
    apply ne
    apply Equiv.ext
    intro i
    have h := q.apply_symm_apply i
    rw [eq] at h
    exact h
  have fixed : (∑ i, d (b i) (a i)) = ∑ i, d (a i) (b i) :=
    sum_congr rfl fun _ _ => sym _ _
  have perm : (∑ i, d (b i) (a (q i))) = ∑ i, d (a i) (b (q.symm i)) := by
    rw [← Equiv.sum_comp q (fun i => d (a i) (b (q.symm i)))]
    simp only [Equiv.symm_apply_apply]
    exact sum_congr rfl fun _ _ => sym _ _
  rw [fixed,perm]
  exact g q.symm changed

private theorem best {M : Fin n → Fin n → ℝ} (h : Gap M B) (nn : 0 ≤ B)
    (p : Equiv.Perm (Fin n)) : (∑ i, M i (p i)) ≤ ∑ i, M i i := by
  by_cases eq : p = 1
  · rw [eq]
    exact le_rfl
  exact (sub_nonneg.mp (nn.trans (h p eq).le))

theorem necessary (h : JL (sumDist d e) n B) (nn : 0 ≤ B)
    (sd : ∀ x y, d x y = d y x) (se : ∀ x y, e x y = e y x)
    (ze : ∀ y, e y y = 0) (large : Unbounded e) : Lists d n B := by
  intro a b gap
  obtain ⟨p,q,ne,cost⟩ := split h se ze large a b
  have rev := reverseGap sd gap
  rcases ne with left|right
  · linarith only [gap p left,best rev nn q,cost]
  linarith only [rev q right,best gap nn p,cost]

end Line

theorem JL.lists_left (h : JL (sumDist d e) n B) (nn : 0 ≤ B)
    (sd : ∀ x y, d x y = d y x) (se : ∀ x y, e x y = e y x)
    (ze : ∀ y, e y y = 0) (large : Unbounded e) : Lists d n B :=
  Line.necessary h nn sd se ze large

theorem JL.lists_right (h : JL (sumDist d e) n B) (nn : 0 ≤ B)
    (sd : ∀ x y, d x y = d y x) (se : ∀ x y, e x y = e y x)
    (zd : ∀ x, d x x = 0) (large : Unbounded d) : Lists e n B :=
  h.swap.lists_left nn se sd zd large

theorem line_unbounded : Unbounded lineDist := by
  intro M
  refine ⟨M+1,0,?_⟩
  rw [lineDist,sub_zero]
  exact (lt_add_one M).trans_le (le_abs_self _)

theorem line_iff (nn : 0 ≤ B) (sym : ∀ x y, d x y = d y x) :
    JL (sumDist d lineDist) n B ↔ Lists d n B := by
  refine ⟨fun h => h.lists_left nn sym abs_sub_comm ?_ line_unbounded,Lists.line⟩
  intro y
  simp [lineDist]

end
end SumRank
