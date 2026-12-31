import Light.TwinRigid
import Light.TwinOpen

namespace Light.Twin

theorem row_param (M : ℕ → ℕ) {j : ℕ} {x y : X (plan M)} (e : edge (plan M) j x y)
    (g : (system M).good j) :
    ∃ a : Set.Icc (0:ℝ) 1 → ℕ, (∀ t, a t ≤ (plan M j).w) ∧ ∀ s t,
      |dist (leaf (plan M) j x y (a s)) (leaf (plan M) j x y (a t)) / d (plan M) j -
        dist s t| ≤ 2 * (system M).ε j := by
  let P := plan M j
  have hw : P.w + 1 = P.n := by
    change (plan M j).n ≤ 2*(plan M j).w at g
    unfold P plan at *
    split <;> rename_i h
    · exact (tree _).property.2.1
    · simp [h,line] at g
  let n : ℝ := P.n
  have hn : 0 < n := by unfold n; exact_mod_cast P.pos
  let a (t : Set.Icc (0:ℝ) 1) := min ⌊t.val*n⌋₊ P.w
  have ha (t) : a t ≤ P.w := min_le_right _ _
  have close (t : Set.Icc (0:ℝ) 1) : dist ((a t:ℝ)/n) t.val ≤ 1/n := by
    have lo : (a t:ℝ) ≤ t.val*n := (Nat.cast_le.mpr (min_le_left _ _)).trans
      (Nat.floor_le (mul_nonneg t.property.1 hn.le))
    have hi : t.val*n ≤ (a t:ℝ)+1 := by
      unfold a
      rcases min_choice ⌊t.val*n⌋₊ P.w with h|h
      · rw [h]; exact (Nat.lt_floor_add_one _).le
      · rw [h,show (P.w:ℝ)+1 = n by unfold n; exact_mod_cast hw]
        exact mul_le_of_le_one_left hn.le t.property.2
    rw [Real.dist_eq,abs_of_nonpos (sub_nonpos.mpr ((div_le_iff₀ hn).mpr lo)),
      neg_sub,sub_le_iff_le_add,← add_div,(le_div_iff₀ hn)]
    linarith
  have row (s t) (le : a s ≤ a t) :
      dist (leaf (plan M) j x y (a s)) (leaf (plan M) j x y (a t)) / d (plan M) j =
        dist ((a s:ℝ)/n) ((a t:ℝ)/n) := by
    rw [e.exact_row le (ha t),dist_comm ((a s:ℝ)/n),Real.dist_eq,← sub_div,
      abs_of_nonneg (div_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr le)) hn.le)]
    apply (div_eq_div_iff (dp _ _).ne' hn.ne').mpr
    have H : 2*n*d (plan M) (j+1) = d (plan M) j := ratio _ _
    linear_combination ((a t:ℝ)-a s)*H
  refine ⟨a,ha,?_⟩
  intro s t
  have eq : dist (leaf (plan M) j x y (a s)) (leaf (plan M) j x y (a t)) / d (plan M) j =
      dist ((a s:ℝ)/n) ((a t:ℝ)/n) := by
    rcases le_total (a s) (a t) with h|h
    · exact row s t h
    · rw [dist_comm,row t s h,dist_comm]
  rw [eq,two_mul]
  rw [← Real.dist_eq]
  exact (dist_dist_dist_le _ _ _ _).trans (add_le_add (close s) (close t))

end Light.Twin
