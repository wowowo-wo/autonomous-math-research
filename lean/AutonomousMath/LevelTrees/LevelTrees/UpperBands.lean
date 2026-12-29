import LevelTrees.UpperBasic

/-! # Geometric charges of a single label -/

namespace LevelTrees.Upper
open Finset
open scoped Classical
noncomputable section

variable {D m : ℝ} {p : ℕ}

theorem band_nn (hD : 0 ≤ D) (p i : ℕ) : 0 ≤ band D p i :=
  div_nonneg hD (pow_nonneg (by positivity) _)

private theorem band_next (D : ℝ) (hp : 2 ≤ p) (i : ℕ) :
    (p : ℝ) * band D p (i+1) = band D p i := by
  have h : (p : ℝ) ≠ 0 := by exact_mod_cast (by omega : p ≠ 0)
  unfold band
  rw [pow_succ,← div_div,mul_div_cancel₀ _ h]

theorem band_le (hD : 0 ≤ D) (hp : 2 ≤ p) (i : ℕ) : band D p i ≤ D := by
  have h : (2 : ℝ) ≤ p := by exact_mod_cast hp
  induction i with
  | zero => simp [band]
  | succ i ih =>
    apply le_trans _ ih
    rw [← band_next D hp i]
    exact le_mul_of_one_le_left (band_nn hD _ _) (by linarith)

def toll (D : ℝ) (p : ℕ) (m : ℝ) (i : ℕ) :=
  if band D p (i+1) ≤ m then band D p i else 0

theorem toll_nn (hD : 0 ≤ D) (p : ℕ) (m : ℝ) (i : ℕ) : 0 ≤ toll D p m i := by
  unfold toll
  split
  · exact band_nn hD _ _
  · exact le_rfl

private theorem bands_total (hD : 0 ≤ D) (hp : 2 ≤ p) (n : ℕ) :
    ((p : ℝ)-1) * (∑ i ∈ range n, band D p i) ≤ p*D := by
  have eq : ((p : ℝ)-1) * (∑ i ∈ range n, band D p i) = p*(D-band D p n) := by
    induction n with
    | zero => simp [band]
    | succ i ih =>
      rw [sum_range_succ,mul_add,ih]
      linarith only [band_next D hp i]
  rw [eq]
  exact mul_le_mul_of_nonneg_left (sub_le_self _ (band_nn hD _ _)) (Nat.cast_nonneg _)

/-- The first level which sees the label has cap at most p times the label.
All subsequent levels form a geometric tail. -/
theorem toll_total (hD : 0 ≤ D) (hp : 2 ≤ p) (hm : 0 ≤ m) (n : ℕ) :
    ∑ i ∈ range n, toll D p m i ≤ ((p : ℝ)+2)*m := by
  induction n generalizing D with
  | zero => simp only [range_zero,sum_empty]; positivity
  | succ n ih =>
    by_cases active : band D p 1 ≤ m
    · have h : (2 : ℝ) ≤ p := by exact_mod_cast hp
      have top : D ≤ p*m := by
        have eq := band_next D hp 0
        rw [show band D p 0 = D by simp [band]] at eq
        rw [← eq]
        exact mul_le_mul_of_nonneg_left active (Nat.cast_nonneg _)
      have coef : (p : ℝ)*p ≤ (p-1:ℝ)*(p+2) := by linarith
      refine le_trans (b := ∑ i ∈ range (n+1), band D p i) ?_ ?_
      · apply sum_le_sum
        intro i _
        unfold toll
        split
        · exact le_rfl
        exact band_nn hD _ _
      apply le_of_mul_le_mul_left _ (show (0 : ℝ) < p-1 by linarith)
      exact (bands_total hD hp _).trans (by
        rw [← mul_assoc]
        exact (mul_le_mul_of_nonneg_left top (Nat.cast_nonneg p)).trans
          (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right coef hm))
    · have sh (i : ℕ) : band (D/p) p i = band D p (i+1) := by
        unfold band
        rw [div_div,pow_succ']
      have eq (i : ℕ) : toll D p m (i+1) = toll (D/p) p m i := by
        simp only [toll,sh]
      rw [sum_range_succ']
      simp only [eq,show toll D p m 0 = 0 from ite_eq_right active,add_zero]
      exact ih (div_nonneg hD (Nat.cast_nonneg _))

theorem label_toll (p : ℕ) (hm : 0 ≤ m) (top : m ≤ D) :
    m ≤ (if 0 < m then band D p p else 0) + ∑ i ∈ range p, toll D p m i := by
  have hD := hm.trans top
  have tail (n : ℕ) : 0 ≤ ∑ i ∈ range n, toll D p m i :=
    sum_nonneg fun _ _ => toll_nn hD _ _ _
  rcases hm.eq_or_lt with z|pos
  · rw [ite_eq_right (not_lt_of_ge z.ge),zero_add]
    exact z.ge.trans (tail _)
  rw [ite_eq_left pos]
  suffices ∀ n : ℕ, m ≤ band D p n + ∑ i ∈ range n, toll D p m i from this p
  intro n
  induction n with
  | zero => simpa [band] using top
  | succ n ih =>
    by_cases l : band D p (n+1) ≤ m
    · rw [sum_range_succ,show toll D p m n = band D p n from ite_eq_left l]
      linarith only [ih,band_nn hD p (n+1)]
    exact (le_of_not_ge l).trans (le_add_of_nonneg_right (tail _))

end
end LevelTrees.Upper
