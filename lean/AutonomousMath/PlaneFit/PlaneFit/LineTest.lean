import PlaneFit.Trail

/-!
# Testing a table of squared distances on the line

Fix a label `o` and a label `b` maximizing the entry in its row. For a
positive baseline, subtracting the two rows determines each coordinate up
to a common shift. Squaring the resulting pairwise differences gives a
test using only polynomial identities in the table entries.

For an integer table, these identities have integer defects. A sufficiently
accurate approximate realization forces all the defects to vanish.
-/

namespace PlaneFit

variable {V : Type*}

/-- The test uses a zero baseline only when the entire table vanishes. -/
def LineTest (Q : V → V → ℝ) (o b : V) : Prop :=
  (∀ i, 0 ≤ Q o i) ∧
  (Q o b = 0 → ∀ i j, Q i j = 0) ∧
  (Q o b ≠ 0 → ∀ i j,
    (Q o i - Q i b - Q o j + Q j b)^2 = 4 * Q o b * Q i j)

private theorem line_identity (o b i j : ℝ) :
    ((o - i)^2 - (i - b)^2 - (o - j)^2 + (j - b)^2)^2 =
      4 * (o - b)^2 * (i - j)^2 := by
  rw [show (o - i)^2 - (i - b)^2 - (o - j)^2 + (j - b)^2 =
    2 * (b - o) * (i - j) by ring]
  ring

/-- A positive baseline recovers the coordinates explicitly. No symmetry
assumption is needed since the test checks every ordered pair. -/
theorem line_test_iff (Q : V → V → ℝ) (o b : V) (hmax : ∀ i, Q o i ≤ Q o b) :
    LineTest Q o b ↔ ∃ y : V → ℝ, ∀ i j, Q i j = (y i - y j)^2 := by
  constructor
  · rintro ⟨hn, hz, he⟩
    by_cases h : Q o b = 0
    · exact ⟨fun _ => 0, fun i j => by simp [hz h i j]⟩
    have hp := lt_of_le_of_ne (hn b) (Ne.symm h)
    have hd : 0 < 2 * Real.sqrt (Q o b) := mul_pos (by norm_num) (Real.sqrt_pos.mpr hp)
    refine ⟨fun i => (Q o i - Q i b) / (2 * Real.sqrt (Q o b)), fun i j => ?_⟩
    rw [← sub_div, div_pow, eq_div_iff (pow_ne_zero 2 hd.ne'), mul_pow, Real.sq_sqrt hp.le]
    rw [show Q o i - Q i b - (Q o j - Q j b) = Q o i - Q i b - Q o j + Q j b by ring,
      he h i j]
    ring
  · rintro ⟨y, hy⟩
    refine ⟨fun i => (hy o i).symm ▸ sq_nonneg _, ?_, ?_⟩
    · intro h i j
      have same (x : V) : y o = y x := by
        have hle : (y o - y x)^2 ≤ 0 := (hy o x).symm.le.trans ((hmax x).trans_eq h)
        exact sub_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hle (sq_nonneg _)))
      rw [hy, ← same i, ← same j, sub_self, zero_pow (by decide)]
    · intro _ i j
      simp only [hy]
      exact line_identity _ _ _ _

private theorem integer_zero {a : ℝ} (ha : ∃ z : ℤ, a = (z : ℝ)) (hlt : |a| < 1) :
    a = 0 := by
  obtain ⟨z, rfl⟩ := ha
  have h : ((|z| : ℤ) : ℝ) < ((0 + 1 : ℤ) : ℝ) := by simpa using hlt
  have hz := Int.le_of_lt_add_one (Int.cast_lt.mp h)
  rw [abs_eq_zero.mp (le_antisymm hz (abs_nonneg _)), Int.cast_zero]

variable {B δ : ℝ}

/-- Perturbing two factors of size at most B by at most δ changes their
product by at most 3 B δ when the error does not exceed B. -/
private theorem product_error {a b x y : ℝ}
    (hδ : 0 ≤ δ) (hδB : δ ≤ B) (ha : |a| ≤ B) (hb : |b| ≤ B)
    (hx : |a - x| ≤ δ) (hy : |b - y| ≤ δ) :
    |a * b - x * y| ≤ 3 * B * δ := by
  have hB := hδ.trans hδB
  have hx' : |x| ≤ 2 * B := by
    rw [abs_le]
    constructor <;> linarith only [hδB, abs_le.mp ha, abs_le.mp hx]
  rw [show a * b - x * y = (a - x) * b + x * (b - y) by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul]
  have e₁ := mul_le_mul hx hb (abs_nonneg _) hδ
  have e₂ := mul_le_mul hx' hy (abs_nonneg _) (show 0 ≤ 2 * B by linarith only [hB])
  linarith only [e₁, e₂]

/-- The four-term difference is at most 4 B in absolute value and has error
at most 4 δ. Thus the polynomial identity has defect at most 60 B δ. -/
private theorem line_defect (Q : V → V → ℝ) (h : V → ℝ)
    (hbound : ∀ i j, |Q i j| ≤ B) (hδ : 0 ≤ δ) (hδB : δ ≤ B)
    (herr : ∀ i j, |Q i j - (h i - h j)^2| ≤ δ) (o b i j : V) :
    |(Q o i - Q i b - Q o j + Q j b)^2 - 4 * Q o b * Q i j| ≤ 60 * B * δ := by
  let A := Q o i - Q i b - Q o j + Q j b
  let H := (h o - h i)^2 - (h i - h b)^2 - (h o - h j)^2 + (h j - h b)^2
  have hA : |A| ≤ 4 * B := by
    unfold A
    rw [abs_le]
    constructor <;> linarith only [abs_le.mp (hbound o i), abs_le.mp (hbound i b),
      abs_le.mp (hbound o j), abs_le.mp (hbound j b)]
  have hH : |A - H| ≤ 4 * δ := by
    unfold A H
    rw [abs_le]
    constructor <;> linarith only [abs_le.mp (herr o i), abs_le.mp (herr i b),
      abs_le.mp (herr o j), abs_le.mp (herr j b)]
  have h₁ := product_error (by linarith only [hδ] : 0 ≤ 4 * δ)
    (by linarith only [hδB] : 4 * δ ≤ 4 * B) hA hA hH hH
  have h₂ := product_error hδ hδB (hbound o b) (hbound i j) (herr o b) (herr i j)
  have hid : H^2 = 4 * (h o - h b)^2 * (h i - h j)^2 := line_identity _ _ _ _
  change |A^2 - 4 * Q o b * Q i j| ≤ _
  rw [abs_le]
  constructor <;> linarith only [abs_le.mp h₁, abs_le.mp h₂, hid]

/-- Every ordered pair satisfies the exact test when the table is integral
and the approximation error is below the polynomial separation bound. -/
theorem integer_line_test (Q : V → V → ℝ) (o b : V) (hmax : ∀ i, Q o i ≤ Q o b)
    (hint : ∀ i j, ∃ z : ℤ, Q i j = (z : ℝ)) (hB : 1 ≤ B)
    (hbound : ∀ i j, |Q i j| ≤ B) (hδ : 0 ≤ δ) (hgap : 1000 * B * δ < 1)
    (hfit : ∃ h : V → ℝ, ∀ i j, |Q i j - (h i - h j)^2| ≤ δ) :
    LineTest Q o b := by
  obtain ⟨h, herr⟩ := hfit
  have hsmall : 1000 * δ < 1 := by
    linarith only [hgap, mul_le_mul_of_nonneg_right hB hδ]
  have hδB : δ ≤ B := by linarith only [hsmall, hB]
  have hn (i : V) : 0 ≤ Q o i := by
    by_contra! hneg
    have he := integer_zero (hint o i) (by
      rw [abs_of_neg hneg]
      linarith only [hsmall, (abs_le.mp (herr o i)).1, sq_nonneg (h o - h i)])
    exact hneg.ne he
  refine ⟨hn, ?_, ?_⟩
  · -- A zero maximum in the base row puts all true heights within √δ
    -- of the base height, so every squared difference is at most 4 δ.
    intro hz i j
    have hnear (k : V) : (h o - h k)^2 ≤ δ := by
      linarith only [hmax k, hz, (abs_le.mp (herr o k)).1]
    have hij : (h i - h j)^2 ≤ 4 * δ := by
      linarith only [hnear i, hnear j, sq_nonneg ((h o - h i) + (h o - h j))]
    apply integer_zero (hint i j)
    rw [abs_lt]
    constructor <;> linarith only [abs_le.mp (herr i j), hij, hsmall, sq_nonneg (h i - h j)]
  · intro _ i j
    apply sub_eq_zero.mp
    apply integer_zero
    · obtain ⟨a₁, e₁⟩ := hint o i
      obtain ⟨a₂, e₂⟩ := hint i b
      obtain ⟨a₃, e₃⟩ := hint o j
      obtain ⟨a₄, e₄⟩ := hint j b
      obtain ⟨a₅, e₅⟩ := hint o b
      obtain ⟨a₆, e₆⟩ := hint i j
      refine ⟨(a₁ - a₂ - a₃ + a₄)^2 - 4 * a₅ * a₆, ?_⟩
      simp only [e₁, e₂, e₃, e₄, e₅, e₆, Int.cast_sub, Int.cast_add, Int.cast_mul,
        Int.cast_pow, Int.cast_ofNat]
    · exact (line_defect Q h hbound hδ hδB herr o b i j).trans_lt
        (by linarith only [hgap])

/-- A sufficiently accurate line realization of a bounded integer table
implies an exact realization. Finiteness is used only to find the baseline. -/
theorem integer_line_exact [Fintype V] (Q : V → V → ℝ) (o : V)
    (hint : ∀ i j, ∃ z : ℤ, Q i j = (z : ℝ)) (hB : 1 ≤ B)
    (hbound : ∀ i j, |Q i j| ≤ B) (hδ : 0 ≤ δ) (hgap : 1000 * B * δ < 1)
    (hfit : ∃ h : V → ℝ, ∀ i j, |Q i j - (h i - h j)^2| ≤ δ) :
    ∃ y : V → ℝ, ∀ i j, Q i j = (y i - y j)^2 := by
  obtain ⟨b, _, hb⟩ := Finset.exists_max_image Finset.univ (Q o) ⟨o, Finset.mem_univ o⟩
  have hmax (i : V) := hb i (Finset.mem_univ i)
  exact (line_test_iff Q o b hmax).mp
    (integer_line_test Q o b hmax hint hB hbound hδ hgap hfit)

end PlaneFit
