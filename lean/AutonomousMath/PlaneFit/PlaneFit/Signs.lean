import PlaneFit.Trail

/-!
# Relative signs of vertical differences

Four squared differences estimate twice the product of two oriented
increments. Each comparison made beyond its error bound has the correct
relative sign. For any consistent choice of signs, the two orientation
factors can therefore differ only when this product is small.
-/

namespace PlaneFit

variable {V : Type*}

/-- Maximum of the four error scales used in a comparison. -/
noncomputable def crossScale (r : V → V → ℝ) (i j k l : V) : ℝ :=
  max (max (r i k) (r j l)) (max (r i l) (r j k))

/-- The alternating sum that estimates twice the product. -/
noncomputable def crossSum (Q : V → V → ℝ) (i j k l : V) : ℝ :=
  Q i l + Q j k - Q i k - Q j l

/-- Constraints on the signs using only the input arrays. -/
def Signs (Q r s : V → V → ℝ) : Prop :=
  (∀ i j, s j i = -s i j) ∧
  (∀ i j, Q i j ≤ 200 * r i j → s i j = 0) ∧
  (∀ i j, 200 * r i j < Q i j → s i j = 1 ∨ s i j = -1) ∧
  (∀ i j k l, 200 * r i j < Q i j → 200 * r k l < Q k l →
    (400 * crossScale r i j k l < crossSum Q i j k l → s i j = s k l) ∧
    (crossSum Q i j k l < -(400 * crossScale r i j k l) → s i j = -s k l))

variable {Q r s : V → V → ℝ} {h : V → ℝ}

theorem Signs.skew (hs : Signs Q r s) (i j : V) : s j i = -s i j := hs.1 i j

theorem Signs.small (hs : Signs Q r s) (i j : V) (a : Q i j ≤ 200 * r i j) :
    s i j = 0 := hs.2.1 i j a

theorem Signs.large (hs : Signs Q r s) (i j : V) (a : 200 * r i j < Q i j) :
    s i j = 1 ∨ s i j = -1 := hs.2.2.1 i j a

theorem Signs.abs_le_one (hs : Signs Q r s) (i j : V) : |s i j| ≤ 1 := by
  rcases le_or_gt (Q i j) (200 * r i j) with a | a
  · simp [hs.small i j a]
  rcases hs.large i j a with e | e <;> simp [e]

theorem cross_error (err : ∀ i j, |Q i j - (h j - h i)^2| ≤ 100 * r i j) (i j k l : V) :
    |crossSum Q i j k l - 2 * ((h j - h i) * (h l - h k))| ≤
      400 * crossScale r i j k l := by
  let R := crossScale r i j k l
  have hik : r i k ≤ R := (le_max_left _ _).trans (le_max_left _ _)
  have hjl : r j l ≤ R := (le_max_right _ _).trans (le_max_left _ _)
  have hil : r i l ≤ R := (le_max_left _ _).trans (le_max_right _ _)
  have hjk : r j k ≤ R := (le_max_right _ _).trans (le_max_right _ _)
  have a := abs_le.mp (err i l)
  have b := abs_le.mp (err j k)
  have c := abs_le.mp (err i k)
  have d := abs_le.mp (err j l)
  rw [show 2 * ((h j - h i) * (h l - h k)) =
    (h l - h i)^2 + (h k - h j)^2 - (h k - h i)^2 - (h l - h j)^2 by ring]
  unfold crossSum
  apply abs_le.mpr
  constructor
  · linarith only [a.1, b.1, c.2, d.2, hik, hjl, hil, hjk]
  · linarith only [a.2, b.2, c.1, d.1, hik, hjl, hil, hjk]

private noncomputable def direction (x : ℝ) : ℝ := if 0 ≤ x then 1 else -1

private theorem direction_mul (x : ℝ) : direction x * x = |x| := by
  rcases le_or_gt 0 x with h | h
  · simp [direction, h, abs_of_nonneg h]
  · simp [direction, not_le.mpr h, abs_of_neg h]

private theorem direction_match {x y : ℝ} (h : 0 < x * y) :
    direction x = direction y := by
  rcases mul_pos_iff.mp h with ⟨hx, hy⟩ | ⟨hx, hy⟩
  · simp [direction, hx.le, hy.le]
  · simp [direction, not_le.mpr hx, not_le.mpr hy]

private theorem direction_opposite {x y : ℝ} (h : x * y < 0) :
    direction x = -direction y := by
  rcases mul_neg_iff.mp h with ⟨hx, hy⟩ | ⟨hx, hy⟩
  · simp [direction, hx.le, not_le.mpr hy]
  · simp [direction, not_le.mpr hx, hy.le]

/-- The true height differences witness feasibility, including the
constraints on reversed pairs. -/
theorem signs_exist (hQ : ∀ i j, Q i j = Q j i) (hsym : ∀ i j, r i j = r j i)
    (hr : ∀ i j, 0 < r i j)
    (err : ∀ i j, |Q i j - (h j - h i)^2| ≤ 100 * r i j) :
    ∃ s, Signs Q r s := by
  let s := fun i j => if 200 * r i j < Q i j then direction (h j - h i) else 0
  have active (i j) (a : 200 * r i j < Q i j) : s i j = direction (h j - h i) :=
    ite_eq_left a
  refine ⟨s, ?_, ?_, ?_, ?_⟩
  · intro i j
    unfold s
    rw [hQ j i, hsym j i]
    by_cases a : 200 * r i j < Q i j
    · rw [ite_eq_left a, ite_eq_left a]
      have hp : 0 < (h j - h i)^2 := by
        linarith only [a, (abs_le.mp (err i j)).2, hr i j]
      apply direction_opposite
      rw [show (h i - h j) * (h j - h i) = -((h j - h i)^2) by ring]
      exact neg_lt_zero.mpr hp
    · simp [a]
  · intro i j a
    exact ite_eq_right (not_lt.mpr a)
  · intro i j a
    rw [active i j a]
    unfold direction
    split <;> simp
  · intro i j k l a b
    rw [active i j a, active k l b]
    have e := abs_le.mp (cross_error err i j k l)
    constructor
    · intro high
      exact direction_match (by linarith only [e.2, high])
    · intro low
      exact direction_opposite (by linarith only [e.1, low])

/-- A discrepancy between orientation factors must occur within the
error scale of the comparison. -/
private theorem factor_error (hs : Signs Q r s)
    (err : ∀ i j, |Q i j - (h j - h i)^2| ≤ 100 * r i j)
    (i j k l : V) (a : 200 * r i j < Q i j) (b : 200 * r k l < Q k l)
    (hd : s i j * direction (h j - h i) ≠ s k l * direction (h l - h k)) :
    |h j - h i| * |h l - h k| ≤ 400 * crossScale r i j k l := by
  have d := hs.2.2.2 i j k l a b
  have e := abs_le.mp (cross_error err i j k l)
  have nonneg := (abs_nonneg _).trans (cross_error err i j k l)
  rw [← abs_mul]
  apply le_of_not_gt
  intro big
  apply hd
  rcases lt_abs.mp big with pos | neg
  · rw [d.1 (by linarith only [e.1, pos]), direction_match (nonneg.trans_lt pos)]
  · have hneg : (h j - h i) * (h l - h k) < 0 := by linarith only [nonneg, neg]
    rw [d.2 (by linarith only [e.2, neg]), direction_opposite hneg, neg_mul_neg]

/-- Every feasible system of signs admits orientation factors. For any
two large true increments with different factors, their product is
controlled by a common upper bound on the six pair scales. -/
theorem Signs.orientation (hs : Signs Q r s) (hr : ∀ i j, 0 < r i j)
    (err : ∀ i j, |Q i j - (h j - h i)^2| ≤ 100 * r i j) :
    ∃ τ : V → V → ℝ, (∀ i j, |τ i j| ≤ 1) ∧
      (∀ i j, 200 * r i j < Q i j →
        τ i j * (h j - h i) = s i j * |h j - h i|) ∧
      (∀ i j k l (R : ℝ), r i j ≤ R → r k l ≤ R → r i k ≤ R → r i l ≤ R →
        r j k ≤ R → r j l ≤ R →
        10000 * r i j < (h j - h i)^2 → 10000 * r k l < (h l - h k)^2 →
        τ i j ≠ τ k l → |h j - h i| * |h l - h k| ≤ 1600 * R) := by
  refine ⟨fun i j => s i j * direction (h j - h i), ?_, ?_, ?_⟩
  · intro i j
    have hu : |direction (h j - h i)| = 1 := by
      unfold direction
      split <;> simp
    rw [abs_mul, hu, mul_one]
    exact hs.abs_le_one i j
  · intro i j _
    rw [mul_assoc, direction_mul]
  · intro i j k l R _ _ hik hil hjk hjl a b hd
    have active (u v : V) (p : 10000 * r u v < (h v - h u)^2) :
        200 * r u v < Q u v := by linarith only [p, hr u v, (abs_le.mp (err u v)).1]
    have bound : crossScale r i j k l ≤ R := max_le (max_le hik hjl) (max_le hil hjk)
    exact (factor_error hs err i j k l (active i j a) (active k l b) hd).trans
      (by linarith only [bound, (hr i k).trans_le hik])

end PlaneFit
