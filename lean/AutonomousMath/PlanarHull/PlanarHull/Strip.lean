import PlanarHull.Rows

/-! # A potential for distances on the central column -/

namespace PlanarHull.Rows
noncomputable section

variable (R : Rows) (D l u : ℕ)

/-- On the segment of interest the rows all have width D. -/
def Constant : Prop := ∀ j : ℕ, l ≤ j → j < u → R.width j = D

private def countIn (y : ℤ) : ℕ := min u (max l (R.rank y))

private def clip (x z : ℤ) : ℤ :=
  let w := max (0 : ℤ) ((D : ℤ) - x.natAbs)
  max (-w) (min w z)

private def level (p : Pt) : ℤ :=
  p.2 + clip D p.1 ((R.countIn l u p.2 : ℤ) - l - D)

private theorem clip_east (x z : ℤ) : (clip D (x+1) z - clip D x z).natAbs ≤ 1 := by
  dsimp [clip]
  omega

private theorem clip_rise (x z : ℤ) :
    (1 + clip D x (z+1) - clip D x z).natAbs ≤ if x.natAbs < D then 2 else 1 := by
  dsimp [clip]
  split <;> omega

private theorem advance_in (band : R.Constant D l u) (y : ℤ) :
    R.countIn l u (y+1) = R.countIn l u y ∨
    R.countIn l u (y+1) = R.countIn l u y + 1 ∧ R.widthAt y = D := by
  unfold countIn widthAt
  rw [R.advance]
  split
  · by_cases lo : l ≤ R.rank y
    · by_cases hi : R.rank y < u
      · right
        exact ⟨by omega, band _ lo hi⟩
      · left; omega
    · left; omega
  · left; omega

private theorem level_north (band : R.Constant D l u) (x y : ℤ) :
    (R.level D l u (x,y+1) - R.level D l u (x,y)).natAbs ≤ toll R.widthAt x y := by
  dsimp only [level]
  rcases R.advance_in D l u band y with same | ⟨up, width⟩
  · rw [same]
    unfold toll
    split <;> omega
  · rw [up, show ((↑(R.countIn l u y + 1) : ℤ) - l - D) =
        (R.countIn l u y : ℤ) - l - D + 1 by omega, toll, width]
    have h := clip_rise D x ((R.countIn l u y : ℤ) - l - D)
    rw [show ∀ a b : ℤ, y+1+a-(y+b) = 1+a-b by intros; omega]
    exact h

private theorem lower (band : R.Constant D l u) (le : l ≤ u) :
    R.t u - R.t l + min ((u : ℤ) - l) (2 * (D : ℤ)) ≤
      (steps R.widthAt (0,R.t l) (0,R.t u) : ℤ) := by
  have bound := potential R.widthAt (R.level D l u)
    (by
      intro x y
      dsimp only [level]
      rw [show ∀ a b : ℤ, y+a-(y+b) = a-b by intros; omega]
      exact clip_east _ _ _)
    (R.level_north D l u band) (0,R.t l) (0,R.t u)
  simp only [level, countIn, R.exact_rank, max_self, min_self, min_eq_right le,
    max_eq_right le] at bound
  dsimp [clip] at bound
  omega

private theorem outside (band : R.Constant D l u) (le : l ≤ u) :
    (steps R.widthAt (D,R.t l) (D,R.t u) : ℤ) ≤ R.t u - R.t l := by
  apply vertical (R.inc.monotone le) id
  intro y lo hi
  have first : l ≤ R.rank y := by simpa only [R.exact_rank] using R.mono lo
  have last : R.rank y ≤ u := by simpa only [R.exact_rank] using R.mono hi.le
  unfold toll widthAt
  split
  · next eq =>
      have lt : R.rank y < u := by
        by_contra! ge
        rw [le_antisymm last ge] at eq
        omega
      rw [band _ first lt]
      dsimp
      split <;> omega
  · simp

/-- The two routes, along the column or around the strip, realize the
lower bound supplied by the potential. -/
theorem column (band : R.Constant D l u) (le : l ≤ u) :
    (steps R.widthAt (0,R.t l) (0,R.t u) : ℤ) =
      R.t u - R.t l + min ((u : ℤ) - l) (2 * (D : ℤ)) := by
  refine le_antisymm ?_ (R.lower D l u band le)
  have path := R.vertical_rank 0 _ _ (R.inc.monotone le)
  rw [R.exact_rank, R.exact_rank] at path
  have around := R.outside D l u band le
  have a := (horizontal R.widthAt 0 D (R.t l)).upper
  have b := (horizontal R.widthAt D 0 (R.t u)).upper
  have c := steps_triangle R.widthAt (0,R.t l) (D,R.t l) (D,R.t u)
  have e := steps_triangle R.widthAt (0,R.t l) (D,R.t u) (0,R.t u)
  omega

end
end PlanarHull.Rows
