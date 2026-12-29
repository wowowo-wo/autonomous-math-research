import PlanarHull.Grid

/-! # Counting selected rows along a segment -/

namespace PlanarHull
noncomputable section

/-- An infinite list of selected heights with a width at each height. -/
structure Rows where
  t : ℕ → ℤ
  inc : StrictMono t
  width : ℕ → ℕ

namespace Rows
variable (R : Rows)

private theorem beyond (y : ℤ) : ∃ i, y ≤ R.t i := by
  have grow (k : ℕ) : R.t 0 + k ≤ R.t k := by
    induction k with
    | zero => simp
    | succ k ih =>
      have := R.inc (show k < k+1 by omega)
      omega
  exact ⟨(y - R.t 0).toNat, le_trans (by omega) (grow _)⟩

/-- Number of selected rows strictly below a height. -/
def rank (y : ℤ) : ℕ := Nat.find (R.beyond y)

def widthAt (y : ℤ) : ℕ :=
  if R.t (R.rank y) = y then R.width (R.rank y) else 0

theorem above (y : ℤ) : y ≤ R.t (R.rank y) := Nat.find_spec (R.beyond _)

theorem below {y : ℤ} {j : ℕ} (h : j < R.rank y) : R.t j < y :=
  lt_of_not_ge (Nat.find_min (R.beyond y) h)

theorem mono : Monotone R.rank := by
  intro y z h
  exact Nat.find_min' (R.beyond y) (h.trans (R.above z))

theorem exact_rank (j : ℕ) : R.rank (R.t j) = j := by
  apply le_antisymm
  · exact Nat.find_min' (R.beyond (R.t j)) le_rfl
  exact R.inc.le_iff_le.mp (R.above (R.t j))

theorem advance (y : ℤ) : R.rank (y+1) = R.rank y + if R.t (R.rank y) = y then 1 else 0 := by
  have le := R.above y
  have lt := R.inc (show R.rank y < R.rank y+1 by omega)
  have lo := R.mono (show y ≤ y+1 by omega)
  split
  · have hi : R.rank (y+1) ≤ R.rank y + 1 := Nat.find_min' (R.beyond (y+1)) (by omega)
    have top := R.above (y+1)
    by_cases eq : R.rank (y+1) = R.rank y
    · rw [eq] at top; omega
    omega
  · have hi : R.rank (y+1) ≤ R.rank y := Nat.find_min' (R.beyond (y+1)) (by omega)
    omega

theorem vertical_rank (x l u : ℤ) (le : l ≤ u) :
    (steps R.widthAt (x,l) (x,u) : ℤ) ≤ u - l + ((R.rank u : ℤ) - R.rank l) := by
  rw [show u - l + ((R.rank u : ℤ) - R.rank l) =
    u + R.rank u - (l + R.rank l) by omega]
  apply vertical le (fun z => z + R.rank z)
  intro z _ _
  rw [R.advance z]
  unfold toll widthAt
  split_ifs <;> omega

variable {ω : ℕ → ℝ}

/-- Except for the first marked row in an interval, all rows are accounted
for by the modulus evaluated at the last complete gap. -/
theorem count (nn : ∀ k, 0 ≤ ω k) (mono : Monotone ω)
    (sparse : ∀ i : ℕ, ((i+1 : ℕ) : ℝ) ≤ ω (R.t (i+1) - R.t i).natAbs)
    {l u : ℤ} (le : l ≤ u) :
    (R.rank u : ℝ) ≤ R.rank l + 1 + ω (l-u).natAbs := by
  by_cases few : R.rank u ≤ R.rank l + 1
  · have g : (R.rank u : ℝ) ≤ R.rank l + 1 := by exact_mod_cast few
    exact g.trans (le_add_of_nonneg_right (nn _))
  let i := R.rank u - 2
  have start : l ≤ R.t i :=
    (R.above l).trans (R.inc.monotone (by unfold i; omega))
  have last : R.t (i+1) < u := R.below (by unfold i; omega)
  have gap := R.inc (show i < i+1 by omega)
  have short : (R.t (i+1) - R.t i).natAbs ≤ (l-u).natAbs := by omega
  have sharp := (sparse i).trans (mono short)
  rw [show R.rank u = i + 1 + 1 by unfold i; omega, Nat.cast_add, Nat.cast_one]
  linarith only [sharp, (Nat.cast_nonneg (R.rank l) : 0 ≤ (R.rank l : ℝ))]

private theorem rising (nn : ∀ k, 0 ≤ ω k) (mono : Monotone ω)
    (sparse : ∀ i : ℕ, ((i+1 : ℕ) : ℝ) ≤ ω (R.t (i+1) - R.t i).natAbs)
    (x y z u : ℤ) (le : y ≤ u) :
    dist R.widthAt (x,y) (z,u) ≤ (man (x,y) (z,u) : ℝ) + 1 + ω (man (x,y) (z,u)) := by
  let m := man (x,y) (z,u)
  have hor := (horizontal R.widthAt x z y).upper
  have vert := R.vertical_rank z y u le
  have path := steps_triangle R.widthAt (x,y) (z,y) (z,u)
  have tail : (y-u).natAbs ≤ m := Nat.le_add_left _ _
  have bound : steps R.widthAt (x,y) (z,u) + R.rank y ≤ m + R.rank u := by
    dsimp [m, man]
    omega
  have bound' : (steps R.widthAt (x,y) (z,u) : ℝ) + R.rank y ≤ (m : ℝ) + R.rank u := by
    exact_mod_cast bound
  change (steps R.widthAt (x,y) (z,u) : ℝ) ≤ (m : ℝ) + 1 + ω m
  linarith only [bound', R.count nn mono sparse le, mono tail]

theorem global (nn : ∀ k, 0 ≤ ω k) (mono : Monotone ω)
    (sparse : ∀ i : ℕ, ((i+1 : ℕ) : ℝ) ≤ ω (R.t (i+1) - R.t i).natAbs)
    (p q : Pt) :
    dist R.widthAt p q ≤ (man p q : ℝ) + 1 + ω (man p q) := by
  obtain ⟨x,y⟩ := p
  obtain ⟨z,u⟩ := q
  rcases le_total y u with h|h
  · exact R.rising nn mono sparse _ _ _ _ h
  rw [dist_comm, show man (x,y) (z,u) = man (z,u) (x,y) by dsimp [man]; omega]
  exact R.rising nn mono sparse _ _ _ _ h

end Rows
end
end PlanarHull
