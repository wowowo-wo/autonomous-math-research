import HellyGap.Levels

/-! # Integer coordinates and paths

Each vertex lies on a triangle of the parity sublattice. We keep exactly
the unit steps of the square grid for which the third coordinate also
changes by at most one. The distance formula below is a lower bound
on every walk. A descent step from the lower endpoint attains it.
-/

namespace HellyGap

/-- The two coordinates are the difference and the sum of grid indices. -/
abbrev Point := Int × Int

/-- The finite grid triangle through row `top k`. -/
def Valid (k : Nat) (p : Point) : Prop :=
  0 ≤ p.2 ∧ p.2 ≤ top k ∧ -p.2 ≤ p.1 ∧ p.1 ≤ p.2 ∧ (p.1-p.2) % 2 = 0

/-- Height-dependent shifted horizontal coordinate. -/
def z (p : Point) : Int := p.1 + rise p.2

/-- The maximum coordinate difference in three dimensions. -/
def distance (p q : Point) : Nat :=
  max (max (p.1-q.1).natAbs (p.2-q.2).natAbs) (z p-z q).natAbs

private theorem abs_le_iff {a b : Int} {r : Nat} :
    (a-b).natAbs ≤ r ↔ a-r ≤ b ∧ b ≤ a+r := by omega

private theorem abs_comm (a b : Int) : (a-b).natAbs = (b-a).natAbs := by omega

theorem distance_le {p q : Point} {r : Nat} : distance p q ≤ r ↔
    p.1 - r ≤ q.1 ∧ q.1 ≤ p.1 + r ∧ p.2 - r ≤ q.2 ∧ q.2 ≤ p.2 + r ∧
    z p - r ≤ z q ∧ z q ≤ z p + r := by
  simp only [distance, Nat.max_le, abs_le_iff, and_assoc]

theorem distance_self (p : Point) : distance p p = 0 := by
  unfold distance
  omega

theorem distance_comm (p q : Point) : distance p q = distance q p := by
  unfold distance
  rw [abs_comm p.1 q.1, abs_comm p.2 q.2, abs_comm (z p) (z q)]

theorem distance_triangle (p q u : Point) :
    distance p u ≤ distance p q + distance q u := by
  have a := distance_le.mp (Nat.le_refl (distance p q))
  have b := distance_le.mp (Nat.le_refl (distance q u))
  apply distance_le.mpr
  omega

theorem distance_zero {p q : Point} (h : distance p q = 0) : p = q := by
  have := distance_le.mp (Nat.le_of_eq h)
  apply Prod.ext <;> omega

/-- A legal grid step has unit changes in the first two coordinates.
The last condition deletes one orientation of the edges entering a mark. -/
def Step (p q : Point) : Prop :=
  (p.1-q.1).natAbs = 1 ∧ (p.2-q.2).natAbs = 1 ∧ (z p-z q).natAbs ≤ 1

theorem step_distance {p q : Point} (e : Step p q) : distance p q = 1 := by
  rw [distance, e.1, e.2.1]
  have := e.2.2
  omega

theorem step_comm {p q : Point} (e : Step p q) : Step q p := by
  unfold Step
  rw [abs_comm q.1 p.1, abs_comm q.2 p.2, abs_comm (z q) (z p)]
  exact e

theorem nil_valid (k : Nat) : Valid k (0,0) := by
  simp only [Valid]
  omega

/-- At each height there is an adjacent height with no intervening mark. -/
theorem flat_neighbor {k : Nat} {y : Int} (hy : 0 ≤ y) (ht : y ≤ top k) :
    ∃ b : Int, 0 ≤ b ∧ b ≤ top k ∧ (y-b).natAbs = 1 ∧ rise b = rise y := by
  by_cases e : y % 2 = 0
  · have := top_odd k
    exact ⟨y+1, by omega, by omega, by omega, rise_even hy e⟩
  have hr := rise_even (y := y-1) (by omega) (by omega)
  rw [show y-1+1 = y by omega] at hr
  exact ⟨y-1, by omega, by omega, by omega, hr.symm⟩

/-- A horizontal displacement of two can be made via the neighboring
flat row. The first of these steps already decreases the distance. -/
theorem lateral_step {k : Nat} {p q : Point} (hp : Valid k p) (hq : Valid k q)
    (hy : p.2 = q.2) (hne : p ≠ q) :
    ∃ u, Valid k u ∧ Step p u ∧ distance u q < distance p q := by
  obtain ⟨b,hb,hbt,hby,hr⟩ := flat_neighbor hp.1 hp.2.1
  have hdiff : p.1 ≠ q.1 := fun h => hne (Prod.ext h hy)
  have hq' := congrArg rise hy
  have hbnd := distance_le.mp (Nat.le_refl (distance p q))
  have pos : 0 < distance p q := Nat.pos_of_ne_zero (fun h => hne (distance_zero h))
  unfold Valid at hp hq
  unfold z at hbnd
  by_cases lt : p.1 < q.1
  · refine ⟨(p.1+1,b), ?_, ?_, ?_⟩
    · simp only [Valid]; omega
    · simp only [Step,z]; omega
    · apply Nat.lt_of_le_of_lt (m := distance p q - 1) _ (by omega)
      apply distance_le.mpr
      simp only [z]
      omega
  refine ⟨(p.1-1,b), ?_, ?_, ?_⟩
  · simp only [Valid]; omega
  · simp only [Step,z]; omega
  · apply Nat.lt_of_le_of_lt (m := distance p q - 1) _ (by omega)
    apply distance_le.mpr
    simp only [z]
    omega

/-- For unequal heights, a step up to the next row can always decrease
the distance. A jump of the third coordinate forces the left step. -/
theorem ascend_step {k : Nat} {p q : Point} (hp : Valid k p) (hq : Valid k q)
    (hy : p.2 < q.2) :
    ∃ u, Valid k u ∧ Step p u ∧ distance u q < distance p q := by
  have hmono := rise_mono (show p.2+1 ≤ q.2 by omega)
  have hlip := rise_lipschitz (show p.2+1 ≤ q.2 by omega)
  have hbnd := distance_le.mp (Nat.le_refl (distance p q))
  have pos : 0 < distance p q := by omega
  unfold Valid at hp hq
  unfold z at hbnd
  rcases rise_step p.2 with hr | hr
  · by_cases hw : -(q.2-p.2) < q.1-p.1
    · refine ⟨(p.1+1,p.2+1), ?_, ?_, ?_⟩
      · simp only [Valid]; omega
      · simp only [Step,z]; omega
      · apply Nat.lt_of_le_of_lt (m := distance p q - 1) _ (by omega)
        apply distance_le.mpr
        simp only [z]
        omega
    refine ⟨(p.1-1,p.2+1), ?_, ?_, ?_⟩
    · simp only [Valid]; omega
    · simp only [Step,z]; omega
    · apply Nat.lt_of_le_of_lt (m := distance p q - 1) _ (by omega)
      apply distance_le.mpr
      simp only [z]
      omega
  refine ⟨(p.1-1,p.2+1), ?_, ?_, ?_⟩
  · simp only [Valid]; omega
  · simp only [Step,z]; omega
  · apply Nat.lt_of_le_of_lt (m := distance p q - 1) _ (by omega)
    apply distance_le.mpr
    simp only [z]
    omega

end HellyGap
