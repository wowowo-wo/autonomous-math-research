import Std
/- Exact wavefront obstruction on the infinite lattice.
   Coordinates are integers, y increases towards the south. -/
namespace South
abbrev State := Nat → Int → Int → Nat
def fires (n : Nat) : Nat := if n ≥ 3 then 1 else 0
def law (h : State) (row : Int) : Prop :=
  (∀ x y, h 0 x y ≤ if y = row then 3 else 2) ∧
  ∀ t x y, h (t+1) x y =
    h t x y - 3 * fires (h t x y) +
      fires (h t (x-1) (y-1)) + fires (h t x (y-1)) + fires (h t (x+1) (y-1))

theorem wave {h : State} {r : Int} (L : law h r) (t : Nat) :
    ∀ x y, h t x y ≤ if y = r + (t : Int) then 5 else 2 := by
  induction t with
  | zero =>
    intro x y
    have h0 := L.1 x y
    simp only [Int.ofNat_zero, Int.add_zero]
    by_cases hxy : y = r <;> simp [hxy] at h0 ⊢ <;> omega
  | succ t ih =>
    intro x y
    rw [L.2]
    have hm := ih (x-1) (y-1)
    have hz := ih x (y-1)
    have hp := ih (x+1) (y-1)
    have hs := ih x y
    have bound (n : Nat) : fires n ≤ 1 := by unfold fires; split <;> omega
    have top : h t x y - 3 * fires (h t x y) ≤ 2 := by
      unfold fires
      split at hs <;> split <;> omega
    split
    · have := bound (h t (x-1) (y-1))
      have := bound (h t x (y-1))
      have := bound (h t (x+1) (y-1))
      omega
    · have hn : y-1 ≠ r + (t : Int) := by omega
      simp only [ite_eq_right hn] at hm hz hp
      have off (n : Nat) (le : n ≤ 2) : fires n = 0 := ite_eq_right (by omega)
      rw [off _ hm, off _ hz, off _ hp]
      omega

theorem travel {h : State} {r : Int} (l : law h r)
    {t : Nat} {x y : Int} (hit : 3 ≤ h t x y) : y = r + (t : Int) := by
  have := wave l t x y
  split at this <;> omega

/-- Relabel the vertical pair first. Stability plus one grain implies the initial bound. -/
theorem impossible {v h : State} {lo hi a b c d x z : Int} {T : Nat}
    (vertical : (a = lo ∧ b = hi) ∨ (a = hi ∧ b = lo))
    (left : lo < c ∧ c < hi) (right : lo < d ∧ d < hi)
    (lv : law v a) (lh : law h c)
    (hv : 3 ≤ v T x b) (hh : 3 ≤ h T z d) : False := by
  have := travel lv hv
  have := travel lh hh
  omega
#print axioms impossible
end South
