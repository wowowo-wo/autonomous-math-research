import R006Sound
import R006Data

namespace Rect

theorem allSquares (k : Nat) : Square k := by
  by_cases h : k ≤ 1
  · exact smallSquare h
  · exact machine_sound gridChecked (by omega)

/-- Exact least radius on a nonempty n by m rectangle, with n the shorter side. -/
theorem radius {n m : Nat} (hn : 1 ≤ n) (hm : n ≤ m) :
    Wins n m (n/2) ∧ ∀ r, r < n/2 → ¬ Wins n m r :=
  fromSquare hn hm (allSquares _)

theorem wins_iff {n m r : Nat} (hn : 1 ≤ n) (hm : n ≤ m) :
    Wins n m r ↔ n/2 ≤ r := by
  constructor
  · intro h
    exact Nat.le_of_not_gt (fun e => (radius hn hm).2 _ e h)
  intro h
  obtain ⟨c,leg,no⟩ := (radius hn hm).1
  refine ⟨c,leg,?_⟩
  rintro ⟨f,legal,escape⟩
  apply no
  refine ⟨f,legal,?_⟩
  intro t
  obtain ⟨a,b⟩ := escape t
  omega

#print axioms Rect.machine_sound
#print axioms Rect.wins_iff

end Rect
