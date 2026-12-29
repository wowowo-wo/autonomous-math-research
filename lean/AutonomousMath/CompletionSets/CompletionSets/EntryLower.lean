import CompletionSets.Reading

/-! # Realizing a single lower distance in the upper metric -/

namespace CompletionSets.Pattern
noncomputable section
open scoped Classical
open Finset

variable {X : Type*}

/-- Replace the distance at x,y by t and allow paths through this edge
in either direction. -/
def lowered (U : Table X) (x y : X) (t : ℝ) : Table X :=
  fun a b => min (U a b) (min (U a x + t + U y b) (U a y + t + U x b))

variable {U : Table X} {x y : X} {t : ℝ}

theorem lowered_le (U : Table X) (x y : X) (t : ℝ) (a b : X) :
    lowered U x y t a b ≤ U a b := min_le_left _ _

theorem lowered_eq (u : Strict U) (ht : t ≤ U x y) : lowered U x y t x y = t := by
  have nn := u.nn x y
  have large : t ≤ U x y + t + U x y := by linarith only [nn]
  simp only [lowered,u.diag,zero_add,add_zero,min_eq_left large,min_eq_right ht]

private theorem clear_left {a b c d r : ℝ} (a₁ : r ≤ a + d)
    (a₂ : r ≤ b + d) (a₃ : r ≤ c + d) : r ≤ min a (min b c) + d :=
  sub_le_iff_le_add.mp (le_min (sub_le_iff_le_add.mpr a₁)
    (le_min (sub_le_iff_le_add.mpr a₂) (sub_le_iff_le_add.mpr a₃)))

private theorem clear_right {a b c d r : ℝ} (a₁ : r ≤ d + a)
    (a₂ : r ≤ d + b) (a₃ : r ≤ d + c) : r ≤ d + min a (min b c) :=
  sub_le_iff_le_add'.mp (le_min (sub_le_iff_le_add'.mpr a₁)
    (le_min (sub_le_iff_le_add'.mpr a₂) (sub_le_iff_le_add'.mpr a₃)))

/-- Two paths using the lowered edge can discard the second traversal.
In opposite directions both traversals can be discarded. -/
private theorem lowered_tri (u : Pseudo U) (pos : 0 ≤ t) (a b c : X) :
    lowered U x y t a c ≤ lowered U x y t a b + lowered U x y t b c := by
  have direct := lowered_le U x y t a c
  have xy : lowered U x y t a c ≤ U a x + t + U y c :=
    (min_le_right _ _).trans (min_le_left _ _)
  have yx : lowered U x y t a c ≤ U a y + t + U x c :=
    (min_le_right _ _).trans (min_le_right _ _)
  apply clear_left <;> apply clear_right
  · exact direct.trans (u.tri a b c)
  · linarith only [xy,u.tri a b x]
  · linarith only [yx,u.tri a b y]
  · linarith only [xy,u.tri y b c]
  · linarith only [xy,u.nn y b,u.nn b x,pos]
  · linarith only [direct,u.tri a x c,u.nn y b,u.nn b y,pos]
  · linarith only [yx,u.tri x b c]
  · linarith only [direct,u.tri a y c,u.nn x b,u.nn b x,pos]
  linarith only [yx,u.nn x b,u.nn b y,pos]

theorem lowered_strict (u : Strict U) (x y : X) (pos : 0 < t) :
    Strict (lowered U x y t) := by
  have step (a i j b) : 0 < U a i + t + U j b :=
    add_pos_of_pos_of_nonneg (add_pos_of_nonneg_of_pos (u.nn _ _) pos) (u.nn _ _)
  have nn (a b) : 0 ≤ lowered U x y t a b :=
    le_min (u.nn _ _) (le_min (step _ _ _ _).le (step _ _ _ _).le)
  refine ⟨⟨nn,fun a => le_antisymm ((lowered_le _ _ _ _ _ _).trans_eq (u.diag a))
    (nn a a),?_,lowered_tri u.toPseudo pos.le⟩,?_⟩
  · intro a b
    unfold lowered
    rw [u.symm b a,u.symm b x,u.symm b y,u.symm y a,u.symm x a,
      min_comm (U x b + t + U a y)]
    ac_rfl
  intro a b ne
  exact lt_min (u.pos ne) (lt_min (step _ _ _ _) (step _ _ _ _))

end
end CompletionSets.Pattern
