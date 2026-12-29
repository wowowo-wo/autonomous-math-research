import Recover.Construct
import Recover.ScaleParam
import Mathlib.Data.Fintype.Option

/-! # Filling out the label set with a hub and a set of leaves -/

namespace Recover.Grid
open Point Body

variable {h f p m : ℕ}

abbrev Padded (h f p m : ℕ) := Label h f p ⊕ Option (Fin m)

theorem padded_card (h f p m : ℕ) :
    Fintype.card (Padded h f p m) = Fintype.card (Label h f p) + (1 + m) := by
  rw [Fintype.card_sum, Fintype.card_option, Fintype.card_fin, Nat.add_comm m]

/-- The hub has distance three from the center. Each leaf lies on a shortest
path from the center to the hub, at distance one from the center. -/
def arm : Option (Fin m) → ℕ
  | none => 3
  | some _ => 1

noncomputable def padded (m : ℕ) (u : Secret h f p) : Table (Padded h f p m)
  | .inl x, .inl y => d u x y
  | .inr i, .inr j => if i = j then 0 else 2
  | .inl x, .inr i | .inr i, .inl x => d u x (.inl center) + arm i

private theorem center_rad (u : Secret h f p) (x : Label h f p) :
    0 ≤ d u x (.inl center) ∧ d u x (.inl center) ≤ 3 := by
  constructor
  · exact Nat.cast_nonneg _
  · rcases x with x | ⟨b,v⟩
    · cases x <;> norm_num [d, raw, base]
    · cases v <;> norm_num [d, raw, spoke, radius]

private theorem arm_rad (i : Option (Fin m)) : (1 : ℝ) ≤ arm i ∧ (arm i : ℝ) ≤ 3 := by
  cases i <;> norm_num [arm]

private theorem pad_triangle (u : Secret h f p) (x z y : Padded h f p m) :
    padded m u x y ≤ padded m u x z + padded m u z y := by
  have met := metric u
  rcases x with x | i <;> rcases z with z | j <;> rcases y with y | k <;>
    simp only [padded]
  · exact met.tri _ _ _
  · linarith [met.tri x z (.inl center)]
  · linarith [met.tri x (.inl center) y, met.symm (.inl center) y, (arm_rad j).1]
  · split
    · next eq => rw [eq, add_zero]
    · linarith [(arm_rad k).2, (arm_rad j).1]
  · linarith [met.tri y z (.inl center), met.symm z y]
  · split <;> linarith [(center_rad u z).1, (arm_rad i).1, (arm_rad k).1]
  · split
    · next eq => rw [eq, zero_add]
    · linarith [(arm_rad i).2, (arm_rad j).1]
  · split_ifs <;> norm_num; grind

theorem padded_metric (m : ℕ) (u : Secret h f p) : Metric (padded m u) where
  diag x := by cases x <;> simp [padded, (metric u).diag]
  symm x y := by cases x <;> cases y <;> simp [padded, (metric u).symm, eq_comm]
  pos {x y} he := by
    rcases x with x | i <;> rcases y with y | j <;> simp only [padded]
    · exact (metric u).pos (fun eq => he (congrArg Sum.inl eq))
    · linarith [(center_rad u x).1, (arm_rad j).1]
    · linarith [(center_rad u y).1, (arm_rad i).1]
    · rw [ite_eq_right (show i ≠ j from fun eq => he (congrArg Sum.inr eq))]
      norm_num
  tri := pad_triangle u

end Recover.Grid
