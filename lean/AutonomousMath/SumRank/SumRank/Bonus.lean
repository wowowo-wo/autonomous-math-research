import SumRank.Finite
import SumRank.LevelsSquare

/-! # A distance with one exceptional partner per point -/


namespace SumRank
noncomputable section
open Finset Equiv

namespace Bonus

abbrev Label := ℕ × Bool
def rad (c : ℝ) (i : ℕ) := c+1+i
variable (o : Bool)
def bonus (c : ℝ) (i : ℕ) := c/2+ if o then 1/((i:ℝ)+1) else 0
def dist (c : ℝ) (x y : Label) :=
  if x = y then 0 else rad c x.1 + rad c y.1 + (if x.1 = y.1 then bonus o c x.1 else 0)

variable {c B : ℝ}

theorem extra (c : ℝ) (i : ℕ) : c/2 ≤ bonus o c i := by
  unfold bonus
  split
  · exact le_add_of_nonneg_right (by positivity)
  simp

theorem base (h : 0 ≤ c) (i : ℕ) : i < rad c i :=
  by unfold rad; linarith

theorem rad_pos (h : 0 ≤ c) (i : ℕ) : 0 < rad c i :=
  lt_of_le_of_lt (Nat.cast_nonneg i) (base h i)

theorem lower (h : 0 ≤ c) {x y : Label} (ne : x ≠ y) :
    rad c x.1 + rad c y.1 ≤ dist o c x y := by
  rw [dist,ite_eq_right ne]
  apply le_add_of_nonneg_right
  split
  · linarith [extra o c x.1]
  exact le_rfl

theorem upper (h : 0 ≤ c) (x y : Label) :
    dist o c x y ≤ rad c x.1 + rad c y.1 + bonus o c x.1 := by
  have v := extra o c x.1
  unfold dist
  split
  · linarith [rad_pos h x.1, rad_pos h y.1]
  split <;> linarith

theorem metric (h : 0 ≤ c) : Levels.Metric (dist o c) where
  diag x := by simp [dist]
  pos {x y} ne := (add_pos (rad_pos h _) (rad_pos h _)).trans_le (lower o h ne)
  symm x y := by
    rcases eq_or_ne x y with rfl|g
    · rfl
    simp only [dist,ite_eq_right g,ite_eq_right g.symm]
    rcases eq_or_ne x.1 y.1 with e|e
    · rw [e]
    simp only [ite_eq_right e,ite_eq_right e.symm,add_comm]
  tri x y z := by
    by_cases a : x = y
    · subst y; simp [dist]
    by_cases b : y = z
    · subst z; simp [dist]
    have e : 1/((x.1:ℝ)+1) ≤ 1 := (div_le_iff₀ (by positivity)).mpr (by
      linarith [Nat.cast_nonneg (α := ℝ) x.1])
    have u := upper o h x z
    unfold bonus at u
    have r : c+1 ≤ rad c y.1 := le_add_of_nonneg_right (Nat.cast_nonneg _)
    split at u <;> linarith only [h,e,r,u,lower o h a,lower o h b]

theorem finite_balls (h : 0 ≤ c) (x : Label) (R : ℝ) : Set.Finite {y | dist o c x y ≤ R} := by
  obtain ⟨N,hN⟩ := exists_nat_gt R
  refine (finite_toSet ((range (N+x.1+1)) ×ˢ (univ : Finset Bool))).subset ?_
  intro y hy
  refine mem_product.mpr ⟨mem_range.mpr ?_,mem_univ _⟩
  by_cases same : x = y
  · subst y; omega
  change dist o c x y ≤ R at hy
  have lo : (y.1:ℝ) < N := by linarith [base h y.1,rad_pos h x.1,lower o h same]
  have : y.1 < N := Nat.cast_lt.mp lo
  omega

theorem unbounded (h : 0 ≤ c) : Unbounded (dist o c) := by
  intro M
  obtain ⟨k,hk⟩ := exists_nat_gt M
  refine ⟨(k,false),(k,true),?_⟩
  exact lt_of_lt_of_le ((hk.trans (base h k)).trans (lt_add_of_pos_right _ (rad_pos h k)))
    (lower o h (by simp))

end Bonus

end
end SumRank
