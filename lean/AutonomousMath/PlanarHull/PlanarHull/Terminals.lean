import PlanarHull.Family

/-! # Two matched sets of grid points -/


namespace PlanarHull
noncomputable section


variable {A : Type*} {w : ℤ → ℕ} {D : ℕ} {r : A → A → ℝ}

abbrev Index (D : ℕ) := Fin (D+1)

structure Ramp (g : Index D → ℝ) : Prop where
  nn : ∀ i, 0 ≤ g i
  top : ∀ i, g i ≤ D
  mono : Monotone g
  rise : ∀ i j, i ≤ j → g j - g i ≤ (j.val:ℝ) - i.val

namespace Band
variable (B : Band w D)

def L (i : Index D) := B.x i.val
def R (i : Index D) := B.x (2*D+i.val)
def H := (D:ℝ)*(B.m+1)
def u (g : Index D → ℝ) (i : Index D) := B.H-i.val*(B.m+1:ℝ)+g i
def v (g : Index D → ℝ) (i : Index D) := B.H+i.val*(B.m+1:ℝ)-g i

theorem left {i j : Index D} (le : i ≤ j) :
    dist w (B.L i) (B.L j) = ((j.val:ℝ)-i.val)*(B.m+1:ℝ) := by
  have hj : (j.val:ℝ) ≤ D := by exact_mod_cast Nat.le_of_lt_succ j.isLt
  rw [L,L,B.eq _ _ le (by omega),min_eq_left (by linarith [Nat.cast_nonneg (α := ℝ) i.val])]
  ring

theorem right {i j : Index D} (le : i ≤ j) :
    dist w (B.R i) (B.R j) = ((j.val:ℝ)-i.val)*(B.m+1:ℝ) := by
  have hj : (j.val:ℝ) ≤ D := by exact_mod_cast Nat.le_of_lt_succ j.isLt
  rw [R,R,B.eq _ _ (Nat.add_le_add_left le _) (by omega)]
  push_cast
  rw [min_eq_left (by linarith [Nat.cast_nonneg (α := ℝ) i.val])]
  ring

theorem cross (i j : Index D) :
    dist w (B.L i) (B.R j) =
      2*B.H + ((j.val:ℝ)-i.val)*B.m + min ((j.val:ℝ)-i.val) 0 := by
  rw [L,R,B.eq _ _ (by omega) (by omega),H]
  push_cast
  rcases le_total (j.val:ℝ) i.val with h|h
  · rw [min_eq_left (by linarith),min_eq_left (by linarith)]
    ring
  rw [min_eq_right (by linarith),min_eq_right (by linarith)]
  ring

theorem match_eq (g : Index D → ℝ) (i : Index D) :
    dist w (B.L i) (B.R i) = B.u g i + B.v g i := by
  rw [B.cross,u,v,sub_self,min_self]
  ring

end Band

end
end PlanarHull
