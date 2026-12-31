import Rips.PivotTail
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Algebra.Order.Floor.Ring

namespace Rips
open Finset Classical
noncomputable section

def prob (L : ℕ) (R r : ℝ) := (r/R+1/L)/128
def width (L : ℕ) (R r : ℝ) := 2*⌈2*r*L/R⌉₊

theorem width_bound {L : ℕ} (hl : 1 ≤ L) {R r : ℝ}
    (hr : 0 < r) (ht : r ≤ R) :
    width L R r + 1 ≤ 4096*L ∧
    8*((width L R r:ℝ)+1) ≤ prob L R r * ((4096*L:ℕ):ℝ) := by
  have hp : (0:ℝ) < L := by exact_mod_cast hl
  have hR := hr.trans_le ht
  have h := Nat.ceil_lt_add_one (by positivity : 0 ≤ 2*r*L/R)
  have hm : 2*r*L/R ≤ 2*L := by
    rw [div_le_iff₀ hR]
    nlinarith
  constructor
  · have le : ⌈2*r*L/R⌉₊ ≤ 2*L+1 := by
      exact_mod_cast (show (⌈2*r*L/R⌉₊:ℝ) ≤ 2*L+1 by linarith)
    unfold width
    omega
  unfold width prob
  push_cast
  have he : (r/R+1/L)/128*(4096*L) = 16*(2*r*L/R)+32 := by
    field_simp
    ring
  rw [he]
  linarith

variable {X : Type} [MetricSpace X]

def bias (P : Finset X) (L : ℕ) (R : ℝ) (x : X) (y : P) : ℤ :=
  -((⌊dist x (y:X)*L/R⌋₊ : ℕ):ℤ)

theorem bias_le (P : Finset X) (L : ℕ) {R r : ℝ} (hR : 0 < R) {x z : X}
    (h : dist x z ≤ 2*r) (y : P) :
    bias P L R x y ≤ bias P L R z y + ((⌈2*r*L/R⌉₊ : ℕ) : ℤ) := by
  have h1 := Nat.lt_floor_add_one (dist x (y:X)*L/R)
  have h2 := Nat.floor_le (by positivity : 0 ≤ dist z (y:X)*L/R)
  have h3 := Nat.le_ceil (2*r*L/R)
  have g := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
    (show dist z (y:X) ≤ dist x (y:X)+2*r by
      linarith [dist_triangle z x (y:X),dist_comm x z]) (Nat.cast_nonneg L (α := ℝ))) hR.le
  rw [add_mul,add_div] at g
  have e : ⌊dist z (y:X)*L/R⌋₊ < ⌊dist x (y:X)*L/R⌋₊+⌈2*r*L/R⌉₊+1 := by
    exact_mod_cast (show (⌊dist z (y:X)*L/R⌋₊:ℝ) <
      (⌊dist x (y:X)*L/R⌋₊:ℝ)+(⌈2*r*L/R⌉₊:ℝ)+1 by linarith)
  unfold bias
  omega

end
end Rips
