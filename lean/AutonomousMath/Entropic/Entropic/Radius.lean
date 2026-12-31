import Entropic.Gap
import Entropic.Radial

namespace Entropic
open Real Finset
noncomputable section
variable {X : Type} [Fintype X] {Q : Kernel X} {α ν V : X → ℝ}

theorem radius_sq (q : ℝ) (hq : 2 ≤ q) (j : ℕ) :
    ((j:ℝ)+4)^2 ≤ 16*q^j := by
  induction j with
  | zero => norm_num
  | succ j ih =>
    rw [Nat.cast_succ,pow_succ q j]
    have hp : 0 < q := by linarith
    nlinarith [mul_le_mul_of_nonneg_right hq (pow_nonneg hp.le j),
      Nat.cast_nonneg (α := ℝ) j]

theorem Flow.radius (h : Flow Q α ν V) (q k : ℝ) (hq : 2 ≤ q) (hk : 1 ≤ k)
    (j : ℕ) (hj : k*q^j ≤ Fintype.card X)
    (hm : |mass (V+ν) - j*(2*(q+1)/(q-1))| ≤ 20) :
    k * ((mass V)^2 / Fintype.card X) ≤ 576 := by
  have hq' : 0 < q := by linarith
  have hk' : 0 < k := by linarith
  have hn := lt_of_lt_of_le (show 0 < k*q^j by positivity) hj
  have ht : 2*(q+1)/(q-1) ≤ 6 := by
    rw [div_le_iff₀ (by linarith : 0 < q-1)]
    linarith
  have hs : mass V ≤ 6*(j+4:ℝ) := by
    rw [Radial.mass_add,h.sink.total,abs_le] at hm
    nlinarith [Nat.cast_nonneg (α := ℝ) j]
  have hp : 0 ≤ mass V := sum_nonneg fun x _ => h.pos x
  have hh : (mass V)^2 ≤ 576*q^j := by
    nlinarith [radius_sq q hq j,pow_le_pow_left₀ hp hs 2]
  rw [← mul_div_assoc,div_le_iff₀ hn]
  nlinarith only [mul_le_mul_of_nonneg_left hh hk'.le,hj]

end
end Entropic
