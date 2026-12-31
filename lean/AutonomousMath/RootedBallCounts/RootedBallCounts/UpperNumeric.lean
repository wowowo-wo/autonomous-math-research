import RootedBallCounts.UpperCeil
import RootedBallCounts.UpperLog

/-! Explicit real upper bound, uniform in degree and order. -/
namespace RootedBallCounts.Numeric
open Real

private theorem collect {x y z L u v k m q : ℝ} (hx : 1 ≤ x) (hy : 0 ≤ y) (hyz : y ≤ z)
    (hl : 0 ≤ L) (hu : 0 ≤ u) (hv : 0 ≤ v) (hq : q ≤ 10^11*x)
    (hk : k ≤ 2*u*v + (40000*L+1)*x) (hm : m ≤ (40000*L+1)*x) :
    z + 2*q*z + 656*k*y + 8*m*z ≤ constant L * (x*z + u*y*v) := by
  have hz := hy.trans hyz
  have xp : 0 ≤ x := zero_le_one.trans hx
  have z1 := mul_le_mul_of_nonneg_right hx hz
  have z2 := mul_le_mul_of_nonneg_right hq hz
  have z3 := mul_le_mul_of_nonneg_right hk hy
  have z4 := mul_le_mul_of_nonneg_right hm hz
  have z5 := mul_le_mul_of_nonneg_left hyz
    (show 0 ≤ (40000*L+1)*x by positivity)
  have p := mul_nonneg xp hz
  have t := mul_nonneg (mul_nonneg hu hy) hv
  unfold constant
  linarith only [z1,z2,z3,z4,z5,p,t,mul_nonneg hl p,mul_nonneg hl t]

variable {n R s q d F Δ : ℕ} {r e L : ℝ}

/-- The finite count with the two rounded budgets implies the dictionary
estimate with the single displayed constant 10^12 + 10^8 L. -/
theorem upper (a : Scale n R s q) (hd : d ≤ n) (hL : 0 ≤ L)
    (hr : r = exp (-3 * log (2*(q:ℝ)) / s)) (he : (1-r^s)*e = r^s)
    (bound : F ≤ messages d q s n ⌈total n s q Δ L r e⌉₊ ⌈exceptional n s L⌉₊) :
    log (max 1 (F : ℝ)) ≤ constant L * (((n : ℝ)/R) * log n +
      n * log (2*((n:ℝ)/R)) *
        min (Δ:ℝ) (exp (constant L * log (2*((n:ℝ)/R)) / R) - 1)) := by
  obtain ⟨big, small⟩ := ceilings a hL hr he Δ
  have hy : 0 ≤ log (2*((n:ℝ)/R)) := log_nonneg (by linarith [a.ratio])
  exact (log_messages a hd bound).trans
    (collect a.ratio hy a.log_ratio hL (Nat.cast_nonneg _) (rate_nonneg a hL Δ)
      a.slot_estimate.2 big small)

end RootedBallCounts.Numeric
