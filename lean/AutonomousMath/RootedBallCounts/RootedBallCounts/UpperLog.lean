import RootedBallCounts.UpperScale

/-! Converting the finite alphabet count to a logarithmic estimate. -/
namespace RootedBallCounts.Numeric
open Real
variable {n R s q d F k m : ℕ}

def messages (d q s n k m : ℕ) :=
  d + (d^q * (300*s+1)^q) *
    (((q*(q^7))*(q*(q^7))+1)^k * ((q*n)*(q*n)+1)^m)

theorem letter_short {x : ℝ} (hx : 1 ≤ x) :
    (x*x^7)*(x*x^7)+1 ≤ (2*x)^16 := by
  rw [mul_pow]
  linarith only [one_le_pow₀ (n := 16) hx]

theorem letter_long {x y : ℝ} (hx : 1 ≤ x) (hy : 1 ≤ y) (hxy : x ≤ y) :
    (x*y)*(x*y)+1 ≤ (2*y)^4 := by
  have le := mul_le_mul_of_nonneg_right hxy (by linarith : 0 ≤ y)
  have sq := pow_le_pow_left₀ (show 0 ≤ x*y from mul_nonneg (by linarith) (by linarith)) le 2
  linarith only [sq,one_le_pow₀ (n := 4) hy]

theorem log_messages (a : Scale n R s q) (hd : d ≤ n) (bound : F ≤ messages d q s n k m) :
    log (max 1 (F : ℝ)) ≤
      log n + 2*q*log n + 656*k*log (2*((n:ℝ)/R)) + 8*m*log n := by
  have hn := a.nlarge
  have hq := a.qpos
  have nq : q ≠ 0 := by intro hz; rw [hz] at hq; norm_num at hq
  have nn : 1 ≤ (n : ℝ) := by linarith
  have hh : (300:ℝ)*s + 1 ≤ n := by
    have := a.large
    have := a.low
    have := a.order
    exact_mod_cast (show 300*s+1 ≤ n by omega)
  have hdn : (d:ℝ) ≤ n := Nat.cast_le.mpr hd
  have head := mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg d) hdn q)
    (pow_le_pow_left₀ (by positivity) hh q) (by positivity) (by positivity)
  have body := mul_le_mul
    (pow_le_pow_left₀ (by positivity) (letter_short hq) k)
    (pow_le_pow_left₀ (by positivity) (letter_long hq nn a.slot_estimate.1) m)
    (by positivity) (by positivity)
  let H := (n:ℝ)^q * n^q
  let J := ((2*(q:ℝ))^16)^k * ((2*(n:ℝ))^4)^m
  have hJ : 1 ≤ J := one_le_mul_of_one_le_of_one_le (one_le_pow₀ (one_le_pow₀ (by linarith)))
    (one_le_pow₀ (one_le_pow₀ (by linarith)))
  have hH : (n:ℝ) ≤ H :=
    (le_self_pow₀ nn nq).trans (le_mul_of_one_le_right (by positivity) (one_le_pow₀ nn))
  have hb : (n:ℝ) ≤ H*J :=
    hH.trans (le_mul_of_one_le_right (zero_le_one.trans (nn.trans hH)) hJ)
  have count : max 1 (F:ℝ) ≤ 2*(H*J) := by
    have raw : (F:ℝ) ≤ messages d q s n k m := Nat.cast_le.mpr bound
    unfold messages at raw
    push_cast at raw
    have pay := mul_le_mul head body (by positivity) (by positivity)
    apply max_le (by linarith only [hn,hb])
    dsimp only [H,J] at *
    linarith only [pay,raw,hdn,hb]
  have le := log_le_log (show 0 < max 1 (F:ℝ) from lt_max_of_lt_left zero_lt_one) count
  have np : 0 < (n:ℝ) := by linarith
  have qp : 0 < (q:ℝ) := by linarith
  have hp : 0 < H := by unfold H; positivity
  have jp : 0 < J := by unfold J; positivity
  simp only [log_mul (by positivity : (2:ℝ) ≠ 0) (by positivity : H * J ≠ 0)] at le
  simp only [log_mul (by positivity : H ≠ 0) (by positivity : J ≠ 0)] at le
  dsimp only [H,J] at le
  simp only [log_mul (by positivity : (n:ℝ)^q ≠ 0) (by positivity : (n:ℝ)^q ≠ 0),
    log_mul (by positivity : ((2*(q:ℝ))^16)^k ≠ 0) (by positivity : ((2*(n:ℝ))^4)^m ≠ 0),
    log_pow] at le
  push_cast at le
  have small := log_le_log (by norm_num : (0:ℝ)<2) hn
  have long : log (2*(n:ℝ)) ≤ 2*log n := by
    rw [log_mul (by norm_num) np.ne']
    linarith
  linarith only [le,small,mul_le_mul_of_nonneg_left a.log_slots (Nat.cast_nonneg (α := ℝ) k),
    mul_le_mul_of_nonneg_left long (Nat.cast_nonneg (α := ℝ) m)]

end RootedBallCounts.Numeric
