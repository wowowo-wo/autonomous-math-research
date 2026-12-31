import Entropic.Delay
namespace Entropic
open Real
noncomputable section

theorem shift (q L x ε : ℝ) (hq : 2 ≤ q) (hx : 0 ≤ x) (he : 0 < ε)
    (hu : ε ≤ 1) (b : ℕ) (hb : (b:ℝ) ≤ L*((1+x)/ε)+1) :
    let A := (2*L+2+2/log q)*((1+x)/ε)
    exp (((2*b:ℕ)-A)*log q) ≤ ε/2 := by
  intro A
  have hp : 0 < log q := log_pos (by linarith)
  have hr : 1/ε ≤ (1+x)/ε := div_le_div_of_nonneg_right (by linarith) he.le
  have ho : 1 ≤ (1+x)/ε := (le_div_iff₀ he).mpr (by linarith)
  have logb : -log (ε/2) ≤ 2/ε := by
    have h := log_le_sub_one_of_pos (show 0 < 2/ε by positivity)
    rw [log_div (by norm_num) he.ne'] at h
    rw [log_div he.ne' (by norm_num)]
    linarith
  apply le_trans _ (exp_log (half_pos he)).le
  apply exp_le_exp.mpr
  have h' : 2*(b:ℝ)-(2*L+2)*((1+x)/ε) ≤ 0 := by linarith only [hb,ho]
  have e : (2/log q)*((1+x)/ε)*log q = 2*((1+x)/ε) := by field_simp
  unfold A
  push_cast
  linarith only [mul_nonpos_of_nonpos_of_nonneg h' hp.le,e,hr,logb,
    (show 2/ε = 2*(1/ε) by ring)]

end
end Entropic
