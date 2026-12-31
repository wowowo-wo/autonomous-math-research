import Entropic.SupportCurve
import Mathlib.Analysis.SpecialFunctions.Log.Basic

namespace Entropic
open Real

private theorem scaled (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    let x := (log a - log b) / 2
    2 * √a * √b * cosh x = a+b ∧ 2 * √a * √b * sinh x = a-b := by
  intro x
  have pa := sqrt_pos.mpr ha
  have pb := sqrt_pos.mpr hb
  have ex : exp x = √a / √b := by
    rw [show x = log √a - log √b by rw [log_sqrt ha.le,log_sqrt hb.le]; unfold x; ring,
      exp_sub,exp_log pa,exp_log pb]
  have ey : exp (-x) = √b / √a := by rw [exp_neg,ex,inv_div]
  rw [cosh_eq,sinh_eq,ex,ey]
  have ra : √a * (√a / √b) * √b = a := by
    rw [mul_assoc,div_mul_cancel₀ _ pb.ne',mul_self_sqrt ha.le]
  have rb : √b * (√b / √a) * √a = b := by
    rw [mul_assoc,div_mul_cancel₀ _ pa.ne',mul_self_sqrt hb.le]
  constructor <;> linarith only [ra,rb]

theorem support (q : ℝ) (hq : 2 ≤ q) :
    ∃ κ : ℝ, 0 < κ ∧ (let r := 2*Real.sqrt q/(q+1)
                      let v := (q-1)/(2*(q+1))
                      let A := v*Real.log q+κ*r
                      A < κ ∧ ∀ a b : ℝ, 0 < a → 0 < b →
                        2*A*(a+b)-4*κ*Real.sqrt a*Real.sqrt b ≤ (a-b)*(Real.log a-Real.log b)) := by
  have pq : 0 < q := by linarith
  let c := log q / 2
  have hc : 0 < c := half_pos (log_pos (by linarith))
  obtain ⟨A,κ,hκ,gap,hk,h⟩ := curve_min c hc
  have sc := scaled q 1 pq one_pos
  simp only [log_one,sub_zero,sqrt_one,mul_one] at sc
  have eq : (q-1)/(2*(q+1))*log q + κ*(2*√q/(q+1)) = A := by
    have e : κ*(2*√q) = A*(q+1) - c*(q-1) := by
      rw [hk]
      unfold c
      linarith only [congrArg (fun t => A*t) sc.1,congrArg (fun t => log q*t) sc.2]
    have hp : 0 < q+1 := by linarith
    field_simp
    unfold c at e
    linarith only [e]
  refine ⟨κ,hκ,?_⟩
  dsimp only
  rw [eq]
  refine ⟨gap,?_⟩
  intro a b ha hb
  let x := (log a - log b) / 2
  obtain ⟨cp,sp⟩ := scaled a b ha hb
  have w := mul_le_mul_of_nonneg_left (h x)
    (show 0 ≤ 2 * √a * √b by positivity)
  change 2 * √a * √b * cosh x = _ at cp
  change 2 * √a * √b * sinh x = _ at sp
  have e : log a - log b = 2*x := by unfold x; ring
  rw [e]
  linarith only [w,congrArg (fun t => A*t) cp,congrArg (fun t => x*t) sp]

end Entropic
