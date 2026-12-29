import Recover.Optimum
import Recover.Hidden
import Recover.Outer
import Recover.Cache

/-! # The upper bound with no graph or certificate given -/
namespace Recover
open Real
variable {X : Type} [Fintype X]

private theorem scale_bound {n k s f L : ℝ} (hn : 0 ≤ n) (hk : 0 ≤ k) (hf : 0 ≤ f)
    (nk : n ≤ 2*k) (ks : k ≤ s) (fs : f ≤ 2*s) (hl : L ≤ 256*√n) :
    8388608 * (√((n + 72*k) * (n*(n+f))) + (n+72*k)*L) ≤
      160000000000 * √(n*k*s) := by
  have hs := hk.trans ks
  have kn : n + 72*k ≤ 74*k := by linarith
  have q : (n + 72*k)*(n*(n+f)) ≤ 18^2 * (n*k*s) := by
    apply le_trans (mul_le_mul kn
      (mul_le_mul_of_nonneg_left (by linarith : n+f ≤ 4*s) hn) (by positivity)
      (by positivity))
    nlinarith [show 0 ≤ n*k*s by positivity]
  have q' : √((n+72*k)*(n*(n+f))) ≤ 18 * √(n*k*s) := by
    have t := Real.sqrt_le_sqrt q
    rwa [Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 18^2),Real.sqrt_sq (by norm_num)] at t
  have r : k*√n ≤ √(n*k*s) := by
    have t := Real.sqrt_le_sqrt (show k^2*n ≤ n*k*s by
      nlinarith [mul_le_mul_of_nonneg_left ks (by positivity : 0 ≤ n*k)])
    rwa [Real.sqrt_mul (sq_nonneg k),Real.sqrt_sq hk] at t
  have m := mul_le_mul_of_nonneg_left hl (by positivity : 0 ≤ n+72*k)
  have m' := mul_le_mul_of_nonneg_right kn (by positivity : 0 ≤ 256*√n)
  linarith [Real.sqrt_nonneg (n*k*s)]

/-- One strategy on the entire class of metrics. Its cost is bounded
separately for each input by that input's two minima. -/
theorem reconstruction (hn : 2 ≤ Fintype.card X) :
    Plan (fun S => S.Subsingleton) {d : Table X | Metric d}
      (fun d => min ((Fintype.card X:ℝ)^2)
        (160000000000 * √((Fintype.card X:ℝ)*edges d*size d))) := by
  classical
  let U : Domain X := {d | Metric d}
  have hm : AllMetric U := fun _ h => h
  choose F hf hsize using (both_ways (X := X))
  have hk (d : Table X) (h : d ∈ U) :
      0 < edges d ∧ edges d ≤ Fintype.card X ^ 2 ∧ Realized d (edges d) := by
    have e := realizes (hm _ h)
    have := e.card_le
    exact ⟨by omega,edges_le (hm _ h).realized,e⟩
  obtain ⟨L,l,hl,r⟩ := hidden_trials hn hm F (fun d _ => hf d) edges hk
  have t : Restart.Trials U L (fun d => Fintype.card X + 72*edges d)
      (fun d => (Fintype.card X:ℝ)*(Fintype.card X + (F d).card)) :=
    ⟨l,by omega,by intros; positivity,r⟩
  apply Plan.all_pairs
  refine (Restart.adaptive t (by intros; omega)).mono ?_
  intro d hd
  have hc := (realizes (hm d hd)).card_le
  have a : Fintype.card X ≤ 2*edges d := by omega
  push_cast
  exact scale_bound (by positivity) (by positivity) (by positivity)
    (by exact_mod_cast a) (by exact_mod_cast edges_size (hm d hd)) (by exact_mod_cast hsize d) hl

end Recover
