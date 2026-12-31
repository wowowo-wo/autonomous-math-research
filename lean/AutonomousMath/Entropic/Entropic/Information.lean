import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Tactic.FieldSimp

namespace Entropic
open Real Finset
noncomputable section

variable {Ω : Type} [Fintype Ω]

/-- For X with law f this is Pr(log_q(n f(X)) > u).
The value assigned to log at zero never affects the sum. -/
def informationTail (f : Ω → ℝ) (q n u : ℝ) : ℝ :=
  ∑ x, if u < logb q (n * f x) then f x else 0

theorem informationTail_eq (f : Ω → ℝ) (hf : ∀ x, 0 ≤ f x)
    (S : Finset Ω) (hs : ∀ x, x ∉ S → f x = 0)
    {q n : ℝ} (hq : 1 < q) (hn : 0 < n) (u : ℝ) :
    informationTail f q n u = ∑ x ∈ S, if q ^ u / n < f x then f x else 0 := by
  unfold informationTail
  rw [← sum_subset (subset_univ S) (fun x _ hx => by simp [hs x hx])]
  refine sum_congr rfl fun x _ => ?_
  rcases (hf x).eq_or_lt with e|p
  · simp [← e]
  have iff : u < logb q (n * f x) ↔ q ^ u / n < f x := by
    rw [lt_logb_iff_rpow_lt hq (mul_pos hn p), div_lt_iff₀ hn, mul_comm n]
  simp only [iff]

theorem information_early {q n ε : ℝ} (hq : 1 < q) (hn : 0 < n)
    (he : 0 < ε) (t : ℕ) :
    q ^ ((t : ℝ) + logb q (1/ε)) / n = q ^ t / (n * ε) := by
  have hp := zero_lt_one.trans hq
  rw [Real.rpow_add hp, Real.rpow_natCast, Real.rpow_logb hp hq.ne' (one_div_pos.mpr he)]
  field_simp

theorem information_late {q : ℝ} (hq : 1 < q) (t : ℕ) (A : ℝ) :
    q ^ ((t : ℝ) - A) = exp ((t - A) * log q) := by
  rw [Real.rpow_def_of_pos (zero_lt_one.trans hq), mul_comm]

end
end Entropic
