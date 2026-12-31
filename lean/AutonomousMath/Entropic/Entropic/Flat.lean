import Entropic.Gap
import Mathlib.Tactic.FieldSimp

namespace Entropic
open Real Finset
noncomputable section
variable {X : Type} [Fintype X] {Q : Kernel X} {α ν V : X → ℝ}

theorem flat_ip {k d : ℝ} (hk : 0 < k) (hm : ∀ x, α x ≤ d/k)
    {f : X → ℝ} (hf : Law f) : k * ip α f ≤ d := by
  calc
    _ ≤ ∑ x, d * f x := by
      rw [ip,mul_sum]
      refine sum_le_sum fun x _ => ?_
      rw [← mul_assoc,mul_comm k]
      exact mul_le_mul_of_nonneg_right ((le_div_iff₀ hk).mp (hm x)) (hf.pos _)
    _ = d := by rw [← mul_sum,show ∑ x, f x = 1 from hf.total,mul_one]

theorem Flow.log_test (h : Flow Q α ν V) (k : ℝ) (hk : 0 < k) :
    ip α (log ∘ (V + ν)) + log k ≤ k * (ip α V + ip α ν) := by
  have e : log k = ∑ x, α x * log k := by
    rw [← sum_mul,show ∑ x, α x = 1 from h.source.total,one_mul]
  rw [e,ip,ip,ip,← sum_add_distrib,← sum_add_distrib,mul_sum]
  refine sum_le_sum fun x _ => ?_
  rcases (h.source.pos x).eq_or_lt with hz|hp
  · simp [hz.symm]
  have hn : 0 ≤ Q.act V x := sum_nonneg fun y _ => mul_nonneg (Q.pos x y) (h.pos _)
  have hpos : 0 < V x + ν x := by linarith [h.balance x,h.pos x]
  have ht := log_le_sub_one_of_pos (mul_pos hpos hk)
  rw [log_mul hpos.ne' hk.ne'] at ht
  simp only [Function.comp_apply,Pi.add_apply]
  nlinarith only [mul_le_mul_of_nonneg_left ht hp.le,hp]

theorem Flow.initial (h : Flow Q α ν V) (ρ γ : ℝ) (hr : Rayleigh Q ρ)
    (hρ : ρ ≤ 1-γ) (hγ : 0 < γ) (k d : ℝ) (hk : 0 < k) (hm : ∀ x, α x ≤ d/k)
    (hmass : k * ((mass V)^2 / Fintype.card X) ≤ 576) :
    ip α (log ∘ (V + ν)) + log k ≤ (576*γ+4*d)/(2*γ)+d := by
  apply (h.log_test k hk).trans
  rw [mul_add]
  apply add_le_add _ (flat_ip hk hm h.sink)
  rw [le_div_iff₀ (by positivity : 0 < 2*γ)]
  nlinarith only [mul_le_mul_of_nonneg_left (h.source_bound ρ γ hr hρ hγ) hk.le,
    mul_le_mul_of_nonneg_left hmass hγ.le,flat_ip hk hm h.source]

end
end Entropic
