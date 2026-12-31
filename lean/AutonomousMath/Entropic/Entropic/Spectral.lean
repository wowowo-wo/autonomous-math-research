import Entropic.EdgeAverage
import Entropic.Radius
import Entropic.Flat

namespace Entropic
open Real Finset
noncomputable section
variable {X : Type} [Fintype X] {Q : Kernel X} {α ν V : X → ℝ}

theorem root_energy (f : X → ℝ) (hn : ∀ x, 0 ≤ f x) :
    ip (sqrt ∘ f) (sqrt ∘ f) = mass f :=
  sum_congr rfl fun x _ => Real.mul_self_sqrt (hn x)

theorem Flow.spectral (h : Flow Q α ν V) (A κ : ℝ)
    (hA : 0 ≤ A) (hk : 0 ≤ κ) (sup : Supports A κ)
    (ρ : ℝ) (hr : Rayleigh Q ρ)
    (hroot : (mass (sqrt ∘ (V + ν)))^2 ≤ 10000 * Fintype.card X)
    (hc : (0:ℝ) < Fintype.card X) :
    (A-κ*ρ) * mass (V+ν) ≤
      entropy ν + ip α (log ∘ (V+ν)) + 8*(A+1) + 10000*κ := by
  have hn (x) : 0 ≤ (V + ν) x := add_nonneg (h.pos _) (h.sink.pos _)
  have hq := hr (sqrt ∘ (V+ν))
  rw [root_energy _ hn] at hq
  have he := h.estimate A κ hA hk sup
  dsimp only at he
  have ht := (div_le_iff₀ hc).mpr hroot
  nlinarith only [he,mul_le_mul_of_nonneg_left hq hk,mul_le_mul_of_nonneg_left ht hk]

theorem Law.basic (h : Law ν) (k d : ℝ) (hk : 0 < k) (hm : ∀ x, ν x ≤ d/k) :
    log k - d ≤ entropy ν := by
  have e : log k = ∑ x, ν x * log k := by
    rw [← sum_mul,show ∑ x, ν x = 1 from h.total,one_mul]
  have hb : ip ν (log ∘ ν) + log k ≤ d := by
    apply le_trans _ (flat_ip hk hm h)
    rw [e,ip,ip,← sum_add_distrib,mul_sum]
    refine sum_le_sum fun x _ => ?_
    rcases (h.pos x).eq_or_lt with hz|hp
    · simp [hz.symm]
    have ht := log_le_sub_one_of_pos (mul_pos hp hk)
    rw [log_mul hp.ne' hk.ne'] at ht
    simp only [Function.comp_apply]
    nlinarith only [mul_le_mul_of_nonneg_left ht hp.le,hp]
  unfold entropy
  linarith

def error (A κ d : ℝ) :=
  let γ := 1 - A/κ
  (576*γ+4*d)/(2*γ)+d + 8*(A+1) + 10000*κ + 20*A

theorem error_ge {A κ d : ℝ} (ha : 0 ≤ A) (hκ : 0 < κ) (hlt : A < κ) (hd : 0 ≤ d) :
    d ≤ error A κ d := by
  have hg : 0 < 1-A/κ := sub_pos.mpr ((div_lt_one hκ).mpr hlt)
  unfold error
  dsimp only
  linarith [show 0 ≤ (576*(1-A/κ)+4*d)/(2*(1-A/κ)) by positivity]

end
end Entropic
