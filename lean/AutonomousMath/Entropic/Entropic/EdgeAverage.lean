import Entropic.Dirichlet

namespace Entropic
open Real Finset
noncomputable section
variable {X : Type} [Fintype X] {Q : Kernel X} {α ν V : X → ℝ}

theorem Flow.sink_log (h : Flow Q α ν V) :
    -entropy ν ≤ ip ν (log ∘ (V+ν)) := by
  rw [entropy,neg_neg]
  refine sum_le_sum fun x _ => ?_
  rcases (h.sink.pos x).eq_or_lt with hz|hp
  · simp [Function.comp,hz.symm]
  exact mul_le_mul_of_nonneg_left
    (log_le_log hp (show ν x ≤ (V+ν) x by simp [h.pos x])) hp.le

theorem Flow.estimate (h : Flow Q α ν V) (A κ : ℝ)
    (hA : 0 ≤ A) (hk : 0 ≤ κ) (sup : Supports A κ) :
    let f := V + ν
    A * mass f - κ * ip (sqrt ∘ f) (Q.act (sqrt ∘ f)) ≤
      entropy ν + ip α (log ∘ f) + 8*(A+1) := by
  intro f
  let g := log ∘ f
  let r := sqrt ∘ f
  have bound :
      avg Q (fun x y => 2*A*(f x+f y) - 4*κ*(r x*r y)) ≤
      avg Q (fun x y => (V x-V y)*(g x-g y) + 16*(A+1)*(ν x+ν y)) := by
    refine sum_le_sum fun x _ => sum_le_sum fun y _ => ?_
    rcases (Q.pos x y).eq_or_lt with hz|hp
    · simp [hz.symm]
    apply mul_le_mul_of_nonneg_left _ hp.le
    have e := edge A κ hA hk sup (f x) (f y) (V x) (V y) (h.pos _)
      (le_add_of_nonneg_right (h.sink.pos _)) (h.pos _) (le_add_of_nonneg_right (h.sink.pos _))
      (h.zero x y hp) (h.zero y x (by rwa [Q.sym]))
    simp only [r,g,Function.comp_apply,f,Pi.add_apply]
    simp only [f,Pi.add_apply,add_sub_cancel_left] at e
    linarith only [e]
  rw [avg_sub,avg_mul,avg_mul,avg_both,avg_cross,
    avg_add,h.test,avg_mul,avg_both,h.sink.total] at bound
  change A * mass f - κ * ip r (Q.act r) ≤ entropy ν + ip α g + 8*(A+1)
  have ht : -entropy ν ≤ ip ν g := h.sink_log
  linarith only [bound,ht]

end
end Entropic
