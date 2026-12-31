import Entropic.Average

namespace Entropic
open Real Finset
noncomputable section
variable {X : Type} [Fintype X]
  {Q : Kernel X} {α ν V : X → ℝ}

theorem Flow.test (h : Flow Q α ν V) (g : X → ℝ) :
    avg Q (fun x y => (V x-V y)*(g x-g y)) = 4*(ip α g-ip ν g) := by
  let F := fun x y => g x*(V x-V y)
  have he : avg Q F = 2*(ip α g-ip ν g) := by
    unfold avg F ip
    rw [← sum_sub_distrib,mul_sum]
    refine sum_congr rfl ?_
    intro x _
    calc
      _ = (∑ y, Q.q x y * (V x - V y)) * g x := by
        rw [sum_mul]
        exact sum_congr rfl fun y _ => by ring
      _ = _ := by
        simp only [mul_sub,sum_sub_distrib,Q.row]
        change (V x-Q.act V x)*g x = _
        rw [h.balance]
        ring
  have e : (fun x y => (V x-V y)*(g x-g y)) = fun x y => F x y + F y x := by
    funext x y
    unfold F
    ring
  rw [e,avg_add Q F (fun x y => F y x),avg_sym Q F,he]
  ring

theorem Flow.zero (h : Flow Q α ν V) (x y : X) (hp : 0 < Q.q x y)
    (hx : V x + ν x = 0) : V y = 0 := by
  have hl : Q.q x y * V y ≤ Q.act V x :=
    single_le_sum (f := fun z => Q.q x z * V z)
      (fun z _ => mul_nonneg (Q.pos _ _) (h.pos _)) (mem_univ y)
  have hb := h.balance x
  have hn := h.sink.pos x
  have ha := h.source.pos x
  exact le_antisymm (le_of_mul_le_mul_left (by rw [mul_zero]; linarith [h.pos x]) hp) (h.pos _)

end
end Entropic
