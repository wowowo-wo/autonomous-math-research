import Entropic.Dirichlet

namespace Entropic
open Real Finset
noncomputable section
variable {X : Type} [Fintype X] {Q : Kernel X} {α ν V : X → ℝ}

def Rayleigh (Q : Kernel X) (ρ : ℝ) : Prop :=
  ∀ g : X → ℝ, ip g (Q.act g) ≤ ρ * ip g g + (mass g)^2 / Fintype.card X

theorem ip_nonnegative (f : X → ℝ) : 0 ≤ ip f f :=
  sum_nonneg fun _ _ => mul_self_nonneg _

theorem ip_young (α V : X → ℝ) (γ : ℝ) :
    4*γ*ip α V ≤ γ^2*ip V V + 4*ip α α := by
  simp only [ip,mul_sum,← sum_add_distrib]
  exact sum_le_sum fun x _ => by nlinarith only [sq_nonneg (γ*V x-2*α x)]

theorem Flow.poincare (h : Flow Q α ν V) (ρ γ : ℝ) (hr : Rayleigh Q ρ)
    (hρ : ρ ≤ 1-γ) :
    γ*ip V V ≤ 2*ip α V + (mass V)^2 / Fintype.card X := by
  have e : ip V V - ip V (Q.act V) ≤ 2*ip α V := by
    unfold ip
    rw [← sum_sub_distrib,mul_sum]
    refine sum_le_sum fun x _ => ?_
    rw [← mul_sub,h.balance]
    nlinarith [h.pos x,h.sink.pos x]
  nlinarith [hr V,ip_nonnegative V]

theorem Flow.source_bound (h : Flow Q α ν V) (ρ γ : ℝ) (hr : Rayleigh Q ρ)
    (hρ : ρ ≤ 1-γ) (hγ : 0 < γ) :
    2*γ*ip α V ≤ γ*((mass V)^2 / Fintype.card X) + 4*ip α α := by
  have b := h.poincare ρ γ hr hρ
  nlinarith only [ip_young α V γ,mul_le_mul_of_nonneg_left b hγ.le]

end
end Entropic
