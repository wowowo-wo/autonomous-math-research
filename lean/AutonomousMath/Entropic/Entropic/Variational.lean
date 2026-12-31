import Entropic.Gap

namespace Entropic
open Finset
variable {X : Type} [Fintype X]

def Upper (Q : Kernel X) (ρ : ℝ) :=
  ∀ a : X → ℝ, mass a = 0 → ip a (Q.act a) ≤ ρ * ip a a

theorem Upper.rayleigh [Nonempty X] {Q : Kernel X} {ρ : ℝ}
    (h : Upper Q ρ) (hp : 0 ≤ ρ) : Rayleigh Q ρ := by
  intro g
  let c := mass g / Fintype.card X
  let a := fun x => g x - c
  have hn : 0 < (Fintype.card X : ℝ) := by exact_mod_cast Fintype.card_pos
  have ha : mass a = 0 := by
    simp only [mass,a,sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul]
    exact sub_eq_zero.mpr (mul_div_cancel₀ (mass g) hn.ne').symm
  have act (x : X) : Q.act a x = Q.act g x - c := by
    simp only [Kernel.act,a,mul_sub,sum_sub_distrib,← sum_mul,Q.rows,one_mul]
  have shift (f : X → ℝ) (hf : mass f = mass g) :
      ip a (fun x => f x - c) = ip g f - (mass g)^2 / Fintype.card X := by
    calc
      _ = ip a f - mass a * c := by simp only [ip,mass,mul_sub,sum_sub_distrib,sum_mul]
      _ = ip g f - c * mass f := by
        rw [ha,zero_mul,sub_zero]
        simp only [ip,mass,a,sub_mul,sum_sub_distrib,mul_sum]
      _ = _ := by rw [hf]; unfold c; ring
  have hs := h a ha
  rw [funext act,shift _ (Q.mass g),show ip a a = _ from shift g rfl] at hs
  linarith only [hs,mul_nonneg hp (div_nonneg (sq_nonneg (mass g)) hn.le)]

theorem upper_of_absolute {Q : Kernel X} {ρ : ℝ} (hp : 0 < ρ)
    (h : ∀ a : X → ℝ, mass a = 0 → ip (Q.act a) (Q.act a) ≤ ρ^2 * ip a a) :
    Upper Q ρ := by
  intro a ha
  have e : 2*ρ*ip a (Q.act a) ≤ ρ^2*ip a a + ip (Q.act a) (Q.act a) := by
    simp only [ip,mul_sum,← sum_add_distrib]
    exact sum_le_sum fun x _ => by nlinarith only [sq_nonneg (ρ*a x-Q.act a x)]
  apply le_of_mul_le_mul_left _ hp
  linarith only [e,h a ha]

end Entropic
