import Entropic.Kernel

namespace Entropic
open Real Finset
noncomputable section
variable {X : Type} [Fintype X]

def avg (Q : Kernel X) (F : X → X → ℝ) := ∑ x, ∑ y, Q.q x y * F x y

variable (Q : Kernel X)

theorem avg_add (f g : X → X → ℝ) :
    avg Q (fun x y => f x y + g x y) = avg Q f + avg Q g := by
  simp only [avg,mul_add,sum_add_distrib]

theorem avg_sub (f g : X → X → ℝ) :
    avg Q (fun x y => f x y - g x y) = avg Q f - avg Q g := by
  simp only [avg,mul_sub,sum_sub_distrib]

theorem avg_mul (c : ℝ) (f : X → X → ℝ) :
    avg Q (fun x y => c * f x y) = c * avg Q f := by
  simp only [avg,mul_sum,mul_left_comm c]

theorem avg_end (f : X → ℝ) : avg Q (fun x _ => f x) = mass f := by
  simp_rw [avg,Q.row,mass]

theorem avg_cross (f g : X → ℝ) : avg Q (fun x y => f x*g y) = ip f (Q.act g) := by
  simp only [avg,ip,Kernel.act,mul_sum,mul_left_comm (f _)]

theorem avg_sym (f : X → X → ℝ) :
    avg Q (fun x y => f y x) = avg Q f := Q.reverse f

theorem avg_both (f : X → ℝ) : avg Q (fun x y => f x + f y) = 2 * mass f := by
  rw [avg_add Q (fun x _ => f x) (fun _ y => f y),avg_sym Q (fun x _ => f x),
    avg_end,two_mul]

end
end Entropic
