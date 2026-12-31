import Entropic.Edge

namespace Entropic
open Real Finset
noncomputable section

variable {X : Type} [Fintype X]

def mass (f : X → ℝ) := ∑ x, f x
def ip (f g : X → ℝ) := ∑ x, f x * g x
def entropy (f : X → ℝ) := -ip f (log ∘ f)

structure Law (f : X → ℝ) : Prop where
  pos : ∀ x, 0 ≤ f x
  total : mass f = 1

structure Kernel (X : Type) [Fintype X] where
  q : X → X → ℝ
  pos : ∀ x y, 0 ≤ q x y
  sym : ∀ x y, q x y = q y x
  rows : ∀ x, ∑ y, q x y = 1

def Kernel.act (Q : Kernel X) (f : X → ℝ) (x : X) := ∑ y, Q.q x y * f y

structure Flow (Q : Kernel X) (α ν V : X → ℝ) : Prop where
  source : Law α
  sink : Law ν
  pos : ∀ x, 0 ≤ V x
  balance : ∀ x, V x - Q.act V x = 2*(α x - ν x)

variable (Q : Kernel X)

theorem Kernel.row (f : X → ℝ) (x : X) : ∑ y, Q.q x y * f x = f x := by
  rw [← sum_mul,Q.rows,one_mul]

theorem Kernel.reverse (F : X → X → ℝ) :
    ∑ x, ∑ y, Q.q x y * F y x = ∑ x, ∑ y, Q.q x y * F x y := by
  rw [sum_comm]
  exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by rw [Q.sym]

theorem Kernel.mass (f : X → ℝ) : Entropic.mass (Q.act f) = Entropic.mass f := by
  unfold Entropic.mass Kernel.act
  rw [Q.reverse (fun x _ => f x)]
  simp_rw [Q.row]

end
end Entropic
