import ComponentCosts.Basic

/-! Gates hold exactly. The error parameter bounds each output comparison
individually, regardless of the number of comparisons. -/
namespace ComponentCosts
open Module

structure Circuit (ι : Type) where
  one : ι
  plus : ι → ι → ι → Prop
  times : ι → ι → ι → Prop
  check : ι → ι → Prop

variable {ι K E : Type} [Field K] [AddCommGroup E] [Module K E]

def Solves (F : Circuit ι) (e : ℕ) (m : ι → Module.End K E) : Prop :=
  m F.one = 1 ∧
  (∀ i j k, F.plus i j k → m k = m i + m j) ∧
  (∀ i j k, F.times i j k → m k = m i * m j) ∧
  (∀ i j, F.check i j → finrank K (LinearMap.range (m i - m j)) ≤ e)

inductive Term (α : Type) where
  | var (a : α)
  | one
  | add (l r : Term α)
  | mul (l r : Term α)

def Term.eval {α : Type} (v : α → Module.End K E) : Term α → Module.End K E
  | .var a => v a
  | .one => 1
  | .add l r => l.eval v + r.eval v
  | .mul l r => l.eval v * r.eval v

def Realizes {α β : Type} (L R : β → Term α) (e : ℕ) (v : α → Module.End K E) : Prop :=
  ∀ b, finrank K (LinearMap.range ((L b).eval v - (R b).eval v)) ≤ e

end ComponentCosts
