import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset

namespace HubLabels

/-- Total vertex price of a finite set. -/
noncomputable def price {V : Type*} (c : V → ℝ) (S : Finset V) : ℝ := ∑ x ∈ S, c x

end HubLabels
