import Exactness.RowMass
import Exactness.Compact

namespace Exactness
open Classical Finset
noncomputable section

variable {X : Type}

theorem patch (C : X → Set X) (δ : X → X → ℝ)
    (h : ∀ F : Finset X, ∃ p : X → Row X,
      (∀ x ∈ F, ∀ y, y ∉ C x → (p x).weight y = 0) ∧
      ∀ x ∈ F, ∀ y ∈ F, Close (p x) (p y) (δ x y)) :
    ∃ p : X → Row X, (∀ x y, Disjoint (C x) (C y) → (p x).weight y = 0) ∧
      ∀ x y, Close (p x) (p y) (δ x y) := by
  have hc : ∀ F : Finset X, ∃ μ : X → Charge X, (∀ x ∈ F, (μ x).mass (C x) = 1) ∧
      ∀ x ∈ F, ∀ y ∈ F, ∀ A, (μ x).mass A ≤ (μ y).mass A + δ x y := by
    intro F
    obtain ⟨p,sp,b⟩ := h F
    exact ⟨fun x => (p x).charge,fun x hx => (p x).full _ (sp x hx),
      fun x hx y hy => (b x hx y hy).all⟩
  obtain ⟨μ,sp,b⟩ := compact C δ hc
  obtain ⟨p,s,t⟩ := atomize C μ sp
  exact ⟨p,s,fun x y => t x y _ (b x y)⟩

variable (X) [MetricSpace X]

def Kernel (R S ε : ℝ) :=
  ∃ p : X → Row X, (∀ x y, S < dist x y → (p x).weight y = 0) ∧
    ∀ x y, dist x y ≤ R → Close (p x) (p y) ε

def Tests (R S ε : ℝ) :=
  ∀ F : Finset X, ∃ p : X → Row X,
    (∀ x ∈ F, ∀ y, y ∉ F ∨ S < dist x y → (p x).weight y = 0) ∧
    ∀ x ∈ F, ∀ y ∈ F, dist x y ≤ R → Close (p x) (p y) ε

variable {X}
theorem global_kernel {R S ε : ℝ} (h : Tests X R S ε) :
    Kernel X R (2*S) ε := by
  let C := fun x : X => {y | dist x y ≤ S}
  let δ := fun x y : X => if dist x y ≤ R then ε else 1
  have aux : ∀ F : Finset X, ∃ p : X → Row X,
      (∀ x ∈ F, ∀ y, y ∉ C x → (p x).weight y = 0) ∧
      ∀ x ∈ F, ∀ y ∈ F, Close (p x) (p y) (δ x y) := by
    intro F
    obtain ⟨p,sp,b⟩ := h F
    refine ⟨p,fun x hx y hy => sp x hx y (.inr (lt_of_not_ge hy)),?_⟩
    intro x hx y hy
    by_cases near : dist x y ≤ R
    · simpa [δ,near] using b x hx y hy near
    intro J
    rw [← (p x).finite_mass,← (p y).finite_mass,show δ x y = 1 from ite_eq_right near]
    exact ((p x).charge.le_one _).trans (le_add_of_nonneg_left ((p y).charge.pos _))
  obtain ⟨p,sp,b⟩ := patch C δ aux
  refine ⟨p,?_,fun x y hxy => by simpa [δ,hxy] using b x y⟩
  intro x y hxy
  apply sp
  apply Set.disjoint_left.mpr
  intro z hx hy
  change dist x z ≤ S at hx
  change dist y z ≤ S at hy
  linarith [dist_triangle x z y,dist_comm z y]

end
end Exactness
