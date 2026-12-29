import PlaneFit.Algorithm

/-!
# Rational inputs and arbitrary units

The common unit can be chosen by multiplying denominators. The conclusion
allows all choices that make the readings integral.
-/

namespace PlaneFit

variable {V : Type*} {D : V → V → ℝ} {X Y : V → ℝ} {κ : ℝ}

theorem Competitive.rescale (hκ : 0 < κ)
    (hc : Competitive (fun i j => D i j / κ) X Y) :
    Competitive D (fun i => κ * X i) (fun i => κ * Y i) := by
  intro x y ε hf
  have he : Fits (fun i j => D i j / κ) (ε / κ) (fun i => x i / κ) (fun i => y i / κ) :=
    (fits_div_iff hκ).mpr (by rwa [div_mul_cancel₀ _ hκ.ne'])
  have h := (hc _ _ _ he).rescale hκ
  rwa [mul_assoc (2 * 10^28 : ℝ), div_mul_cancel₀ _ hκ.ne'] at h

/-- Integral certificates expressed in the original units. -/
def Result (D : V → V → ℝ) (X Y : V → ℝ) : Prop :=
  ∃ κ : ℝ, 0 < κ ∧ (∀ i j, ∃ m : ℤ, D i j / κ = (m : ℝ)) ∧
    ∃ X' Y', IntegerOutput (fun i j => D i j / κ) X' Y' ∧
      X = (fun i => κ * X' i) ∧ Y = (fun i => κ * Y' i)

/-- For a finite nonempty rational table the fitting procedure has
outputs, and every output has maximum absolute error at most
2 times 10^28 times that of any real planar placement. -/
theorem rational_fitting [Fintype V] [Nonempty V] (A : V → V → ℚ)
    (hD : Table (fun i j => (A i j : ℝ))) :
    (∃ X Y, Result (fun i j => (A i j : ℝ)) X Y) ∧
    (∀ X Y, Result (fun i j => (A i j : ℝ)) X Y →
      Competitive (fun i j => (A i j : ℝ)) X Y) := by
  constructor
  · obtain ⟨κ, hp, hint⟩ := denominator A
    obtain ⟨X,Y,h⟩ := (integer_fitting (hD.div hp) hint).1
    exact ⟨_,_,κ,hp,hint,X,Y,h,rfl,rfl⟩
  · rintro X Y ⟨κ, hp, hint, X', Y', h, rfl, rfl⟩
    exact Competitive.rescale hp ((integer_fitting (hD.div hp) hint).2 X' Y' h)

end PlaneFit
