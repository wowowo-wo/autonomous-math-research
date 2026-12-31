import Light.TwinPointed
import Light.TwinBlowup

namespace Light.Twin
open Set Metric Filter
universe u
variable {Y Z : Type u} [MetricSpace Y] [MetricSpace Z]

theorem models_frequently {z : Y} {o : Z} {r : ℕ → ℝ} (hr : ∀ i, 0 < r i)
    {φ : ℕ → ℕ} (hp : StrictMono φ) (h : ConvergesAt z (r ∘ φ) o)
    (A : NNReal) (e : ℝ) (ep : 0 < e) :
    ∃ᶠ i in atTop, Models z o A (r i) e := by
  apply frequently_atTop.mpr
  intro m
  obtain ⟨i,⟨F,hz,d,_⟩,hi⟩ := ((h (A+1) e (by positivity) ep).and
    (hp.tendsto_atTop.eventually (eventually_ge_atTop m))).exists
  have sub : closedBall z (((A:ℝ)+1)*r (φ i)) ⊆ closedBall z ((A+1+e)*r (φ i)) :=
    closedBall_subset_closedBall (mul_le_mul_of_nonneg_right (by linarith) (hr _).le)
  exact ⟨φ i,hi,F,hz,fun x hx y hy => d x (sub hx) y (sub hy)⟩

/-- Every Lipschitz light map to a doubling metric space forces a
light curve of diameter at least 1/C in a midpoint set of a tangent.
The image of the chosen point is the fixed center of the blowup,
and the limit basepoint is one endpoint of the pair. -/
theorem midpoint_tangents (M : ℕ → ℕ) {U : Set (Limit M)} (ho : IsOpen U)
    (doubling : Doubling Y) {f : U → Y} {C : ℝ} {A : NNReal}
    (hf : LipschitzWith A f) (hc : 0 < C) (h : Controls f C) :
    Dense {w : U | ∃ (Z : Type u) (_ : MetricSpace Z) (_ : ProperSpace Z) (o : Z)
      (s : ℕ → ℝ), (∀ n, 0 < s n) ∧ Tendsto s atTop (nhds 0) ∧
        ConvergesAt (f w) s o ∧ MidpointCurve o A C} := by
  have de : Dense {w : U | ∃ r : ℕ → ℝ, (∀ i, 0 < r i) ∧ Tendsto r atTop (nhds 0) ∧
      ∀ (Z : Type u) [MetricSpace Z] [ProperSpace Z] (o : Z),
      (∀ e : ℝ, 0 < e → ∃ᶠ i in atTop, Models (f w) o A (r i) e) →
        MidpointCurve o A C} := dense_midpoint_curves M ho hf hc h
  apply de.mono
  rintro w ⟨r,hr,hz,curves⟩
  obtain ⟨Z,met,pr,o,φ,hφ,g⟩ := doubling_limit doubling (f w) hr
  exact ⟨Z,met,pr,o,r ∘ φ,fun _ => hr _,hz.comp hφ.tendsto_atTop,g,
    curves Z o (models_frequently hr hφ g A)⟩

end Light.Twin
