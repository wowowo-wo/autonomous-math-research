import Light.ChartArea
import Light.Density

namespace Light
open MeasureTheory MeasureTheory.Measure Metric Set
open scoped ENNReal

variable {X Y Z : Type*}
    [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    [MetricSpace Z] [MeasurableSpace Z] [BorelSpace Z]

/-- One scale of the density comparison. The projection, the chart
and the distortion may all depend on the scale and center. -/
theorem disk_area {ι : Type*} [Countable ι] {p : X → Y} {f : Y → Z} {g : Z → Y}
    {Q : NNReal} {m R u a : ℝ} {x : X}
    (hp : LipschitzWith 1 p) (sur : Function.Surjective p)
    (near : ∀ v w, dist v w ≤ dist (p v) (p w) + u)
    (F : ι → Set X) (hi : ∀ i, Isometry ((F i).domRestrict p))
    (hmeas : ∀ i, MeasurableSet (p '' F i))
    (dis : Pairwise fun i j => Disjoint (p '' F i) (p '' F j))
    {E : Set X} (cover : ∀ y, y ∈ E ∨ ∃ i, y ∈ F i)
    (extra : μH[2] E ≤ ENNReal.ofReal a)
    (hm : 0 < m) (hq : 0 < (Q:ℝ)) (hr : u < R) (hR : 0 < R)
    (vol : ∀ s : ℝ, 0 < s → μH[2] (ball (f (p x)) s) = ENNReal.ofReal (m*s^2))
    (ff : LipschitzOnWith Q f (ball (p x) (R-u)))
    (gg : LipschitzOnWith Q g (ball (f (p x)) (Q*R)))
    (small : ball (f (p x)) ((R-u)/Q) ⊆ f '' ball (p x) (R-u))
    (large : ball (p x) R ⊆ g '' ball (f (p x)) (Q*R)) :
    ENNReal.ofReal (m*(R-u)^2/(Q:ℝ)^4) ≤ μH[2] (ball x R) ∧
    μH[2] (ball x R) ≤ ENNReal.ofReal (m*R^2*(Q:ℝ)^4) + ENNReal.ofReal a := by
  obtain ⟨lo,up⟩ := chart_area hm hq (sub_pos.mpr hr) hR vol ff gg small large
  exact ⟨lo.trans (collapse_lower (by norm_num) hp sur near x R),
    (collapse_upper (by norm_num) hp F hi hmeas dis cover x R).trans (add_le_add up extra)⟩

end Light
