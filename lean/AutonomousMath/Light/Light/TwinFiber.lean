import Light.TwinCarry
import Light.TwinCurveLight
import Light.TwinCurveLimit
import Light.TwinSpan

namespace Light.Twin
open Set Metric Filter UniformSpace
variable {D Y Z : Type*} [MetricSpace D] [MetricSpace Y] [MetricSpace Z]
  {f : D → Y} {A : NNReal} {C : ℝ} {z : Y} {o : Z}

/-- A light curve in the set of midpoints between the basepoint
and one other point. Both constants of the original map are retained. -/
def MidpointCurve (o : Z) (A : NNReal) (C : ℝ) : Prop :=
  ∃ b : Z, ∃ v : Interval → Z, o ≠ b ∧ LipschitzWith A v ∧ Controls v C ∧
    (∃ s t, 1/C ≤ dist (v s) (v t)) ∧
    ∀ t, dist o (v t) = dist o b/2 ∧ dist (v t) b = dist o b/2

theorem close_limit {l : Filter ℕ} {a b e : ℕ → ℝ} {t : ℝ}
    (ha : Tendsto a l (nhds t)) (he : Tendsto e l (nhds 0))
    (h : ∀ i, |b i - a i| ≤ e i) : Tendsto b l (nhds t) := by
  have low : Tendsto (fun n => a n - e n) l (nhds t) := by simpa using ha.sub he
  have high : Tendsto (fun n => a n + e n) l (nhds t) := by simpa using ha.add he
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le low high
    (fun i => by linarith only [(abs_le.mp (h i)).1])
    (fun i => by linarith only [(abs_le.mp (h i)).2])

theorem fiber_curve [ProperSpace Z] (hf : LipschitzWith A f) (hc : 0 < C) (h : Controls f C)
    {r : ℕ → ℝ} (hr : ∀ i, 0 < r i) {a : ℕ → Y}
    (ha : ∀ i, dist (a i) z < r i / ((i:ℝ)+1))
    (hw : ∀ i : ℕ, Samples f A (1/((i:ℝ)+1)) (r i) (a i))
    (good : ∀ e : ℝ, 0 < e → ∃ᶠ i in atTop, Models z o A (r i) e) :
    MidpointCurve o A C := by
  let e (i : ℕ) := 1 / ((i:ℝ)+1)
  have hz : Tendsto e atTop (nhds 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  choose t q B u tp box close ds using fun i : ℕ =>
    carry_row hr ha hw good (by unfold e;positivity : 0 < e i) (div_le_self zero_le_one (by simp))
  have hz4 : Tendsto (fun i => 4*e i) atTop (nhds 0) := by simpa using hz.const_mul 4
  obtain ⟨l,hl,b,v,le,conv,mid⟩ := curve_limit o hz4 B u box
  have dh (s w : Interval) :
      Tendsto (fun n => dist (q n s) (q n w) / t n) l (nhds (dist s w)) := by
    have hz2 : Tendsto (fun i => 2*e i) l (nhds 0) := by
      simpa using (hz.mono_left le).const_mul 2
    exact close_limit tendsto_const_nhds hz2 (fun i => ds i s w)
  have di (s w : Interval) :
      Tendsto (fun n => dist (f (q n s)) (f (q n w)) / t n) l (nhds (dist (v s) (v w))) := by
    apply close_limit ((conv s).dist (conv w)) (hz.mono_left le)
    intro i
    rw [abs_sub_comm]
    exact (close i s w).le
  obtain ⟨lv,cv⟩ := curve_light hf hc h q t tp v dh di
  obtain ⟨s,w,sw⟩ := span_attained hc cv lv.continuous
  refine ⟨b,v,dist_pos.mp ?_,lv,cv,⟨s,w,sw⟩,mid⟩
  linarith only [sw,dist_triangle_left (v s) (v w) o,(mid s).1,(mid w).1,
    show 0 < 1/C by positivity]

end Light.Twin
