import Light.RadialCriterion
import Mathlib.MeasureTheory.Measure.Hausdorff

namespace Light
open MeasureTheory Metric
open scoped ENNReal

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]

theorem ball_length (g : Interpolates X) {x y : X} {r : ℝ} (h : r ≤ dist x y) :
    ENNReal.ofReal r ≤ Measure.hausdorffMeasure 1 (ball x r) := by
  have hi : Set.Ico 0 r ⊆ dist x '' ball x r := by
    intro u hu
    obtain ⟨z,hz,_⟩ := g x y u hu.1 (hu.2.le.trans h)
    exact ⟨z, by rw [mem_ball, dist_comm, hz]; exact hu.2, hz⟩
  have hh := (radial_lipschitz x).hausdorffMeasure_image_le (show (0:ℝ) ≤ 1 by norm_num)
    (ball x r)
  have hm := (measure_mono hi).trans hh
  simpa [hausdorffMeasure_real, Real.volume_Ico] using hm

def LinearLength (X : Type*) [MetricSpace X] [MeasurableSpace X] [BorelSpace X] (A : ℝ) :=
  ∀ x : X, ∀ R : ℝ, 0 < R → Measure.hausdorffMeasure 1 (ball x R) ≤ ENNReal.ofReal (A*R)

theorem length_one [Nontrivial X] (g : Interpolates X) {A : ℝ} (hA : LinearLength X A) :
    1 ≤ A := by
  obtain ⟨x,y,hxy⟩ := exists_pair_ne X
  have hd := dist_pos.mpr hxy
  have hh := (ball_length g (le_refl (dist x y))).trans (hA x _ hd)
  rw [ENNReal.ofReal_le_ofReal_iff'] at hh
  exact le_of_mul_le_mul_right (by rw [one_mul]; exact hh.resolve_right hd.not_ge) hd

theorem length_packing {ι : Type} [Fintype ι] (g : Interpolates X) {A : ℝ}
    (hA : LinearLength X A) (h1 : 1 ≤ A)
    {p q : X} {r t : ℝ} (hr : 0 < r) (ht : 512 ≤ t) (hq : t*r/2 ≤ dist p q)
    (z : ι → X) (hz : ∀ i, dist p (z i) < t*r)
    (hu : ∀ i j, dist (z i) (z j) ≤ 2*r → i = j) :
    (Fintype.card ι : ℝ) ≤ A*(t+1) := by
  have hp : 0 < t + 1 := by linarith
  have ha : 0 < A := by linarith
  have hdis : Pairwise (Function.onFun Disjoint fun i => ball (z i) r) := by
    intro i j hij
    apply Set.disjoint_left.mpr
    intro x hx hy
    rw [mem_ball] at hx hy
    exact hij (hu i j (by linarith [dist_triangle_left (z i) (z j) x]))
  have hsub : (⋃ i, ball (z i) r) ⊆ ball p ((t+1)*r) := by
    intro x hx
    obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hx
    rw [mem_ball] at hi ⊢
    linarith [dist_triangle_right x p (z i), hz i]
  have hlo (i : ι) : ENNReal.ofReal r ≤ Measure.hausdorffMeasure 1 (ball (z i) r) := by
    by_cases h : r ≤ dist (z i) p
    · exact ball_length g h
    exact ball_length g (y := q) (by
      linarith [dist_triangle_left p q (z i), mul_le_mul_of_nonneg_right ht hr.le])
  have hm := (measure_mono hsub).trans (hA p _ (mul_pos hp hr))
  rw [measure_iUnion hdis (fun _ => measurableSet_ball), tsum_fintype] at hm
  have hs : ENNReal.ofReal ((Fintype.card ι:ℝ)*r) ≤ ENNReal.ofReal (A*((t+1)*r)) := by
    apply le_trans _ hm
    have hh := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hlo i)
    simpa [ENNReal.ofReal_mul (Nat.cast_nonneg _)] using hh
  rw [ENNReal.ofReal_le_ofReal_iff (by positivity), ← mul_assoc A] at hs
  exact le_of_mul_le_mul_right hs hr

theorem radial_exponential [Nontrivial X] (g : Interpolates X)
    {A : ℝ} (hA : LinearLength X A) (o : X) :
    LipschitzWith 1 (dist o) ∧ Controls (dist o) (Real.exp (3000*A)) := by
  refine ⟨radial_lipschitz o, ?_⟩
  intro r hr E hE p q h
  by_contra! hq
  have h1 := length_one g hA
  let t := Real.exp (3000*A)
  have ht : 512 ≤ t := by unfold t; linarith [Real.add_one_le_exp (3000*A)]
  have hq' : t*r/2 ≤ dist p q := by
    change dist p q > t*r at hq
    linarith [dist_nonneg (x := p) (y := q)]
  obtain ⟨n,m,hn,z,hz,hu⟩ := radial_grid g hE h hr ht hq'
  have hc := length_packing g hA h1 hr ht hq' z hz hu
  simp only [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul] at hc
  have hlog : Real.log t = 3000*A := Real.log_exp _
  rw [hlog] at hn
  linarith [mul_le_mul_of_nonneg_left ht (show 0 ≤ A by linarith)]

end Light
