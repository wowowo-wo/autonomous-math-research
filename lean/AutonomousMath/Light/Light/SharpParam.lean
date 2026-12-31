import Light.SharpLength

namespace Light.Sharp
open Set

variable {X : Type*} [MetricSpace X]

def Traces (x y : X) (s : ℝ) : Prop :=
  ∃ f : ℝ → X, LipschitzWith 1 f ∧ f 0 = x ∧ f s = y

theorem trace_interval {x y a b : ℝ} {f : ℝ → X}
    (h : LipschitzOnWith 1 f (Icc a b)) (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) :
    Traces (f x) (f y) (dist x y) := by
  let k (u : ℝ) := if x ≤ y then x+u else x-u
  let p (u : ℝ) := max a (min b (k u))
  have hk : LipschitzWith 1 k := by
    apply LipschitzWith.of_dist_le_mul
    intro u v
    unfold k
    split <;> simp [Real.dist_eq,abs_sub_comm u v]
    rw [show x-u+v-x = v-u by ring]
  have hp : LipschitzWith 1 p := by
    simpa [p] using (LipschitzWith.const a).max ((LipschitzWith.const b).min hk)
  have hm (u : ℝ) : p u ∈ Icc a b :=
    ⟨le_max_left _ _,max_le (hx.1.trans hx.2) (min_le_left _ _)⟩
  have h0 : k 0 = x := by simp [k]
  have hd : k (dist x y) = y := by
    rw [Real.dist_eq]
    unfold k
    split
    · rw [abs_of_nonpos (by linarith)];ring
    · rw [abs_of_nonneg (by linarith)];ring
  refine ⟨fun u => f (p u),LipschitzWith.of_dist_le_mul fun u v => ?_,?_,?_⟩
  ·
    simpa using (h.dist_le_mul _ (hm u) _ (hm v)).trans
      (mul_le_mul_of_nonneg_left (hp.dist_le_mul u v) (by positivity))
  · simp [p,h0,min_eq_right hx.2,max_eq_right hx.1]
  · simp [p,hd,min_eq_right hy.2,max_eq_right hy.1]

theorem Traces.join {x y z : X} {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t)
    (h : Traces x y s) (k : Traces y z t) : Traces x z (s+t) := by
  obtain ⟨f,hf,h0,h1⟩ := h
  obtain ⟨g,hg,h2,h3⟩ := k
  let w (u : ℝ) := if u ≤ s then f u else g (u-s)
  have hl (u : ℝ) (hu : u ≤ s) : w u = f u := ite_eq_left hu
  have hr (u : ℝ) (hu : s ≤ u) : w u = g (u-s) := by
    rcases hu.eq_or_lt with rfl | hh
    · simp [w,h1,h2]
    exact ite_eq_right hh.not_ge
  refine ⟨w,LipschitzWith.of_dist_le_mul ?_,by rw [hl 0 hs,h0],
    by rw [hr _ (by linarith),add_sub_cancel_left,h3]⟩
  intro u v
  simp only [NNReal.coe_one,one_mul]
  wlog huv : u ≤ v generalizing u v
  · rw [dist_comm,dist_comm u]
    exact this v u (le_of_not_ge huv)
  by_cases hv : v ≤ s
  · rw [hl _ hv,hl _ (huv.trans hv)]
    simpa using hf.dist_le_mul u v
  by_cases hu : s ≤ u
  · rw [hr _ hu,hr _ (hu.trans huv)]
    simpa [Real.dist_eq] using hg.dist_le_mul (u-s) (v-s)
  rw [hl _ (le_of_not_ge hu),hr _ (le_of_not_ge hv)]
  have h4 := hf.dist_le_mul u s
  have h5 := hg.dist_le_mul 0 (v-s)
  rw [h1,NNReal.coe_one,one_mul,Real.dist_eq,abs_of_nonpos (by linarith)] at h4
  rw [h2,NNReal.coe_one,one_mul,Real.dist_eq,abs_of_nonpos (by linarith)] at h5
  rw [Real.dist_eq,abs_of_nonpos (by linarith)]
  linarith [dist_triangle (f u) y (g (v-s))]

theorem Route.trace {S : Set P} {F : P → X} (hf : Respects S F)
    {x y : P} {s : ℝ} (h : Route S x y s) : Traces (F x) (F y) s := by
  induction h with
  | line h hs hx hy => exact trace_interval (hf h hs) hx hy
  | join h k ih ik => exact ih.join (dist_nonneg.trans h.bound) (dist_nonneg.trans k.bound) ik

end Light.Sharp
