import FlowCube
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.Normed.Module.Ball.Pointwise

/-!
# Smoothing on finite-dimensional cubes

We realize a uniform law of radius r as the image of the uniform law on
the unit cube under u ↦ x + r • u. This includes r = 0. For r > 0, Haar
invariance gives the usual integral over the translated cube.

Two modifications keep the proof independent of measurable selections
on the infinitely many dyadic scales. First, after constructing the
finite set S, we round F(z) to its nearest point in S. The original
geometric witness F(Q(z)) controls the resulting error. Second, a smaller
concentric cube in the intersection suffices for the variation estimate.
The theorem `smooth` returns a finite probability vector at every point
and tests its change against every real 1-Lipschitz observable on S.
-/

open MeasureTheory Metric
open scoped Pointwise
set_option autoImplicit false
set_option maxHeartbeats 800000
namespace FlowSmooth
open FlowCube
variable {k : ℕ}


noncomputable def avg (x : Cube k) (r : ℝ) (f : Cube k → ℝ) : ℝ :=
  (∫ u in closedBall (0 : Cube k) 1, f (x + r • u)) /
    volume.real (closedBall (0 : Cube k) 1)

theorem vol_pos (x : Cube k) {r : ℝ} (hr : 0 < r) :
    0 < volume.real (closedBall x r) :=
  ENNReal.toReal_pos (measure_closedBall_pos volume x hr).ne' measure_closedBall_lt_top.ne

theorem vol (x : Cube k) {r : ℝ} (hr : 0 ≤ r) :
    volume.real (closedBall x r) = r^k * volume.real (closedBall (0 : Cube k) 1) := by
  rw [Measure.addHaar_real_closedBall volume x hr,
    Measure.addHaar_real_closedBall volume _ (show (0 : ℝ) ≤ 1 by norm_num)]
  simp only [one_pow, one_mul, Cube, Module.finrank_pi, Fintype.card_fin]

theorem avg_pos (x : Cube k) {r : ℝ} (hr : 0 < r) (f : Cube k → ℝ) :
    avg x r f = (∫ z in closedBall x r, f z) / volume.real (closedBall x r) := by
  have ht := (measurePreserving_add_left volume x).setIntegral_preimage_emb
    (Homeomorph.addLeft x).measurableEmbedding f (closedBall x r)
  have hh : (fun u => x + u) ⁻¹' closedBall x r = closedBall 0 r := by
    ext u
    simp only [Set.mem_preimage, mem_closedBall]
    rw [show dist (x + u) x = dist u 0 by simp]
  rw [hh] at ht
  have hs := Measure.setIntegral_comp_smul_of_pos volume (fun z => f (x + z))
    (closedBall (0 : Cube k) 1) hr
  rw [smul_closedBall' hr.ne', smul_zero, Real.norm_of_nonneg hr.le, mul_one, ht,
    smul_eq_mul, inv_mul_eq_div] at hs
  unfold avg
  rw [hs, div_div, vol x hr.le]
  simp only [Cube, Module.finrank_pi, Fintype.card_fin]

theorem avg_zero (x : Cube k) (f : Cube k → ℝ) : avg x 0 f = f x := by
  simp only [avg, zero_smul, add_zero, setIntegral_const, smul_eq_mul]
  exact mul_div_cancel_left₀ _ (vol_pos _ (by norm_num)).ne'

theorem avg_le (x : Cube k) {r M : ℝ} (hr : 0 ≤ r) (f : Cube k → ℝ)
    (h : ∀ z ∈ closedBall x r, |f z| ≤ M) : |avg x r f| ≤ M := by
  rcases hr.eq_or_lt with rfl | hr
  · rw [avg_zero]
    exact h _ (mem_closedBall_self le_rfl)
  rw [avg_pos x hr, abs_div, abs_of_pos (vol_pos x hr), div_le_iff₀ (vol_pos x hr)]
  simp only [← Real.norm_eq_abs] at *
  exact norm_setIntegral_le_of_norm_le_const measure_closedBall_lt_top h


private theorem one_side {A B C : Set (Cube k)} {M : ℝ} {e : Cube k → ℝ}
    (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hfa : volume A < ⊤) (hfb : volume B < ⊤)
    (hb : 0 < volume.real B) (hba : volume.real B ≤ volume.real A)
    (ha : C ⊆ A) (hc : C ⊆ B)
    (ia : IntegrableOn e A) (ib : IntegrableOn e B)
    (ea : ∀ z ∈ A, |e z| ≤ M) (eb : ∀ z ∈ B, |e z| ≤ M) :
    (∫ z in A, e z) / volume.real A - (∫ z in B, e z) / volume.real B ≤
      2*M*(1 - volume.real C / volume.real A) := by
  have ca : IntegrableOn (fun _ => M) A := integrableOn_const hfa.ne
  have cb : IntegrableOn (fun _ => M) B := integrableOn_const hfb.ne
  have cc := ca.mono_set ha
  have ic := ia.mono_set ha
  have left := setIntegral_mono_set (s := C) (ca.sub ia)
    ((ae_restrict_mem hA).mono fun z hz => show 0 ≤ M - e z from
      sub_nonneg.mpr (le_trans (le_abs_self _) (ea z hz)))
    (Filter.Eventually.of_forall fun _ => @ha _)
  have pos : ∀ z ∈ B, 0 ≤ M + e z := by
    intro z hz
    linarith only [(abs_le.mp (eb z hz)).1]
  have right := setIntegral_mono_set (s := C) (cb.add ib)
    ((ae_restrict_mem hB).mono fun z hz => pos z hz)
    (Filter.Eventually.of_forall fun _ => @hc _)
  have nonneg := setIntegral_nonneg (μ := volume) hB pos
  simp only [Pi.sub_apply, Pi.add_apply, integral_sub cc ic, integral_sub ca ia,
    integral_add cc ic, integral_add cb ib, setIntegral_const, smul_eq_mul] at left right nonneg
  have h2 : volume.real C*M + (∫ z in C, e z) ≤
      volume.real A * (M + (∫ z in B, e z) / volume.real B) := by
    apply right.trans
    have h3 : volume.real B * M + (∫ z in B, e z) =
        volume.real B * (M + (∫ z in B, e z) / volume.real B) := by
      rw [mul_add, mul_div_cancel₀ _ hb.ne']
    rw [h3] at nonneg ⊢
    exact mul_le_mul_of_nonneg_right hba ((mul_nonneg_iff_of_pos_left hb).mp nonneg)
  have hp := hb.trans_le hba
  apply (mul_le_mul_iff_right₀ hp).mp
  rw [mul_sub, mul_div_cancel₀ _ hp.ne', mul_left_comm (volume.real A) (2*M),
    mul_sub, mul_one, mul_div_cancel₀ _ hp.ne']
  linarith only [left, h2]


/-- The loss of common mass controls the difference of two normalized
integrals. The weight of C is computed using the larger volume. -/
private theorem overlap {x y : Cube k} {r s M : ℝ} {e : Cube k → ℝ}
    (hs : 0 < s) (hsr : s ≤ r) (C : Set (Cube k))
    (ha : C ⊆ closedBall x r) (hb : C ⊆ closedBall y s)
    (ia : IntegrableOn e (closedBall x r)) (ib : IntegrableOn e (closedBall y s))
    (ea : ∀ z ∈ closedBall x r, |e z| ≤ M) (eb : ∀ z ∈ closedBall y s, |e z| ≤ M) :
    |avg x r e - avg y s e| ≤
      2*M*(1 - volume.real C / volume.real (closedBall x r)) := by
  have hr := hs.trans_le hsr
  have hv : volume.real (closedBall y s) ≤ volume.real (closedBall x r) := by
    rw [vol y hs.le, vol x hr.le]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hs.le hsr k) measureReal_nonneg
  rw [avg_pos x hr, avg_pos y hs]
  apply abs_le.mpr
  constructor
  · have h := one_side measurableSet_closedBall measurableSet_closedBall
      measure_closedBall_lt_top measure_closedBall_lt_top (vol_pos y hs) hv ha hb ia.neg ib.neg
      (fun z hz => by simpa using ea z hz) (fun z hz => by simpa using eb z hz)
    simp only [Pi.neg_apply, integral_neg, neg_div] at h
    linarith only [h]
  · exact one_side measurableSet_closedBall measurableSet_closedBall
      measure_closedBall_lt_top measure_closedBall_lt_top (vol_pos y hs) hv ha hb ia ib ea eb

/-- A smaller concentric cube lies inside both supports. Its relative
volume gives the variation bound, even if the second law is a point mass. -/
theorem avg_variation {x y : Cube k} {r s M t : ℝ} {e : Cube k → ℝ}
    (hk : 0 < k) (hr : 0 < r) (hs : 0 ≤ s) (hsr : s ≤ r)
    (ht : dist x y + r - s ≤ t) (hm : 0 ≤ M)
    (ia : IntegrableOn e (closedBall x r)) (ib : IntegrableOn e (closedBall y s))
    (ea : ∀ z ∈ closedBall x r, |e z| ≤ M) (eb : ∀ z ∈ closedBall y s, |e z| ≤ M) :
    |avg x r e - avg y s e| ≤ 2*M*(k*(t/r)) := by
  have h0 := dist_nonneg (x := x) (y := y)
  rcases le_or_gt r t with h | h
  · have h1 : 1 ≤ t/r := (one_le_div hr).mpr h
    have h2 : 1 ≤ (k : ℝ) := by exact_mod_cast hk
    calc
      _ ≤ |avg x r e| + |avg y s e| := abs_sub _ _
      _ ≤ M + M := add_le_add (avg_le x hr.le e ea) (avg_le y hs e eb)
      _ = 2*M := by ring
      _ ≤ _ := le_mul_of_one_le_right (by positivity) (one_le_mul_of_one_le_of_one_le h2 h1)
  have hc : 0 < r - t := sub_pos.mpr h
  have hs' : 0 < s := by linarith only [ht,h,h0]
  have ha : closedBall x (r-t) ⊆ closedBall x r :=
    closedBall_subset_closedBall (by linarith only [ht,h0,hsr])
  have hb : closedBall x (r-t) ⊆ closedBall y s := by
    intro z hz
    rw [mem_closedBall] at hz ⊢
    linarith only [dist_triangle z x y, ht, hz]
  apply (overlap hs' hsr _ ha hb ia ib ea eb).trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [vol x hc.le, vol x hr.le, mul_div_mul_right _ _ (vol_pos _ (by norm_num)).ne',
    ← div_pow]
  have h1 : (r-t)/r ≤ 1 := (div_le_one hr).mpr (by linarith only [ht,h0,hsr])
  have h2 : 1-(r-t)/r ≤ t/r := by rw [sub_div, div_self hr.ne']; linarith
  have h3 := (product_loss (fun _ => (r-t)/r) k
    (fun _ _ => ⟨div_nonneg hc.le hr.le, h1, h2⟩)).2.2
  simpa only [Finset.prod_const, Finset.card_range] using h3


/-- Ties are settled by the order in which the candidates are considered. -/
theorem measurable_nearest {S : Finset (Cube k)} (hs : S.Nonempty) :
    ∃ H : Cube k → Cube k, Measurable H ∧ (∀ x, H x ∈ S) ∧
      (∀ x, ∀ p ∈ S, dist x (H x) ≤ dist x p) := by
  classical
  induction hs using Finset.Nonempty.cons_induction with
  | singleton p => exact ⟨fun _ => p, measurable_const, by simp, by simp⟩
  | cons p S hp hs ih =>
    obtain ⟨G, hg, hmem, hmin⟩ := ih
    refine ⟨fun z => if dist z p ≤ dist z (G z) then p else G z, ?_, ?_, ?_⟩
    · exact Measurable.ite (measurableSet_le (measurable_id.dist measurable_const)
        (measurable_id.dist hg)) measurable_const hg
    · intro x
      dsimp only
      split
      · exact Finset.mem_cons.mpr (Or.inl rfl)
      · exact Finset.mem_cons.mpr (Or.inr (hmem x))
    · intro x q hq
      dsimp only
      rcases Finset.mem_cons.mp hq with rfl | hq
      · split
        · exact le_rfl
        · exact le_of_not_ge ‹_›
      · split
        · exact le_trans ‹_› (hmin x q hq)
        · exact hmin x q hq

/-- Integrability on any compact ball follows from measurable finite range. -/
private theorem integrable_finite {G : Cube k → Cube k} {S : Finset (Cube k)}
    (hG : Measurable G) (hr : ∀ z, G z ∈ S) (u : Cube k → ℝ)
    (hu : Measurable u) (x : Cube k) (r : ℝ) :
    IntegrableOn (fun z => u (G z)) (closedBall x r) := by
  obtain ⟨p, _, hp⟩ := S.exists_max_image (fun z => |u z|) ⟨G 0, hr _⟩
  have hc : IntegrableOn (fun _ => |u p|) (closedBall x r) :=
    integrableOn_const measure_closedBall_lt_top.ne
  exact Integrable.mono' hc (hu.comp hG).aestronglyMeasurable
    (Filter.Eventually.of_forall fun z => by rw [Real.norm_eq_abs]; exact hp _ (hr z))


private theorem cont_sample (x : Cube k) (r : ℝ) :
    Continuous (fun u : Cube k => x + r • u) :=
  by fun_prop

private theorem integrable_cont {f : Cube k → ℝ} (hf : Continuous f) (x : Cube k) (r : ℝ) :
    IntegrableOn f (closedBall x r) :=
  ContinuousOn.integrableOn_compact (isCompact_closedBall x r) hf.continuousOn

private theorem cont_real {f : Cube k → ℝ} {K : ℝ}
    (hk : 0 ≤ K) (hf : ∀ x y, |f x - f y| ≤ K * dist x y) : Continuous f :=
  (LipschitzWith.of_dist_le_mul (K := ⟨K, hk⟩) (f := f) (fun x y => by
    rw [Real.dist_eq]
    exact hf x y)).continuous

theorem avg_common {x y : Cube k} {a D E K : ℝ} (ha : 0 ≤ a)
    (hde : |D - E| ≤ dist x y) (hK : 0 ≤ K)
    {f : Cube k → ℝ} (hf : ∀ x y, |f x - f y| ≤ K * dist x y) :
    |avg x (a*D) f - avg y (a*E) f| ≤ K*(1+a)*dist x y := by
  have hc := cont_real hK hf
  have ix := integrable_cont (hc.comp (cont_sample x (a*D))) 0 1
  have iy := integrable_cont (hc.comp (cont_sample y (a*E))) 0 1
  simp only [Function.comp_def] at ix iy
  unfold avg
  rw [← sub_div, ← integral_sub ix iy, abs_div, abs_of_pos (vol_pos _ (by norm_num)),
    div_le_iff₀ (vol_pos _ (by norm_num)), ← Real.norm_eq_abs]
  apply norm_setIntegral_le_of_norm_le_const measure_closedBall_lt_top
  intro u hu
  rw [mem_closedBall, dist_zero_right] at hu
  have h := same_vector ha x y u (fun i => by
    rw [← Real.norm_eq_abs]
    exact (pi_norm_le_iff_of_nonneg zero_le_one).mp hu i) hde
  rw [Real.norm_eq_abs, mul_assoc K]
  exact (hf _ _).trans (mul_le_mul_of_nonneg_left h hK)


private theorem avg_split {x : Cube k} {r : ℝ} {g f : Cube k → ℝ}
    (hr : 0 ≤ r) (ig : IntegrableOn g (closedBall x r))
    (if' : IntegrableOn f (closedBall x r)) :
    avg x r g = avg x r f + avg x r (g-f) := by
  rcases hr.eq_or_lt with rfl | hr
  · simp only [avg_zero, Pi.sub_apply]; ring
  rw [avg_pos x hr, avg_pos x hr, avg_pos x hr]
  simp only [Pi.sub_apply, integral_sub ig if']
  ring

/-- Change of smoothed observable when x is the farther of two centers
from the terminals. On each ball the remainder is bounded by the same
constant, so the comparison is uniform even as the radii tend to zero. -/
theorem smooth_ordered {x y : Cube k} {η a b K : ℝ}
    {D g f : Cube k → ℝ} (h0 : 0 < η) (hη : η ≤ 1) (hk : 0 < k)
    (ha : a = η/8) (hb : b = η^2/(128*k)) (hK : K = 1/(1-a))
    (hD : ∀ z, 0 ≤ D z) (hd : ∀ z w, |D z - D w| ≤ dist z w) (hxy : D y ≤ D x)
    (hf : ∀ z w, |f z - f w| ≤ K*dist z w)
    (ig : ∀ z r, IntegrableOn g (closedBall z r))
    (hg : ∀ z, |g z - f z| ≤ K*b*D z) :
    |avg x (a*D x) g - avg y (a*D y) g| ≤ (1+η)*dist x y := by
  have ha' : 0 < a := by rw [ha]; positivity
  have hb' : 0 ≤ b := by rw [hb]; positivity
  have hK' : 0 ≤ K := by rw [hK]; exact div_nonneg zero_le_one (by linarith only [hη,ha])
  have hr := mul_nonneg ha'.le (hD x)
  have hs := mul_nonneg ha'.le (hD y)
  have isf := integrable_cont (cont_real hK' hf)
  rw [avg_split hr (ig _ _) (isf _ _), avg_split hs (ig _ _) (isf _ _),
    add_sub_add_comm]
  have common := avg_common ha'.le (hd x y) hK' hf
  have localBound (z : Cube k) (hz : D z ≤ D x) :
      ∀ w ∈ closedBall z (a*D z), |(g-f) w| ≤ K*b*(1+a)*D x := by
    intro w hw
    have hd' := (abs_le.mp (hd w z)).2
    rw [mem_closedBall] at hw
    have h : D w ≤ (1+a)*D x := by
      linarith only [hd', hw, hz, mul_le_mul_of_nonneg_left hz ha'.le]
    exact (hg w).trans (by rw [mul_assoc (K*b)]; exact mul_le_mul_of_nonneg_left h (by positivity))
  rcases (hD x).eq_or_lt with hx | hx
  · have t := avg_le x hr _ (localBound x le_rfl)
    have u := avg_le y hs _ (localBound y hxy)
    simp only [← hx, mul_zero, abs_nonpos_iff] at t
    rw [← hx, mul_zero, abs_nonpos_iff] at u
    simp only [← hx, mul_zero] at common ⊢
    rw [t, u, sub_zero, add_zero]
    have h : K*(1+a) ≤ 1+η := by
      rw [hK, one_div, inv_mul_eq_div, div_le_iff₀ (by linarith only [hη,ha])]
      nlinarith only [ha, h0, hη, mul_le_mul_of_nonneg_left hη h0.le]
    exact common.trans (mul_le_mul_of_nonneg_right h dist_nonneg)
  have ht : dist x y + a*D x - a*D y ≤ (1+a)*dist x y := by
    linarith only [mul_le_mul_of_nonneg_left (abs_le.mp (hd x y)).2 ha'.le]
  have variation := avg_variation hk (mul_pos ha' hx) hs (mul_le_mul_of_nonneg_left hxy ha'.le)
    ht (by positivity) ((ig _ _).sub (isf _ _)) ((ig _ _).sub (isf _ _))
    (localBound x le_rfl) (localBound y hxy)
  exact transport_error h0 hη hk hx dist_nonneg ha hb hK le_rfl common
    (variation.trans_eq (by ring))

/-- McShane extension for a finite support. -/
theorem extend_real {S : Finset (Cube k)} (hs : S.Nonempty)
    (u : S → ℝ) (hu : ∀ p q, |u p - u q| ≤ dist p.val q.val) :
    ∃ v : Cube k → ℝ, (∀ p : S, v p.val = u p) ∧ (∀ x y, |v x - v y| ≤ dist x y) := by
  classical
  let _ : Nonempty S := ⟨⟨hs.choose, hs.choose_spec⟩⟩
  let v (x : Cube k) := Finset.univ.inf' Finset.univ_nonempty
    (fun p : S => u p + dist x p.val)
  have upper (x : Cube k) (p : S) : v x ≤ u p + dist x p.val :=
    Finset.inf'_le (fun q : S => u q + dist x q.val) (Finset.mem_univ p)
  have h (x y : Cube k) : v x - dist x y ≤ v y := by
    apply Finset.le_inf'
    intro p _
    linarith only [upper x p, dist_triangle x y p.val]
  refine ⟨v, ?_, ?_⟩
  · intro p
    apply le_antisymm
    · simpa only [dist_self, add_zero] using upper p.val p
    apply Finset.le_inf'
    intro q _
    linarith only [(abs_le.mp (hu p q)).2]
  · intro x y
    have h' := h y x
    rw [dist_comm y x] at h'
    exact abs_le.mpr ⟨by linarith only [h'], by linarith only [h x y]⟩


noncomputable def point (p z : Cube k) : ℝ := by
  classical
  exact if z = p then 1 else 0

theorem measurable_point (p : Cube k) : Measurable (point p) :=
  Measurable.ite (measurableSet_singleton p) measurable_const measurable_const

/-- The probability assigned to p by sampling from the cube and applying G. -/
noncomputable def law (G : Cube k → Cube k) (x : Cube k) (r : ℝ) (p : Cube k) : ℝ :=
  avg x r (fun z => point p (G z))

theorem law_nonneg (G : Cube k → Cube k) (x : Cube k) (r : ℝ) (p : Cube k) :
    0 ≤ law G x r p := by
  apply div_nonneg _ measureReal_nonneg
  apply setIntegral_nonneg measurableSet_closedBall
  intro u _
  simp only [point]
  split <;> norm_num

theorem law_expectation {G : Cube k → Cube k} {S : Finset (Cube k)}
    (hG : Measurable G) (hr : ∀ z, G z ∈ S) (x : Cube k) (r : ℝ) (v : Cube k → ℝ) :
    ∑ p : S, law G x r p.val * v p.val = avg x r (fun z => v (G z)) := by
  classical
  let H (u : Cube k) := G (x + r • u)
  let w (p : S) (u : Cube k) := point p.val (H u) * v p.val
  have hi : ∀ p ∈ (Finset.univ : Finset S),
      IntegrableOn (w p) (closedBall (0 : Cube k) 1) := by
    intro p _
    exact (integrable_finite (hG.comp (cont_sample x r).measurable)
      (fun u => hr (x+r • u)) (point p.val) (measurable_point _) 0 1).mul_const _
  have hw (u : Cube k) : ∑ p : S, w p u = v (H u) := by
    let p : S := ⟨H u, hr _⟩
    rw [Finset.sum_eq_single_of_mem p (Finset.mem_univ p)]
    · simp [w, p, point]
    · intro q _ hq
      have h : H u ≠ q.val := fun he => hq (Subtype.ext he.symm)
      simp [w, point, h]
  change _ = (∫ u in closedBall (0 : Cube k) 1, v (H u)) /
    volume.real (closedBall (0 : Cube k) 1)
  simp_rw [← hw]
  rw [integral_finsetSum Finset.univ hi, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro p _
  unfold law avg w H
  rw [integral_mul_const, div_mul_eq_mul_div]


theorem law_mass {G : Cube k → Cube k} {S : Finset (Cube k)}
    (hG : Measurable G) (hr : ∀ z, G z ∈ S) (x : Cube k) (r : ℝ) :
    ∑ p : S, law G x r p.val = 1 := by
  have h := law_expectation hG hr x r (fun _ => 1)
  simp only [mul_one] at h
  rw [h]
  simp only [avg, setIntegral_const, smul_eq_mul, mul_one]
  exact div_self (vol_pos _ (by norm_num)).ne'

/-- The geometric construction can use arbitrary witnesses Q. We make a
measurable choice by rounding F(z) to a nearest point in S. This can only
improve its distance from F(z), since F(Q(z)) is also in S. -/
theorem measurable_rounding {P S : Finset (Cube k)} {F Q : Cube k → Cube k} {K b : ℝ}
    (hK : 0 ≤ K) (hSup : S.Nonempty) (hS : ∀ z, F (Q z) ∈ S)
    (hfix : ∀ p ∈ P, F (Q p) = p)
    (hround : ∀ z, ∀ p ∈ P, dist (Q z) z ≤ b * dist z p)
    (hLip : ∀ z w, dist (F z) (F w) ≤ K * dist z w) :
    ∃ G : Cube k → Cube k, Measurable G ∧ (∀ z, G z ∈ S) ∧ (∀ p ∈ P, G p = p) ∧
      ∀ z, ∀ p ∈ P, dist (G z) (F z) ≤ K*b*dist z p := by
  obtain ⟨H, hm, hr, hn⟩ := measurable_nearest hSup
  have hc : Continuous F :=
    (LipschitzWith.of_dist_le_mul (K := ⟨K, hK⟩) (f := F) hLip).continuous
  have near (z : Cube k) : dist (H (F z)) (F z) ≤ K * dist (Q z) z := by
    rw [dist_comm, dist_comm (Q z)]
    exact (hn _ _ (hS z)).trans (hLip _ _)
  refine ⟨H ∘ F, hm.comp hc.measurable, fun z => hr _, ?_, ?_⟩
  · intro p hp
    have hx : Q p = p := by
      apply dist_le_zero.mp
      simpa only [dist_self, mul_zero] using hround p p hp
    have hf := hfix p hp
    rw [hx] at hf
    apply dist_le_zero.mp
    simpa only [Function.comp_apply, hx, hf, dist_self, mul_zero] using near p
  · intro z p hp
    rw [mul_assoc]
    exact (near z).trans (mul_le_mul_of_nonneg_left (hround z p hp) hK)


/-- The smoothing step gives probability weights on S. The estimate
is in scalar test form so finite Kantorovich--Rubinstein duality can
be applied without any infinite-dimensional duality assumption. -/
theorem smooth {η : ℝ} {P S : Finset (Cube k)} {F Q : Cube k → Cube k}
    (h0 : 0 < η) (hη : η ≤ 1) (hk : 0 < k)
    (hp : P.Nonempty) (hPS : P ⊆ S)
    (hS : ∀ z, F (Q z) ∈ S)
    (hfix : ∀ p ∈ P, F (Q p) = p)
    (hround : ∀ z, ∀ p ∈ P, dist (Q z) z ≤ η^2/(128*k) * dist z p)
    (hLip : ∀ z w, dist (F z) (F w) ≤ dist z w / (1 - η/8)) :
    ∃ μ : Cube k → S → ℝ, (∀ x, ∑ s, μ x s = 1) ∧ (∀ x s, 0 ≤ μ x s) ∧
      (∀ p ∈ P, ∀ s : S, s.val ≠ p → μ p s = 0) ∧
      (∀ x y, ∀ f : S → ℝ, (∀ i j, |f i - f j| ≤ dist i.val j.val) →
        (∑ i, μ y i * f i) ≤ (∑ i, μ x i * f i) + (1+η)*dist x y) := by

  classical
  let a := η/8
  let b := η^2/(128*(k:ℝ))
  let K := 1/(1-a)
  have hk' : 0 ≤ K := div_nonneg zero_le_one (by unfold a; linarith only [hη])
  have hf (z w : Cube k) : dist (F z) (F w) ≤ K * dist z w := by
    unfold K a
    rw [one_div, inv_mul_eq_div]
    exact hLip _ _
  have hs : S.Nonempty := hp.mono hPS
  obtain ⟨G,hG,hr,hpG,hnear⟩ :=
    measurable_rounding hk' hs hS hfix hround hf
  obtain ⟨J,_,hJ,hmin⟩ := measurable_nearest hp
  let D (x : Cube k) := dist x (J x)
  have hd (x y : Cube k) : |D x - D y| ≤ dist x y :=
    distance_change (P := (P : Set (Cube k))) (hJ x) (hJ y) (hmin x) (hmin y)
  refine ⟨fun x s => law G x (a*D x) s.val, fun x => law_mass hG hr x _,
    fun x s => law_nonneg G x _ s.val, ?_, ?_⟩
  · intro p hpm s hsp
    have ht : D p = 0 :=
      le_antisymm (by simpa only [dist_self] using hmin p p hpm) dist_nonneg
    simp only [law, ht, mul_zero, avg_zero, hpG p hpm, point, ite_eq_right (Ne.symm hsp)]
  · intro x y u hu
    obtain ⟨v, hv, hvLip⟩ := extend_real hs u hu
    have he (z : Cube k) :
        (∑ i : S, law G z (a*D z) i.val * u i) = avg z (a*D z) (fun t => v (G t)) := by
      rw [← law_expectation hG hr]
      simp only [hv]
    rw [he, he]
    have hvc := cont_real zero_le_one (f := v) (by simpa only [one_mul] using hvLip)
    have hfv (z w : Cube k) : |v (F z) - v (F w)| ≤ K * dist z w :=
      (hvLip _ _).trans (hf z w)
    have hgv (z : Cube k) : |v (G z) - v (F z)| ≤ K*b*D z :=
      (hvLip _ _).trans (hnear z _ (hJ z))
    have hh (z w : Cube k) (hz : D w ≤ D z) :
        |avg z (a*D z) (fun t => v (G t)) - avg w (a*D w) (fun t => v (G t))| ≤
          (1+η)*dist z w :=
      smooth_ordered (f := fun t => v (F t)) (b := b) h0 hη hk rfl rfl rfl
        (fun _ => dist_nonneg) hd hz hfv (integrable_finite hG hr v hvc.measurable) hgv
    rcases le_total (D y) (D x) with h | h
    · linarith only [(abs_le.mp (hh x y h)).1]
    · have h' := (abs_le.mp (hh y x h)).2
      rw [dist_comm y x] at h'
      linarith only [h']


#print axioms avg_pos
#print axioms avg_variation
#print axioms measurable_nearest
#print axioms avg_common
#print axioms smooth_ordered
#print axioms extend_real
#print axioms law_nonneg
#print axioms law_expectation
#print axioms law_mass
#print axioms measurable_rounding
#print axioms smooth

end FlowSmooth
