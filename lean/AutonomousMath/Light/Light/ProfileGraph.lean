import Light.ProfileHeight
import Light.ProfileLength
import Light.ProfileCover
import Light.SharpExample

namespace Light.Sharp
open Set MeasureTheory Metric Real
open scoped ENNReal

def CoverProfile (X : Type*) [MetricSpace X] : Prop :=
  ∀ p : X, ∀ R r : ℝ, 0 < r → r ≤ R →
    ∃ n : ℕ, (n:ℝ) ≤ 1088 * (R/r) * (1 + log (R/r)) ∧
      ∃ f : Fin n → X, ∀ z : X, dist p z < R → ∃ i, dist z (f i) < r

theorem profile_scale {R r : ℝ} (hr : 0 < r) (hR : r ≤ R) :
    1 ≤ 1088 * (R/r) * (1 + log (R/r)) ∧
    (20+2*log (R/(r/8))) * (4*R)/(r/8) ≤ 1088 * (R/r) * (1 + log (R/r)) := by
  have ht := (one_le_div hr).mpr hR
  have hl := log_nonneg ht
  have he : R/(r/8) = 8*(R/r) := by ring
  constructor
  · exact one_le_mul_of_one_le_of_one_le (by linarith) (by linarith)
  rw [he,log_mul (by norm_num) (by linarith)]
  have ha := log_le_sub_one_of_pos (show (0:ℝ)<8 by norm_num)
  have he' (a : ℝ) : a*(4*R)/(r/8) = 32*(R/r)*a := by ring
  rw [he']
  linarith [mul_le_mul_of_nonneg_left ha (show 0 ≤ R/r by linarith),
    mul_nonneg (show 0 ≤ R/r by linarith) hl]

theorem graph_profile (m : ℕ) (a : ℝ) :
    letI := netMetric (tree_linked m a)
    CoverProfile (Net (tree m a)) := by
  let _ := netMetric (tree_linked m a)
  let _ := borel (Net (tree m a))
  let _ : BorelSpace (Net (tree m a)) := ⟨rfl⟩
  intro p R r hr hR
  let s := r/8
  have hs : 0 < s := by unfold s; positivity
  have he : r = 8*s := by unfold s; ring
  obtain ⟨h1,h2⟩ := profile_scale hr hR
  by_cases hd : ∀ x : Net (tree m a), ∃ y, s ≤ dist x y
  · by_cases hn : 2*s ≤ 2^m
    · obtain ⟨F,hf,hf'⟩ := realize (tree_linked m a) ⟨p.val,p.mem⟩
      have g := (geodesic_net (tree_linked m a) hf hf' (tree_compact m a)).interpolates
      let W := Icc (p.val.1-2*R) (p.val.1+2*R)
      let U := F '' (tree m a ∩ crop W s R p.val.2)
      let S := {x : Net (tree m a) | dist p x ≤ R+4*s ∧ 2*s ≤ x.val.2}
      have hu (x : Net (tree m a)) (hx : x ∈ S) : ball x s ⊆ U := by
        intro y hy
        refine ⟨y.val,⟨y.mem,?_⟩,hf y⟩
        have hxy := (cost_lb (tree_linked m a) y x).trans (mem_ball.mp hy).le
        have hpy : dist y.val p.val ≤ 2*R := by
          apply le_trans (cost_lb (tree_linked m a) y p)
          change dist y p ≤ 2*R
          linarith [dist_triangle_right y p x,hx.1,mem_ball.mp hy]
        rw [Prod.dist_eq,max_le_iff,Real.dist_eq,Real.dist_eq,abs_le,abs_le] at hpy hxy
        change y.val.1 ∈ Icc (p.val.1-2*R) (p.val.1+2*R) ∧ s ≤ y.val.2 ∧
          y.val.2 ≤ p.val.2+2*R ∧ p.val.2-2*R ≤ y.val.2
        exact ⟨⟨by linarith,by linarith⟩,by linarith [hx.2],by linarith,by linarith⟩
      let B := (20+2*log (R/s)) * (4*R)/s
      have hr' : s ≤ R := by linarith
      have hp := log_nonneg ((one_le_div hs).mpr hr')
      have hR' := hr.trans_le hR
      have hb : 0 ≤ B := by unfold B; positivity
      have hm : Measure.hausdorffMeasure 1 U ≤ ENNReal.ofReal (B*s) := by
        apply le_trans (cropped_length m a hf' (W := W) measurableSet_Icc s R p.val.2)
        apply le_trans (mul_le_mul_right (measure_mono inter_subset_right) _)
        unfold W B
        rw [Real.volume_Icc,show p.val.1+2*R-(p.val.1-2*R)=4*R by ring,div_mul_cancel₀ _ hs.ne',
          ENNReal.ofReal_mul (by positivity : 0 ≤ 20+2*log (R/s))]
        apply mul_le_mul_left
        have h := ENNReal.ofReal_le_ofReal (level_count m (h := p.val.2) hs hr')
        rwa [ENNReal.ofReal_add (by positivity) (by norm_num),ENNReal.ofReal_natCast,
          ENNReal.ofReal_one] at h
      obtain ⟨n,hb',f,hf''⟩ := pack_cover g S U hs hb hu hd hm
      refine ⟨n,hb'.trans h2,f,?_⟩
      intro z hz
      obtain ⟨v,hv,u,hu',hu''⟩ := high_point m a hs hn _ z.mem
      let w : Net (tree m a) := ⟨v,hu'.mem.2⟩
      have hw : dist z w ≤ 4*s := (cost_le (u := z) (v := w) hu').trans hu''
      obtain ⟨i,hi⟩ := hf'' w ⟨by linarith [dist_triangle p z w],hv⟩
      exact ⟨i,by linarith [dist_triangle z w (f i)]⟩
    obtain ⟨_,h,_⟩ := route_short m a _ p.mem
    let o : Net (tree m a) := ⟨(a,2^m),h.mem.1⟩
    refine ⟨1,by simpa using h1,fun _ => o,fun z _ => ?_⟩
    obtain ⟨u,hu,hu'⟩ := route_short m a _ z.mem
    exact ⟨0,(cost_le (u := z) (v := o) hu.symm).trans_lt (by linarith)⟩
  push Not at hd
  obtain ⟨x,hx⟩ := hd
  refine ⟨1,by simpa using h1,fun _ => x,fun z _ => ⟨0,?_⟩⟩
  change dist z x < r
  rw [dist_comm]
  linarith [hx z]
end Light.Sharp
