import Bic.Approximate

/-! # Approximate midpoint convexity controls the error over every chord -/
noncomputable section
open Set
namespace Bic.Rank
variable {X : Type*} [PseudoMetricSpace X] {a : ℝ → X} {L e : ℝ}

/-- A bounded function with a midpoint defect and zero endpoint values. -/
lemma midpoint_cap (F : ℝ → ℝ) {s t : ℝ} (hst : s ≤ t) (he : 0 ≤ e)
    (hb : BddAbove (F '' Icc s t)) (hs : F s = 0) (ht : F t = 0)
    (hm : ∀ u r, s ≤ u-r → u+r ≤ t → 0 < r →
      2*F u ≤ F (u-r)+F (u+r)+2*e) {u : ℝ} (hu : u ∈ Icc s t) :
    F u ≤ 2*e := by
  let M := sSup (F '' Icc s t)
  have h (v : ℝ) (hv : v ∈ Icc s t) : F v ≤ M :=
    le_csSup hb (mem_image_of_mem F hv)
  have hp : 0 ≤ M := hs ▸ h s ⟨le_rfl,hst⟩
  suffices M ≤ (M+2*e)/2 by linarith only [this,h u hu]
  apply csSup_le ((nonempty_Icc.mpr hst).image F)
  rintro _ ⟨v,⟨hl,hr⟩,rfl⟩
  rcases hl.eq_or_lt with rfl|hl
  · linarith
  rcases hr.eq_or_lt with rfl|hr
  · linarith
  rcases le_total (v-s) (t-v) with hv|hv
  · have hi := hm v (v-s) (by linarith) (by linarith) (by linarith)
    rw [show v-(v-s) = s by ring] at hi
    linarith only [hi,hs,h (v+(v-s)) ⟨by linarith,by linarith⟩]
  · have hi := hm v (t-v) (by linarith) (by linarith) (by linarith)
    rw [show v+(t-v) = t by ring] at hi
    linarith only [hi,ht,h (v-(t-v)) ⟨by linarith,by linarith⟩]

/-- The barycentric form avoids division by the sum of two unequal shifts. -/
theorem RoughTest.chord_bound (ha : RoughTest a L e) (z : X)
    {s t u : ℝ} (hs : 0 ≤ s) (ht : t ≤ L) (h₁ : s < u) (h₂ : u < t) :
    (t-s)*dist (a u) z ≤ (t-u)*dist (a s) z+(u-s)*dist (a t) z+(t-s)*(2*e) := by
  let F v := (t-s)*dist (a v) z-(t-v)*dist (a s) z-(v-s)*dist (a t) z
  have hst := h₁.trans h₂
  have he : 0 ≤ e := by simpa using ha.speed s ⟨hs,by linarith⟩ s ⟨hs,by linarith⟩
  have hb : BddAbove (F '' Icc s t) := by
    refine ⟨(t-s)*(t-s+e+dist (a s) z),?_⟩
    rintro _ ⟨v,⟨hl,hr⟩,rfl⟩
    have hv := ha.speed v ⟨by linarith,by linarith⟩ s ⟨hs,by linarith⟩
    rw [abs_of_nonneg (sub_nonneg.mpr hl)] at hv
    have hw : dist (a v) z ≤ t-s+e+dist (a s) z := by
      linarith only [dist_triangle (a v) (a s) z,hr,hv]
    unfold F
    exact (sub_le_self _ (mul_nonneg (sub_nonneg.mpr hl) dist_nonneg)).trans
      ((sub_le_self _ (mul_nonneg (sub_nonneg.mpr hr) dist_nonneg)).trans
      (mul_le_mul_of_nonneg_left hw (sub_nonneg.mpr hst.le)))
  have hm : ∀ v r, s ≤ v-r → v+r ≤ t → 0 < r →
      2*F v ≤ F (v-r)+F (v+r)+2*((t-s)*e) := by
    intro v r hl hr hp
    unfold F
    linarith only [mul_le_mul_of_nonneg_left (ha.mid v r (hs.trans hl) (hr.trans ht) hp z)
      (sub_nonneg.mpr hst.le)]
  have h := midpoint_cap F hst.le (mul_nonneg (sub_nonneg.mpr hst.le) he) hb
    (by unfold F; ring) (by unfold F; ring) hm (show u ∈ Icc s t from ⟨h₁.le,h₂.le⟩)
  unfold F at h
  linarith only [h]

end Bic.Rank
