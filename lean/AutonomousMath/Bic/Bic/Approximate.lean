import Bic.Tracking

/-! # Separate approximate midpoint inequalities on two parameter intervals -/
noncomputable section
open Set
namespace Bic.Rank

variable {X : Type*} [PseudoMetricSpace X] {L e : ℝ} {a b : ℝ → X}

structure RoughTest (a : ℝ → X) (L e : ℝ) : Prop where
  speed : ∀ s ∈ Icc (0:ℝ) L, ∀ t ∈ Icc (0:ℝ) L, dist (a s) (a t) ≤ |s-t| + e
  mid : ∀ u r : ℝ, 0 ≤ u-r → u+r ≤ L → 0 < r →
    ∀ z, 2 * dist (a u) z ≤ dist (a (u-r)) z + dist (a (u+r)) z + 2*e

lemma TestPath.rough (h : TestPath a L) : RoughTest a L 0 where
  speed s hs t ht := by simpa using h.speed s hs t ht
  mid u r hu hv hr z := by simpa using h.mid u r hu hv hr z

lemma RoughTest.restrict (h : RoughTest a L e) {l : ℝ} (hl : l ≤ L) :
    RoughTest a l e where
  speed s hs t ht := h.speed s ⟨hs.1,hs.2.trans hl⟩ t ⟨ht.1,ht.2.trans hl⟩
  mid u r hu hv hr := h.mid u r hu (hv.trans hl) hr

lemma RoughTest.reverse (h : RoughTest a L e) :
    RoughTest (fun t => a (L-t)) L e where
  speed s hs t ht := by
    have hg := h.speed (L-s) ⟨sub_nonneg.mpr hs.2,sub_le_self _ hs.1⟩ (L-t)
      ⟨sub_nonneg.mpr ht.2,sub_le_self _ ht.1⟩
    rwa [show L-s-(L-t) = -(s-t) by ring, abs_neg] at hg
  mid u r hu hv hr z := by
    have hg := h.mid (L-u) r (by linarith) (by linarith) hr z
    rw [show L-u-r = L-(u+r) by ring, show L-u+r = L-(u-r) by ring, add_comm
      (dist _ _) (dist _ _)] at hg
    exact hg

lemma rough_joint (ha : RoughTest a L e) (hb : RoughTest b L e)
    {s t : ℝ} (hs : s ∈ Icc 0 L) (ht : t ∈ Icc 0 L) :
    dist (a s) (b s) ≤ dist (a t) (b t) + 2*|s-t| + 2*e := by
  have h := hb.speed s hs t ht
  rw [dist_comm] at h
  linarith only [dist_triangle4 (a s) (a t) (b t) (b s), ha.speed s hs t ht, h]

def excess (a b : ℝ → X) (L u : ℝ) :=
  dist (a u) (b u) - chord (fun t => dist (a t) (b t)) L u

lemma rough_tent (hL : 0 < L) (ha : RoughTest a L e) (hb : RoughTest b L e)
    (u : ℝ) (hu : u ∈ Icc 0 L) :
    excess a b L u ≤ 4*u+4*e ∧ excess a b L u ≤ 4*(L-u)+4*e := by
  have h₀ : (0:ℝ) ∈ Icc 0 L := ⟨le_rfl, hL.le⟩
  have h₁ : L ∈ Icc (0:ℝ) L := ⟨hL.le, le_rfl⟩
  have h := rough_joint ha hb h₀ h₁
  have h' := rough_joint ha hb h₁ h₀
  have f := rough_joint ha hb hu h₀
  have g := rough_joint ha hb hu h₁
  rw [zero_sub, abs_neg, abs_of_pos hL] at h
  rw [sub_zero, abs_of_pos hL] at h'
  rw [sub_zero, abs_of_nonneg hu.1] at f
  rw [abs_of_nonpos (sub_nonpos.mpr hu.2)] at g
  have he : 0 ≤ e := by simpa using ha.speed 0 h₀ 0 h₀
  unfold excess chord
  set c := (dist (a L) (b L) - dist (a 0) (b 0))/L
  have hc : -2*u - 2*e ≤ u*c := by
    unfold c
    rw [← mul_div_assoc, le_div_iff₀ hL]
    linarith only [mul_le_mul_of_nonneg_left h hu.1, mul_le_mul_of_nonneg_left hu.2 he]
  have hc' : (L-u)*c ≤ 2*(L-u)+2*e := by
    unfold c
    rw [← mul_div_assoc, div_le_iff₀ hL]
    linarith only [mul_le_mul_of_nonneg_left h' (sub_nonneg.mpr hu.2),
      mul_nonneg hu.1 he]
  have hh : c*L = dist (a L) (b L) - dist (a 0) (b 0) := div_mul_cancel₀ _ hL.ne'
  constructor
  · linarith only [hc,f]
  · linarith only [hc',g,hh]

end Bic.Rank
