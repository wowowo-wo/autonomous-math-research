import Bic.Growth
import Bic.Approximate

/-! # One point of approximate contact yields a whole ladder of swaps -/
noncomputable section
open Set
namespace Bic.Rank

variable {X : Type*} [PseudoMetricSpace X] {L e q β δ : ℝ} {a b : ℝ → X}

/-- No continuity of the paths is required. -/
private lemma near_max {F : ℝ → ℝ} (hL : 0 < L)
    (hb : ∃ c, ∀ u ∈ Icc (0:ℝ) L, F u ≤ c) (hβ : 0 < β) :
    ∃ u ∈ Icc (0:ℝ) L, ∀ v ∈ Icc (0:ℝ) L, F v ≤ F u + β := by
  have hs : BddAbove (F '' Icc 0 L) := by
    obtain ⟨c,hc⟩ := hb
    exact ⟨c, by rintro _ ⟨v,hv,rfl⟩; exact hc v hv⟩
  have hn := (nonempty_Icc.mpr hL.le).image F
  obtain ⟨w, ⟨u,hu,rfl⟩,hw⟩ := exists_lt_of_lt_csSup hn
    (sub_lt_self (sSup (F '' Icc 0 L)) hβ)
  exact ⟨u,hu,fun v hv => (le_csSup hs (mem_image_of_mem F hv)).trans (by linarith)⟩

def cap (L q u : ℝ) := 512*q*u*(L-u)/L

private lemma cap_bounds (hL : 0 < L) (hq : 0 < q)
    {u : ℝ} (hu : u ∈ Icc 0 L) : 0 ≤ cap L q u ∧ cap L q u ≤ 128*L*q := by
  unfold cap
  constructor
  · exact div_nonneg (mul_nonneg (mul_nonneg (by positivity) hu.1)
      (sub_nonneg.mpr hu.2)) hL.le
  · rw [div_le_iff₀ hL]
    linarith only [mul_nonneg hq.le (sq_nonneg (L-2*u))]

private lemma contact_of_max (ha : RoughTest a L e) (hb : RoughTest b L e)
    (hβ : 0 < β) (he : e ≤ β) {u : ℝ}
    (hl : L*q/8 ≤ u) (hr : L*q/8 ≤ L-u)
    (hm : ∀ v ∈ Icc 0 L, excess a b L v - cap L q v ≤ excess a b L u - cap L q u + β) :
    Contact a b u L q (4*β) := by
  intro r hr' hsize
  have hu : u ∈ Icc 0 L := ⟨by linarith,by linarith⟩
  have hv : u-r ∈ Icc 0 L := ⟨by linarith,by linarith⟩
  have hw : u+r ∈ Icc 0 L := ⟨by linarith,by linarith⟩
  have h₁ := ha.speed _ hv _ hu
  have h₂ := hb.speed _ hw _ hu
  rw [show u-r-u = -r by ring, abs_neg, abs_of_pos hr'] at h₁
  rw [show u+r-u = r by ring, abs_of_pos hr'] at h₂
  refine ⟨by linarith,by linarith,?_⟩
  have hm₁ := hm _ hv
  have hm₂ := hm _ hw
  have h₃ := ha.mid u r hv.1 hw.2 hr' (b (u+r))
  have h₄ := hb.mid u r hv.1 hw.2 hr' (a (u-r))
  simp only [dist_comm _ (a (u-r))] at h₄
  have hcap : cap L q (u-r) + cap L q (u+r) =
      2*cap L q u - 2*(512*q*r^2/L) := by unfold cap; ring
  unfold excess chord at hm₁ hm₂
  linarith only [hm₁,hm₂,h₃,h₄,hcap,hβ,he]

lemma large_excess (hL : 0 < L) (hq : 0 < q) (ha : RoughTest a L e) (hb : RoughTest b L e)
    (hβ : 0 < β) (he : e ≤ β) (hβ' : β ≤ L*q) {t : ℝ} (ht : t ∈ Icc 0 L)
    (h : 256*L*q < excess a b L t) :
    ∃ u : ℝ, L*q ≤ dist (a u) (b u) ∧ Contact a b u L q (4*β) := by
  obtain ⟨u,hu,hm⟩ := near_max (F := fun v => excess a b L v - cap L q v) hL
    ⟨4*L+4*e, fun v hv => by
      linarith only [(rough_tent hL ha hb v hv).1,hv.2,(cap_bounds hL hq hv).1]⟩ hβ
  have hhu : 100*L*q ≤ excess a b L u := by
    linarith only [h,hm t ht,(cap_bounds hL hq ht).2,(cap_bounds hL hq hu).1,hβ',hβ]
  have htent := rough_tent hL ha hb u hu
  refine ⟨u,?_,contact_of_max ha hb hβ he ?_ ?_ hm⟩
  · unfold excess at hhu
    linarith only [hhu,chord_nn a b hL hu,hβ,hβ']
  · linarith only [htent.1,hhu,hβ,hβ',he]
  · linarith only [htent.2,hhu,hβ,hβ',he]

/-- Full length estimate with arbitrary finite rank and additive error. -/
theorem global_bound {n : ℕ} (h : JL X (n+1) δ) (hd : 0 ≤ δ)
    (hL : 0 < L) (ha : RoughTest a L e) (hb : RoughTest b L e)
    (hq : 0 < q) (hq' : q ≤ 1/4) (he : 8*(δ+e) ≤ L*q^exponent n)
    (t : ℝ) (ht : t ∈ Icc 0 L) : excess a b L t ≤ 256*L*q := by
  by_contra! hbad
  have h₀ : (0:ℝ) ∈ Icc 0 L := ⟨le_rfl,hL.le⟩
  have hε : 0 ≤ e := by simpa using ha.speed 0 h₀ 0 h₀
  have hs := mul_pos hL (pow_pos hq (exponent n))
  have hs' : L*q^exponent n ≤ L*q := by
    apply mul_le_mul_of_nonneg_left _ hL.le
    simpa only [pow_one] using
      pow_le_pow_of_le_one hq.le (by linarith : q ≤ 1) (exponent_pos n)
  obtain ⟨u,hu,hc⟩ := large_excess (β := L*q^exponent n/8) hL hq ha hb
    (by linarith) (by linarith) (by linarith) ht hbad
  exact (hc.block (m := n) hL hq hq' hu (by linarith)).impossible h hd (by linarith)

end Bic.Rank
