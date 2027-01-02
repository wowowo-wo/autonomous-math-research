import Bic.ArcPacking
import Bic.ProperBoundary

/-! # The endpoint discrepancy in the sector forces large equilateral sets -/
noncomputable section
namespace Bic
open Set Rank
variable {X : Type*} [MetricSpace X] {σ τ : X → X → ℝ → X}

def ExtendsBicombing.comb (h : ExtendsBicombing ∅ σ) : Comb X where
  σ := σ
  start x y := (h.geodesic x y).1
  finish x y := (h.geodesic x y).2.1
  speed x y s t hs ht := (h.geodesic x y).2.2 s hs t ht
  cone x y u v t ht := h.conical x y u v t ht
  consistent x y a b t ha hb _ ht := h.consistent x y a ha b hb t ht

namespace Sector
variable {i : Sector → X} {R : ℝ} {n : ℕ}

lemma middle (hi : Model i) (hR : 0 < R) (v : Sector) (hr : v.r = R) (hx : v.x = R/100)
    (hσ : ExtendsBicombing ∅ σ) (hτ : ExtendsBicombing ∅ τ)
    (hs : Radial i true σ) (ht : Radial i false τ) :
    excess (hσ.comb.stopped (i o) (i v)) (hτ.comb.stopped (i o) (i v)) R (R/2) = R/400 := by
  have hv : dist (i o) (i v) = R := by rw [dist_comm,hi,gauge_o,hr]
  have ht' : R/2 ≤ dist (i o) (i v) := by linarith
  simp only [excess,chord,hσ.comb.at_start _ _ le_rfl,hτ.comb.at_start _ _ le_rfl,
    hσ.comb.at_end _ _ (by linarith : dist (i o) (i v) ≤ R),
    hτ.comb.at_end _ _ (by linarith : dist (i o) (i v) ≤ R),dist_self]
  rw [hσ.comb.before _ _ (by positivity) ht',hτ.comb.before _ _ (by positivity) ht',hv,
    show R/2/R = 1/2 by field_simp]
  have hh : (1/2:ℝ) ∈ I := ⟨by norm_num,by norm_num⟩
  simp only [ExtendsBicombing.comb,hs _ _ hh,ht _ _ hh,hi _ _]
  rw [same_radius _ _ (by simp only [shrink,hh,↓reduceDIte])]
  simp only [shrink,hh,↓reduceDIte,↓reduceIte,Bool.false_eq_true,hx]
  rw [abs_of_nonpos (by linarith)]
  ring

lemma binary_at (hi : Model i) (h : Hyper X) (ht : Tight i) (hR : 0 < R)
    (hn : 1 ≤ n) (hr : 2^120*(n:ℝ)^2 ≤ R) : Binary (i o) R 1 (n+1) := by
  obtain ⟨σ,hσ,hs⟩ := hi.select ht h true
  obtain ⟨τ,hτ,hf⟩ := hi.select ht h false
  let v : Sector := ⟨R,R/100,by positivity,by linarith⟩
  let A := hσ.comb.radial (i o)
  let B := hτ.comb.radial (i o)
  have hv : dist (i o) (i v) = R := by rw [dist_comm,hi,gauge_o]
  have htst (C : Rank.Radial X (i o)) : RoughTest (C.path (i v)) R 0 := by
    simpa only [hv] using (C.test (i v)).rough
  have hball (C : Rank.Radial X (i o)) (u) (hu : u ∈ Icc 0 R) :
      dist (i o) (C.path (i v) u) ≤ R :=
    (C.position _ hu.1 (hu.2.trans_eq hv.symm)).1.trans_le hu.2
  have hg : excess (A.path (i v)) (B.path (i v)) R (R/2) = R/400 :=
    middle hi hR v rfl rfl hσ hτ hs hf
  by_contra hn'
  have hb : ¬ Binary (i o) R (16*(1/16)) (n+1) := by norm_num; exact hn'
  have he := fifth_of_packing (X := X) h hR (htst A) (htst B) (by norm_num : (0:ℝ)<1/16)
    (by norm_num) hn hR.le hb (hball A) (hball B) (u := R/2) ⟨by linarith,by linarith⟩
    (by rw [hg]; linarith)
  rw [hg] at he
  linarith only [he,mul_le_mul_of_nonneg_right hr (pow_pos hR 4).le,pow_pos hR 5]

end Sector
end Bic
