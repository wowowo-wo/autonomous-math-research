import Bic.Touch

/-! # A near contact at each admissible slope and offset -/
noncomputable section
open Set
namespace Bic.Rank

variable {X : Type*} [PseudoMetricSpace X] {a b : ℝ → X} {L D ε ρ κ e : ℝ}

structure Trial (a b : ℝ → X) (L D ε ρ κ e : ℝ) : Prop extends Regime L D ε ρ κ where
  smallErr : e ≤ ε
  left : RoughTest a L e
  right : RoughTest b L e
  high : ∃ u ∈ Icc 0 L, D ≤ excess a b L u

lemma Trial.find (H : Trial a b L D ε ρ κ e) {p d : ℝ} (hp : 0 ≤ p)
    (hp' : p*L ≤ D/32) (hd : 0 ≤ d) (hd' : d ≤ D/64) :
    ∃ w, Touch a b L D ε κ p d w := by
  have hD := H.pos
  have hL := H.len
  have hκ := H.curv
  have he := H.smallErr
  have h₀ := H.toRegime.mesh_small
  have h₁ := H.toRegime.eps_small
  have hc (v : ℝ) (hv : v ∈ Icc 0 L) : 0 ≤ κ*v*(L-v)+p*v :=
    add_nonneg (mul_nonneg (mul_nonneg hκ.le hv.1) (sub_nonneg.mpr hv.2)) (mul_nonneg hp hv.1)
  obtain ⟨u,hu,hu'⟩ := H.high
  have ht := rough_tent hL H.left H.right u hu
  have hz : u ∈ zone L d := ⟨by linarith,by linarith⟩
  have hb : BddAbove (score a b L κ p d '' zone L d) := by
    refine ⟨4*L+4*e+2*d+2*e,?_⟩
    rintro _ ⟨v,hv,rfl⟩
    have hvl : v ∈ Icc 0 L := ⟨hd.trans hv.1,hv.2.trans (sub_le_self _ hd)⟩
    have hs := shift_error H.left H.right v hd le_rfl hv (by simpa [zone] using hvl)
    rw [sub_zero,sub_zero,abs_of_nonneg hd,add_zero] at hs
    have hv' := (rough_tent hL H.left H.right v hvl).1
    unfold excess at hv'
    unfold score support
    linarith only [hs,hv',hvl.2,hc v hvl]
  have hn := (show (zone L d).Nonempty from ⟨u,hz⟩).image (score a b L κ p d)
  obtain ⟨_,⟨w,hw,rfl⟩,hw'⟩ := exists_lt_of_lt_csSup hn
    (sub_lt_self (peak a b L κ p d) H.eps)
  have hmax (v : ℝ) (hv : v ∈ zone L d) : score a b L κ p d v ≤ peak a b L κ p d :=
    le_csSup hb (mem_image_of_mem _ hv)
  have hwu : score a b L κ p d u ≤ score a b L κ p d w + ε := by
    linarith only [hmax u hz,hw']
  have hs := shift_error H.left H.right u le_rfl hd (by simpa [zone] using hu) hz
  rw [zero_sub,abs_neg,abs_of_nonneg hd,add_zero,sub_zero] at hs
  have huκ : κ*u*(L-u) ≤ D/4 := by
    linarith only [mul_nonneg hκ.le (sq_nonneg (L-2*u)),H.bend]
  have hwv : w ∈ Icc 0 L := ⟨hd.trans hw.1,hw.2.trans (sub_le_self _ hd)⟩
  have htop : 3*D/5 ≤ score a b L κ p d w := by
    unfold score support at hwu ⊢
    unfold excess at hu'
    linarith only [hu',hs,hwu,huκ,mul_le_mul_of_nonneg_left hu.2 hp,hp',h₀,h₁,hd',he,hD]
  have hwc := hc w hwv
  have hww := shift_error H.left H.right w hd le_rfl hw (by simpa [zone] using hwv)
  rw [sub_zero,sub_zero,abs_of_nonneg hd,add_zero] at hww
  have ⟨hl,hr⟩ := rough_tent hL H.left H.right w hwv
  unfold excess at hl hr
  unfold score support at htop
  refine ⟨w,hd,hd',?_,?_,?_,by linarith only [hw'],hmax⟩
  · linarith only [htop,hww,hwc,hl,hd',h₀,h₁,he,hD]
  · linarith only [htop,hww,hwc,hr,hd',h₀,h₁,he,hD]
  · linarith only [htop,hwc,chord_pos a b hL hwv,hD]

end Bic.Rank
