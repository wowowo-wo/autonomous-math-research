import Bic.Exchange
import Bic.Ordered

/-! # Ordered exchanges from a single early contact -/
noncomputable section
namespace Bic.Rank
variable {X : Type*} [PseudoMetricSpace X] {a b : ℝ → X}
    {L D ε ρ κ e p d w r x y : ℝ}

theorem Touch.mixed (H : Trial a b L D ε ρ κ e) (h : Touch a b L D ε κ p d w)
    (ht : Trigger a b L D ε κ p d w r)
    (hr : 0 < r) (hx : 2*r ≤ x) (hy : 2*r ≤ y) (hx' : x ≤ D/16) (hy' : y ≤ D/16) :
    dist (a (w+d)) (b (w-d-y)) + dist (a (w+d+x)) (b (w-d)) + 2*(16*ε) ≤
    dist (a (w+d)) (b (w-d)) + dist (a (w+d+x)) (b (w-d-y)) := by
  have hc := h.exchange_cost H.toRegime ht hr hx hy hx' hy'
  have hl := h.margin
  have hu := h.margin'
  have hd := h.shift
  have hw := h.width
  have ha := H.left.chord_bound (b (w-d-y)) (s := w+d-y) (t := w+d+x) (u := w+d)
    (by linarith) (by linarith) (by linarith) (by linarith)
  have hb := H.right.chord_bound (a (w+d+x)) (s := w-d-y) (t := w-d+x) (u := w-d)
    (by linarith) (by linarith) (by linarith) (by linarith)
  simp only [dist_comm _ (a _)] at hb
  have hq := h.close
  have hp : 0 < x+y := by linarith
  have hv := mul_le_mul_of_nonneg_right hq hp.le
  unfold err score support chord at hc
  unfold score support chord at hv
  rw [show w+x+d = w+d+x by ring,show w+x-d = w-d+x by ring,
    show w-y+d = w+d-y by ring,show w-y-d = w-d-y by ring] at hc
  apply le_of_mul_le_mul_right _ hp
  linarith only [ha,hb,hc,hv,mul_le_mul_of_nonneg_right H.smallErr hp.le]

namespace Grid
variable {i j k : Idx} {u v : ℝ}

def s (ρ : ℝ) (w : Idx → ℝ) (i : Idx) := w i+offset ρ i.2
def t (ρ : ℝ) (w : Idx → ℝ) (i : Idx) := w i-offset ρ i.2

lemma Chosen.mixed (H : Trial a b L D ε ρ κ e) {W : Idx → ℝ}
    (hi : Chosen a b L D κ ε ρ i (W i) r)
    (hj : Chosen a b L D κ ε ρ j (W j) r)
    (hk : Chosen a b L D κ ε ρ k (W k) r)
    (h₁ : |W i-W j| ≤ r/4) (h₂ : |W i-W k| ≤ r/4)
    (h₃ : offset ρ i.2 + 3*r ≤ offset ρ j.2) (h₄ : offset ρ i.2 + 3*r ≤ offset ρ k.2) :
    dist (a (s ρ W i)) (b (t ρ W j)) + dist (a (s ρ W k)) (b (t ρ W i)) + 2*(16*ε) ≤
    dist (a (s ρ W i)) (b (t ρ W i)) + dist (a (s ρ W k)) (b (t ρ W j)) := by
  have hr : 0 < r := by linarith only [hi.above,H.mesh]
  obtain ⟨hj₁,hj₂⟩ := abs_le.mp h₁
  obtain ⟨hk₁,hk₂⟩ := abs_le.mp h₂
  have hm := hi.toTouch.mixed H hi.active hr (x := s ρ W k-s ρ W i) (y := t ρ W i-t ρ W j)
    (by unfold s; linarith only [h₄,hk₂,hr])
    (by unfold t; linarith only [h₃,hj₁,hr])
    (by unfold s; linarith only [hk₁,hi.shift,hk.width,hi.below,hr])
    (by unfold t; linarith only [hj₂,hi.shift,hj.width,hi.below,hr])
  unfold s t at hm ⊢
  simpa only [sub_sub_cancel,add_sub_cancel] using hm

end Grid
end Bic.Rank
