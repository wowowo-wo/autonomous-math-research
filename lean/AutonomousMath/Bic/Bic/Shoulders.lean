import Bic.FindTouch

/-! # Two midpoint tests at the mesh scale -/
noncomputable section
open Set
namespace Bic.Rank
variable {X : Type*} [PseudoMetricSpace X] {a b : ℝ → X} {L D ε ρ κ e p d w : ℝ}

def err (a b : ℝ → X) (L κ p d z : ℝ) :=
  peak a b L κ p d - score a b L κ p d z

lemma Touch.zone (h : Touch a b L D ε κ p d w) {z f : ℝ}
    (hf : f ≤ D/64) (hz : |z-w| ≤ D/16) : z ∈ Bic.Rank.zone L f := by
  obtain ⟨h₁,h₂⟩ := abs_le.mp hz
  constructor <;> linarith only [hf,h₁,h₂,h.margin,h.margin',h.shift,h.width]

lemma Touch.le_adjacent (H : Trial a b L D ε ρ κ e) (h : Touch a b L D ε κ p d w)
    {f z : ℝ} (g : Touch a b L D ε κ p f z) (hu : |d-f| ≤ ρ) :
    peak a b L κ p d ≤ peak a b L κ p f + 3*ρ := by
  have hs : |w-w| ≤ D/16 := by rw [sub_self,abs_zero]; linarith only [H.pos]
  have ht := shift_error H.left H.right w h.shift g.shift (h.zone h.width hs) (h.zone g.width hs)
  have ha := h.close
  have hb := g.upper w (h.zone g.width hs)
  unfold score at ha hb
  linarith only [ha,hb,ht,hu,H.smallErr,H.toRegime.eps_small,H.mesh]

lemma Touch.error_pair (H : Trial a b L D ε ρ κ e) (h : Touch a b L D ε κ p d w)
    {u v : ℝ} (hl : Touch a b L D ε κ p (d-ρ) u) (hr : Touch a b L D ε κ p (d+ρ) v) :
    err a b L κ p d (w+ρ) + err a b L κ p d (w-ρ) ≤
      peak a b L κ p (d+ρ) + peak a b L κ p (d-ρ) - 2*peak a b L κ p d + 12*ε := by
  have hm := H.toRegime.mesh_small
  have hp := H.mesh
  have h₁ := h.margin
  have h₂ := h.margin'
  have h₃ := h.shift
  have h₄ := h.width
  have ga := H.left.mid (w+d) ρ (by linarith) (by linarith) hp (b (w-d))
  have gb := H.right.mid (w-d) ρ (by linarith) (by linarith) hp (a (w+d-ρ))
  have gc := H.right.mid (w-d) ρ (by linarith) (by linarith) hp (a (w+d+ρ))
  simp only [dist_comm _ (a _)] at gb gc
  have hj := h.close
  have hk := hl.upper w ⟨by linarith,by linarith⟩
  have hn := hr.upper w ⟨by linarith,by linarith⟩
  unfold err
  unfold score support chord at hj hk hn ⊢
  rw [show w+(d-ρ) = w+d-ρ by ring,show w-(d-ρ) = w-d+ρ by ring] at hk
  rw [show w+(d+ρ) = w+d+ρ by ring,show w-(d+ρ) = w-d-ρ by ring] at hn
  rw [show w+ρ+d = w+d+ρ by ring,show w+ρ-d = w-d+ρ by ring,
    show w-ρ+d = w+d-ρ by ring,show w-ρ-d = w-d-ρ by ring]
  linarith only [ga,gb,gc,hj,hk,hn,H.smallErr,mul_nonneg H.curv.le (sq_nonneg ρ)]

end Bic.Rank
