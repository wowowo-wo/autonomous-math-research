import Bic.ChordError

/-! # Quadratic majorants along parallel diagonals -/
noncomputable section
open Set
namespace Bic.Rank

/-- The regime where the chord defect is large relative to the mesh. -/
structure Regime (L D ε ρ κ : ℝ) : Prop where
  len : 0 < L
  pos : 0 < D
  eps : 0 < ε
  mesh : 0 < ρ
  curv : 0 < κ
  small : 1000000*ρ*L ≤ D^2
  diameter : D ≤ 4*L
  grid : ρ^2 = ε*D
  bend : κ*L^2 = D

namespace Regime
variable {L D ε ρ κ : ℝ} (H : Regime L D ε ρ κ)
include H
lemma mesh_small : 250000*ρ ≤ D := by
  apply le_of_mul_le_mul_right _ H.pos
  linarith only [H.small,mul_le_mul_of_nonneg_left H.diameter H.mesh.le]

lemma eps_small : 250000*ε ≤ ρ := by
  apply le_of_mul_le_mul_right _ H.pos
  linarith only [H.grid,mul_le_mul_of_nonneg_left H.mesh_small H.mesh.le]

lemma flat : κ*ρ^2 ≤ 16*ε := by
  apply le_of_mul_le_mul_right _ (pow_pos H.len 2)
  rw [mul_right_comm κ, H.bend,H.grid]
  linarith only [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ H.pos.le H.diameter 2) H.eps.le]
end Regime

variable {X : Type*} [PseudoMetricSpace X] {a b : ℝ → X} {L D ε ρ κ e : ℝ}

def support (a b : ℝ → X) (L κ p w : ℝ) :=
  chord (fun t => dist (a t) (b t)) L w + κ*w*(L-w) + p*w

def score (a b : ℝ → X) (L κ p d w : ℝ) :=
  dist (a (w+d)) (b (w-d)) - support a b L κ p w

def zone (L d : ℝ) := Icc d (L-d)

def peak (a b : ℝ → X) (L κ p d : ℝ) :=
  sSup (score a b L κ p d '' zone L d)

structure Touch (a b : ℝ → X) (L D ε κ p d w : ℝ) : Prop where
  shift : 0 ≤ d
  width : d ≤ D/64
  margin : D/8 ≤ w
  margin' : w ≤ L-D/8
  height : D/2 ≤ dist (a (w+d)) (b (w-d))
  close : peak a b L κ p d ≤ score a b L κ p d w + ε
  upper : ∀ z ∈ zone L d, score a b L κ p d z ≤ peak a b L κ p d

lemma chord_pos (a b : ℝ → X) {w : ℝ} (hL : 0 < L) (hw : w ∈ Icc 0 L) :
    0 ≤ chord (fun t => dist (a t) (b t)) L w := by
  unfold chord
  apply nonneg_of_mul_nonneg_left _ hL
  rw [add_mul,mul_assoc,div_mul_cancel₀ _ hL.ne']
  linarith only [mul_nonneg (sub_nonneg.mpr hw.2) (dist_nonneg (x := a 0) (y := b 0)),
    mul_nonneg hw.1 (dist_nonneg (x := a L) (y := b L))]

lemma shift_error (ha : RoughTest a L e) (hb : RoughTest b L e) (w : ℝ) {d f : ℝ}
    (hd : 0 ≤ d) (hf : 0 ≤ f) (hw : w ∈ zone L d) (hw' : w ∈ zone L f) :
    dist (a (w+d)) (b (w-d)) ≤ dist (a (w+f)) (b (w-f)) + 2*|d-f| + 2*e := by
  obtain ⟨h₁,h₂⟩ := hw
  obtain ⟨h₃,h₄⟩ := hw'
  have h := ha.speed (w+d) ⟨by linarith,by linarith⟩ (w+f) ⟨by linarith,by linarith⟩
  have g := hb.speed (w-f) ⟨by linarith,by linarith⟩ (w-d) ⟨by linarith,by linarith⟩
  rw [show w+d-(w+f) = d-f by ring] at h
  rw [show w-f-(w-d) = d-f by ring] at g
  linarith only [h,g,dist_triangle4 (a (w+d)) (a (w+f)) (b (w-f)) (b (w-d))]

end Bic.Rank
