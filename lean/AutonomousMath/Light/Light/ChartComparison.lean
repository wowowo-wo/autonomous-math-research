import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

namespace Light.Charts
open Set Metric
variable {X E : Type*} [MetricSpace X] [NormedAddCommGroup E]

/-- Centered finite-stage coordinates on common labels. The two margin
hypotheses concern the old metric and its chart, before either error is applied.
Only local comparisons for ambient distances on the chosen chart are used. -/
structure Chart (d : X → X → ℝ) (x : X) (b A : ℝ) (φ : X → E) where
  domain : Set X
  center : φ x = 0
  source : ∀ y, d y x < 100*b → y ∈ domain
  target : ball 0 (100*b) ⊆ φ '' domain
  upper : ∀ y ∈ domain, ∀ z ∈ domain, dist (φ y) (φ z) ≤ A*d y z
  lower : ∀ y ∈ domain, ∀ z ∈ domain, d y z ≤ A*dist (φ y) (φ z)

/-- Old and next metrics in the common labels. The tail is measured
between the next metric and the final ambient metric. -/
structure Comparison (d d' : X → X → ℝ) (K u : ℝ) : Prop where
  one : 1 ≤ K
  nonneg : 0 ≤ u
  forward : ∀ y z, d' y z ≤ K*d y z
  backward : ∀ y z, d y z ≤ K*d' y z
  tail : ∀ y z, |dist y z - d' y z| ≤ u

variable {d d' : X → X → ℝ} {x : X} {φ : X → E} {A b K u R : ℝ}

theorem Comparison.in_domain (h : Comparison d d' K u) (c : Chart d x b A φ)
    (margin : K*(R+u) < 100*b) {y : X} (hy : dist y x ≤ R) : y ∈ c.domain := by
  apply c.source
  have ht := (abs_le.mp (h.tail y x)).1
  exact ((h.backward y x).trans (mul_le_mul_of_nonneg_left
    (show d' y x ≤ R+u by linarith) (by linarith [h.one]))).trans_lt margin

theorem Comparison.bounds (h : Comparison d d' K u) (c : Chart d x b A φ)
    (ha : 1 ≤ A) {y z : X} (hy : y ∈ c.domain) (hz : z ∈ c.domain) :
    dist (φ y) (φ z) ≤ (A*K)*(dist y z+u) ∧
    dist y z ≤ (A*K)*dist (φ y) (φ z)+u := by
  have hk := h.one
  have ht := abs_le.mp (h.tail y z)
  have h1 := (c.upper y hy z hz).trans
    (mul_le_mul_of_nonneg_left (h.backward y z) (by linarith))
  have h2 := (h.forward y z).trans
    (mul_le_mul_of_nonneg_left (c.lower y hy z hz) (by linarith))
  rw [← mul_assoc] at h1
  exact ⟨h1.trans (mul_le_mul_of_nonneg_left (by linarith)
    (mul_nonneg (by linarith) (by linarith))), by linarith⟩

theorem Comparison.ball_sandwich (h : Comparison d d' K u) (c : Chart d x b A φ)
    (ha : 1 ≤ A) (hr : 0 < R) (margin : K*(R+u) < 100*b) :
    ball 0 ((R-u)/(A*K)) ⊆ φ '' ball x R ∧
    φ '' ball x R ⊆ ball 0 ((A*K)*(R+u)) := by
  have hk := h.one
  have hu := h.nonneg
  have hq := one_le_mul_of_one_le_of_one_le ha hk
  have hm : R < 100*b := by linarith [le_mul_of_one_le_left (by linarith : 0 ≤ R+u) hk]
  have hx := h.in_domain c margin (y := x) (by simpa using hr.le)
  constructor
  · intro v hv
    rw [mem_ball,lt_div_iff₀ (by linarith : 0 < A*K)] at hv
    have hv' : v ∈ ball (0:E) (100*b) := by
      rw [mem_ball]
      linarith [le_mul_of_one_le_right (dist_nonneg (x := v) (y := 0)) hq]
    obtain ⟨y,hy,rfl⟩ := c.target hv'
    have hb := (h.bounds c ha hy hx).2
    rw [c.center] at hb
    exact ⟨y,mem_ball.mpr (by linarith),rfl⟩
  · rintro _ ⟨y,hy,rfl⟩
    have hb := (h.bounds c ha (h.in_domain c margin (mem_ball.mp hy).le) hx).1
    rw [c.center] at hb
    exact mem_ball.mpr (hb.trans_lt (mul_lt_mul_of_pos_left
      (by linarith [mem_ball.mp hy]) (by linarith)))

theorem Comparison.pair_error (h : Comparison d d' K u) (c : Chart d x b A φ)
    (ha : 1 ≤ A) (margin : K*(R+u) < 100*b) {y z : X}
    (hy : dist y x ≤ R) (hz : dist z x ≤ R) :
    |dist (φ y) (φ z) - dist y z| ≤ (A*K-1)*(2*R+u)+u := by
  obtain ⟨h1,h2⟩ := h.bounds c ha (h.in_domain c margin hy) (h.in_domain c margin hz)
  have hq := sub_nonneg.mpr (one_le_mul_of_one_le_of_one_le ha h.one)
  have hh : dist y z ≤ 2*R := by linarith [dist_triangle_right y z x]
  rw [abs_le]
  constructor
  · by_cases hle : dist (φ y) (φ z) ≤ dist y z
    · linarith [mul_le_mul_of_nonneg_left (show dist (φ y) (φ z) ≤ 2*R+u by
        linarith [h.nonneg]) hq]
    linarith [mul_nonneg hq (show 0 ≤ 2*R+u by linarith [h.nonneg,dist_nonneg (x := y) (y := z)]),
      h.nonneg]
  · linarith [mul_le_mul_of_nonneg_left hh hq]
end Light.Charts
