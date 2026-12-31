import Light.ChartComparison

namespace Light.Charts
open Set Metric Filter Topology
variable {X E : Type*} [MetricSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Pointed approximate-ball criterion. Source distances are divided by r.
The map is defined on all labels, but only its restriction to the closed
rescaled T-ball is tested. The entire target T-ball must be approximated. -/
def BallApprox (x : X) (r T ε : ℝ) (F : X → E) : Prop :=
  F x = 0 ∧
  (∀ y ∈ closedBall x (T*r), ∀ z ∈ closedBall x (T*r),
    |dist (F y) (F z) - dist y z/r| < ε) ∧
  F '' closedBall x (T*r) ⊆ ball 0 (T+ε) ∧
  ∀ v ∈ closedBall (0:E) T, ∃ y ∈ closedBall x (T*r), dist (F y) v < ε

def PointedLimit (E : Type*) [NormedAddCommGroup E] (x : ℕ → X) (r : ℕ → ℝ) :=
  ∀ T : ℝ, 0 < T → ∀ ε : ℝ, 0 < ε →
    ∀ᶠ n in atTop, ∃ F : X → E, BallApprox (x n) (r n) T ε F

variable {d d' : X → X → ℝ} {x : X} {φ : X → E} {A b K u T r ε : ℝ}

noncomputable def scaled (r : ℝ) (φ : X → E) (y : X) := r⁻¹ • φ y

theorem Comparison.scaled_error (h : Comparison d d' K u) (c : Chart d x b A φ)
    (ha : 1 ≤ A) (hr : 0 < r) (margin : K*(T*r+u) < 100*b)
    {y z : X} (hy : y ∈ closedBall x (T*r)) (hz : z ∈ closedBall x (T*r)) :
    |dist (scaled r φ y) (scaled r φ z) - dist y z/r| ≤
      (A*K-1)*(2*T+u/r)+u/r := by
  unfold scaled
  rw [dist_smul₀,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hr),inv_mul_eq_div,
    ← sub_div,abs_div,abs_of_pos hr,div_le_iff₀ hr]
  apply le_trans (h.pair_error c ha margin (mem_closedBall.mp hy) (mem_closedBall.mp hz))
  apply le_of_eq
  field_simp

theorem Comparison.scaled_inner (h : Comparison d d' K u) (c : Chart d x b A φ)
    (ha : 1 ≤ A) (ht : 0 < T) (hr : 0 < r) (margin : K*(T*r+u) < 100*b) :
    ball 0 ((T-u/r)/(A*K)) ⊆ scaled r φ '' closedBall x (T*r) := by
  intro v hv
  have hq := one_le_mul_of_one_le_of_one_le ha h.one
  have hv' : r • v ∈ ball (0:E) ((T*r-u)/(A*K)) := by
    rw [mem_ball,dist_zero_right,lt_div_iff₀ (by linarith : 0 < A*K)] at hv
    rw [mem_ball,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_pos hr,
      lt_div_iff₀ (by linarith : 0 < A*K)]
    have hh := mul_lt_mul_of_pos_right hv hr
    rw [sub_mul,div_mul_cancel₀ _ hr.ne'] at hh
    linarith
  obtain ⟨y,hy,he⟩ := (h.ball_sandwich c ha (mul_pos ht hr) margin).1 hv'
  exact ⟨y,ball_subset_closedBall hy,by unfold scaled;rw [he,inv_smul_smul₀ hr.ne']⟩

theorem inner_dense {B : Set E} (ht : 0 < T) (he : 0 < ε)
    (he' : ε < T) (hb : closedBall (0:E) (T-ε/2) ⊆ B) :
    ∀ v ∈ closedBall (0:E) T, ∃ w ∈ B, dist w v < ε := by
  intro v hv
  let a := (T-ε/2)/T
  have hp : 0 < a := div_pos (by linarith) ht
  have hl : a ≤ 1 := (div_le_one ht).mpr (by linarith)
  have ha : a*T = T-ε/2 := div_mul_cancel₀ _ ht.ne'
  rw [mem_closedBall,dist_zero_right] at hv
  refine ⟨a • v,hb ?_,?_⟩
  · rw [mem_closedBall,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_pos hp]
    exact (mul_le_mul_of_nonneg_left hv hp.le).trans ha.le
  · rw [dist_eq_norm,show a • v - v = (a-1) • v by rw [sub_smul,one_smul],
      norm_smul,Real.norm_eq_abs,abs_of_nonpos (sub_nonpos.mpr hl)]
    linarith [mul_le_mul_of_nonneg_left hv (show 0 ≤ -(a-1) by linarith)]

theorem Comparison.approx (h : Comparison d d' K u) (c : Chart d x b A φ)
    (ha : 1 ≤ A) (ht : 0 < T) (hr : 0 < r) (margin : K*(T*r+u) < 100*b)
    (he : 0 < ε) (he' : ε < T) (err : (A*K-1)*(2*T+u/r)+u/r < ε/2) :
    BallApprox x r T ε (scaled r φ) := by
  have center : scaled r φ x = 0 := by simp [scaled,c.center]
  have pair := fun y hy z hz => (h.scaled_error c ha hr margin (y := y) (z := z) hy hz).trans_lt
    (show (A*K-1)*(2*T+u/r)+u/r < ε by linarith)
  refine ⟨center,pair,?_,?_⟩
  · rintro _ ⟨y,hy,rfl⟩
    have hh := (abs_lt.mp (pair y hy x (mem_closedBall_self (mul_pos ht hr).le))).2
    rw [center] at hh
    exact mem_ball.mpr (by linarith [(div_le_iff₀ hr).mpr (mem_closedBall.mp hy)])
  · have hq := one_le_mul_of_one_le_of_one_le ha h.one
    have hs : T-ε/2 < (T-u/r)/(A*K) := by
      rw [lt_div_iff₀ (by linarith : 0 < A*K)]
      linarith [mul_le_mul_of_nonneg_right (show T-ε/2 ≤ 2*T+u/r by
        linarith [div_nonneg h.nonneg hr.le]) (sub_nonneg.mpr hq)]
    intro v hv
    obtain ⟨_,⟨y,hy,rfl⟩,hd⟩ := inner_dense ht he he'
      ((closedBall_subset_ball hs).trans (h.scaled_inner c ha ht hr margin)) v hv
    exact ⟨y,hy,hd⟩

end Light.Charts
