import Light.ChartMoving

namespace Light.Charts
open Metric Filter Topology Set
variable {X E : Type*} [MetricSpace X] [NormedAddCommGroup E]

/-- Ordinary local input at a smooth point. The radius may depend on the
desired bi-Lipschitz distortion. -/
def Regular (E : Type*) [NormedAddCommGroup E] (p : X) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ b : ℝ, 0 < b ∧ ∃ φ : X → E, Nonempty (Chart dist p b (1+δ) φ)

def Chart.move_center {x p : X} {A b : ℝ} {φ : X → E} (c : Chart dist p b A φ)
    (ha : A ≤ 2) (hx : dist x p < b) :
    Chart dist x (b/2) A (fun y => φ y - φ x) := by
  have hp : 0 < b := dist_nonneg.trans_lt hx
  have h1 := c.source x (by linarith)
  have h2 := c.source p (by rw [dist_self];linarith)
  refine ⟨c.domain,sub_self _,?_,?_,?_,?_⟩
  · intro y hy
    exact c.source y (by linarith [dist_triangle y x p])
  · intro v hv
    have hv' : v + φ x ∈ ball (0:E) (100*b) := by
      have h3 := c.upper x h1 p h2
      rw [c.center,dist_zero_right] at h3
      rw [mem_ball,dist_zero_right] at hv ⊢
      linarith [norm_add_le v (φ x),mul_le_mul_of_nonneg_right ha (dist_nonneg (x := x) (y := p))]
    obtain ⟨z,hz,he⟩ := c.target hv'
    exact ⟨z,hz,by dsimp only; rw [he,add_sub_cancel_right]⟩
  · intro y hy z hz
    rw [dist_sub_right]
    exact c.upper y hy z hz
  · intro y hy z hz
    rw [dist_sub_right]
    exact c.lower y hy z hz

variable [NormedSpace ℝ E] {x : ℕ → X} {r : ℕ → ℝ}

theorem Regular.moving_limit {p : X} (h : Regular E p) (hx : Tendsto x atTop (𝓝 p))
    (hr : ∀ n, 0 < r n) (hz : Tendsto r atTop (𝓝 0)) : PointedLimit E x r := by
  intro T ht ε he
  let e := min ε (T/2)
  have ep : 0 < e := by unfold e; positivity
  have eT : e < T := (min_le_right _ _).trans_lt (by linarith)
  let δ := e/(8*T)
  have dp : 0 < δ := by unfold δ; positivity
  have de : δ*(8*T) = e := div_mul_cancel₀ _ (by positivity)
  obtain ⟨b,hb,φ,⟨c⟩⟩ := h δ dp
  have h0 : Tendsto (fun n => T*r n) atTop (𝓝 0) := by simpa using hz.const_mul T
  have cmp : Comparison (dist : X → X → ℝ) dist 1 0 := by
    constructor <;> simp
  filter_upwards [tendsto_nhds.mp hx b hb,h0.eventually_lt_const hb] with n hn hR
  have ha : 1+δ ≤ 2 := by
    have : δ ≤ 1 := (div_le_one (by positivity : 0 < 8*T)).mpr (by linarith)
    linarith
  refine ⟨_,(cmp.approx (c.move_center ha hn) (by linarith) ht (hr n)
    (by linarith) ep eT ?_).mono (min_le_left _ _)⟩
  rw [zero_div]
  linarith
end Light.Charts
