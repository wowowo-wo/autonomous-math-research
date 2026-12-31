import Light.MeasuredZoom
import Light.ChartArea

namespace Light.Charts
open Set Metric Filter Topology MeasureTheory MeasureTheory.Measure
open scoped ENNReal

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]

def DensityAt (p : X) (m : ℝ) : Prop :=
  ∀ (x : ℕ → X) (r : ℕ → ℝ), Tendsto x atTop (𝓝 p) →
    (∀ n, 0 < r n) → Tendsto r atTop (𝓝 0) →
    Tendsto (fun n => μH[2] (ball (x n) (r n)) / ENNReal.ofReal (m*(r n)^2)) atTop (𝓝 1)

theorem select_distortion (P : ℕ → ℝ → Prop)
    (h : ∀ δ : ℝ, 0 < δ → δ ≤ 1 → ∀ᶠ n in atTop, P n (1+δ)) :
    ∃ Q : ℕ → ℝ, (∀ n, 1 ≤ Q n) ∧ Tendsto Q atTop (𝓝 1) ∧ ∀ᶠ n in atTop, P n (Q n) := by
  classical
  let e (k : ℕ) := 1 / ((k:ℝ)+1)
  have pos (k : ℕ) : 0 < e k := by unfold e; positivity
  have small (k : ℕ) : e k ≤ 1 := by
    unfold e
    rw [div_le_iff₀ (by positivity)]
    simp
  choose a ha using fun k => eventually_atTop.mp (h _ (pos k) (small k))
  let b (n : ℕ) := Nat.findGreatest (fun k => a k ≤ n) n
  have hb : Tendsto b atTop atTop := by
    apply Filter.tendsto_atTop.2
    intro i
    filter_upwards [eventually_ge_atTop i,eventually_ge_atTop (a i)] with n le hi
    exact Nat.le_findGreatest le hi
  refine ⟨fun n => 1+e (b n),fun n => le_add_of_nonneg_right (pos _).le,?_,?_⟩
  · have he : Tendsto e atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
    simpa using (he.comp hb).const_add (1:ℝ)
  · filter_upwards [eventually_ge_atTop (a 0)] with n hn
    exact ha (b n) n (Nat.findGreatest_spec (P := fun k => a k ≤ n) (Nat.zero_le n) hn)

theorem Chart.mass {x : X} {Q b r m : ℝ} {φ : X → Plane}
    (c : Chart dist x b Q φ) (hq : 1 ≤ Q) (hr : 0 < r) (h : Q*r < 100*b) (hm : 0 < m)
    (vol : ∀ s : ℝ, 0 < s → μH[2] (ball (0:Plane) s) = ENNReal.ofReal (m*s^2)) :
    ENNReal.ofReal (m*r^2/Q^4) ≤ μH[2] (ball x r) ∧
    μH[2] (ball x r) ≤ ENNReal.ofReal (m*r^2*Q^4) := by
  have : Nonempty X := ⟨x⟩
  have qp : 0 < Q := by linarith
  have hrb : r < 100*b := (le_mul_of_one_le_left hr.le hq).trans_lt h
  have sub : ball x r ⊆ c.domain := fun y hy => c.source y ((mem_ball.mp hy).trans hrb)
  have cx := sub (mem_ball_self hr)
  have inj : InjOn φ c.domain := by
    intro y hy z hz he
    have d := c.lower y hy z hz
    rw [he,dist_self,mul_zero] at d
    exact dist_le_zero.mp d
  have win : ball (φ x) (Q*r) ⊆ φ '' c.domain := by
    rw [c.center]
    exact (ball_subset_ball h.le).trans c.target
  apply chart_area (Q := ⟨Q,qp.le⟩) (f := φ) (g := Function.invFunOn φ c.domain)
    hm qp hr hr (by rw [c.center];exact vol)
  · exact LipschitzOnWith.of_dist_le_mul fun y hy z hz => c.upper _ (sub hy) _ (sub hz)
  · refine LipschitzOnWith.of_dist_le_mul fun y hy z hz => ?_
    have l := c.lower _ (Function.invFunOn_mem (win hy)) _ (Function.invFunOn_mem (win hz))
    rw [Function.invFunOn_eq (win hy),Function.invFunOn_eq (win hz)] at l
    exact l
  · intro v hv
    change dist v (φ x) < r/Q at hv
    rw [lt_div_iff₀ qp,mul_comm] at hv
    have hv' : dist v (φ x) < Q*r := by
      linarith [le_mul_of_one_le_left (dist_nonneg (x := v) (y := φ x)) hq,
        le_mul_of_one_le_left hr.le hq]
    obtain ⟨z,hz,rfl⟩ := win (mem_ball.mpr hv')
    exact ⟨z,mem_ball.mpr ((c.lower z hz x cx).trans_lt hv),rfl⟩
  · intro y hy
    exact ⟨φ y,mem_ball.mpr ((c.upper y (sub hy) x cx).trans_lt
      (mul_lt_mul_of_pos_left (mem_ball.mp hy) qp)),inj.leftInvOn_invFunOn (sub hy)⟩

theorem Regular.density {p : X} {m : ℝ} (h : Regular Plane p) (hm : 0 < m)
    (vol : ∀ s : ℝ, 0 < s → μH[2] (ball (0:Plane) s) = ENNReal.ofReal (m*s^2)) :
    DensityAt p m := by
  intro x r hx hr hz
  let P (n : ℕ) (q : ℝ) := ENNReal.ofReal (m*(r n)^2/q^4) ≤ μH[2] (ball (x n) (r n)) ∧
    μH[2] (ball (x n) (r n)) ≤ ENNReal.ofReal (m*(r n)^2*q^4)
  have hP (δ : ℝ) (d : 0 < δ) (d' : δ ≤ 1) : ∀ᶠ n in atTop, P n (1+δ) := by
    obtain ⟨b,hb,φ,⟨c⟩⟩ := h δ d
    filter_upwards [Metric.tendsto_nhds.mp hx _ hb,hz.eventually_lt_const hb] with n hn rn
    apply (c.move_center (by linarith) hn).mass (by linarith) (hr n) _ hm vol
    linarith [mul_le_mul_of_nonneg_right d' (hr n).le]
  obtain ⟨Q,_,t,q⟩ := select_distortion P hP
  apply moving_density x r (fun _ => 0) Q (fun _ => 0) hm hr (fun _ => le_rfl) _ _ t
  · filter_upwards [q] with n hn
    simpa using hn.1
  · filter_upwards [q] with n hn
    simpa using hn.2
  · simp
  · simp

end Light.Charts
