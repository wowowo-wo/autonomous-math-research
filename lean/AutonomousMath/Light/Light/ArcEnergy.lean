import Light.RadialBase
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

namespace Light

variable {X Y : Type*} [MetricSpace X] [MetricSpace Y]

theorem Chain.map_set {p q : X} {S T : Set X} {u : ℝ} (h : Chain S u p q)
    (st : S ⊆ T) : Chain T u p q :=
  ⟨st h.1, Relation.ReflTransGen.mono (fun _ _ hp => ⟨hp.1, st hp.2⟩) _ _ h.2⟩

/-- Lightness separates some point of a transverse chain from any specified center. -/
theorem escape_ball {f : X → Y} {C δ L : ℝ} {p q : X} {S : Set X}
    (light : Controls f C) (c : 0 < C) (d : 0 < δ) (l : 0 < L)
    (h : Chain S (δ * L / (2 * C)) p q) (sep : δ * L ≤ dist p q)
    (m : Y) : ∃ z ∈ S, δ * L / (4 * C) < dist (f z) m := by
  by_contra! all
  have sub : S ⊆ f ⁻¹' Metric.closedBall m (δ * L / (4 * C)) :=
    fun z hz => Metric.mem_closedBall.mpr (all z hz)
  have bad := light (δ * L / (2 * C)) (by positivity) (Metric.closedBall m (δ * L / (4 * C))) (by
    intro x hx y hy
    have := dist_triangle_right x y m
    rw [show δ * L / (2 * C) = δ * L / (4 * C) + δ * L / (4 * C) by field_simp; ring]
    exact this.trans (add_le_add (Metric.mem_closedBall.mp hx) (Metric.mem_closedBall.mp hy)))
    p q (h.map_set sub)
  rw [show C * (δ * L / (2 * C)) = δ * L / 2 by field_simp] at bad
  linarith [mul_pos d l]

def MidpointPower (Y : Type*) [MetricSpace Y] (p κ : ℝ) : Prop :=
  ∀ a b : Y, ∃ m : Y, ∀ z : Y,
    (dist a b / 2) ^ p + κ * dist z m ^ p ≤ (dist a z ^ p + dist z b ^ p) / 2

noncomputable def energy (p L : ℝ) (a b : Y) : ℝ := L * (dist a b / L) ^ p

theorem energy_join {p A B : ℝ} (hp : 1 ≤ p) (ha : 0 < A) (hb : 0 < B)
    (a b c : Y) : energy p (A+B) a c ≤ energy p A a b + energy p B b c := by
  have h := (convexOn_rpow hp).2
    (show dist a b / A ∈ Set.Ici (0:ℝ) from div_nonneg dist_nonneg ha.le)
    (show dist b c / B ∈ Set.Ici (0:ℝ) from div_nonneg dist_nonneg hb.le)
    (show 0 ≤ A / (A+B) by positivity) (show 0 ≤ B / (A+B) by positivity)
    (by rw [← add_div]; exact div_self (by positivity))
  simp only [smul_eq_mul] at h
  unfold energy
  have sum : A / (A+B) * (dist a b / A) + B / (A+B) * (dist b c / B) =
      (dist a b + dist b c) / (A+B) := by field_simp
  rw [sum] at h
  have step := (Real.rpow_le_rpow (div_nonneg dist_nonneg (add_pos ha hb).le)
    (div_le_div_of_nonneg_right (dist_triangle a b c) (add_pos ha hb).le)
    (by linarith : 0 ≤ p)).trans h
  refine (mul_le_mul_of_nonneg_left step (add_pos ha hb).le).trans_eq ?_
  field_simp

end Light
