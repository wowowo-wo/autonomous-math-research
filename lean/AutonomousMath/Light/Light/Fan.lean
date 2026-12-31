import Light.ArcEnergy

namespace Light

variable {X Y : Type*} [MetricSpace X] [MetricSpace Y]

theorem energy_gain {p κ δ C L : ℝ} (hp : 1 ≤ p) (hk : 0 < κ)
    (c : 0 < C) (d : 0 < δ) (l : 0 < L) (a b m z : Y)
    (mid : (dist a b / 2) ^ p + κ * dist z m ^ p ≤
      (dist a z ^ p + dist z b ^ p) / 2)
    (far : δ * L / (4 * C) < dist z m) :
    energy p L a b + L * (κ * (δ / (2*C)) ^ p) ≤
      energy p (L/2) a z + energy p (L/2) z b := by
  have h := Real.rpow_le_rpow (by positivity) far.le (show 0 ≤ p by linarith)
  have hm := (add_le_add_right (mul_le_mul_of_nonneg_left h hk.le)
    ((dist a b / 2) ^ p)).trans mid
  have s := div_le_div_of_nonneg_right hm (Real.rpow_pos_of_pos (half_pos l) p).le
  rw [add_div, mul_div_assoc, ← Real.div_rpow (by positivity) (by positivity),
      ← Real.div_rpow (by positivity) (by positivity),
      show (dist a b / 2) / (L / 2) = dist a b / L by field_simp,
      show (δ * L / (4 * C)) / (L / 2) = δ / (2*C) by field_simp; norm_num] at s
  unfold energy
  rw [← mul_add]
  refine (mul_le_mul_of_nonneg_left s l.le).trans_eq ?_
  rw [Real.div_rpow dist_nonneg (by positivity), Real.div_rpow dist_nonneg (by positivity)]
  ring

theorem fan_gain {p κ δ C L : ℝ} {f : X → Y} {S : Set X} {x y : X}
    (hp : 1 ≤ p) (hk : 0 < κ) (mid : MidpointPower Y p κ)
    (c : 0 < C) (d : 0 < δ) (l : 0 < L) (light : Controls f C)
    (h : Chain S (δ * L / (2*C)) x y) (sep : δ * L ≤ dist x y)
    (a b : X) :
    ∃ z ∈ S, energy p L (f a) (f b) + L * (κ * (δ / (2*C)) ^ p) ≤
      energy p (L/2) (f a) (f z) + energy p (L/2) (f z) (f b) := by
  obtain ⟨m,hm⟩ := mid (f a) (f b)
  obtain ⟨z,hz,hzm⟩ := escape_ball light c d l h sep m
  exact ⟨z,hz,energy_gain hp hk c d l _ _ _ _ (hm _) hzm⟩

end Light
