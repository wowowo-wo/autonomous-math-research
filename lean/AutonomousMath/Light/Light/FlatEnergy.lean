import Light.Layer

namespace Light
variable {X Y : Type*} [MetricSpace X] [MetricSpace Y]

theorem retained_fraction (k : ℕ) (hk : 0 < k) :
    0 ≤ 1 - 1/(2*(k:ℝ)) ∧ 1 - 1/(2*(k:ℝ)) ≤ 1 ∧
    1/2 ≤ (1 - 1/(2*(k:ℝ))) ^ k := by
  have hk' : (1:ℝ) ≤ k := by exact_mod_cast hk
  have h : (1:ℝ)/(2*k) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
  refine ⟨by linarith, sub_le_self _ (by positivity), ?_⟩
  rw [sub_eq_add_neg]
  refine le_trans ?_ (one_add_mul_le_pow (by linarith) k)
  have hkp : 0 < (k:ℝ) := by positivity
  rw [show (k:ℝ)* -(1/(2*k)) = -(1/2) by field_simp]
  norm_num

/-- The number of rounds suffices independently of the number, position and lengths
of the slits in each subdivision. -/
theorem flat_energy {a b : X} {L p κ δ C : ℝ} {k : ℕ}
    (hp : 1 ≤ p) (hk : 0 < κ) (mid : MidpointPower Y p κ)
    (c : 0 < C) (d : 0 < δ) (pos : 0 < k)
    (h : Rounds δ C (1 - 1/(2*(k:ℝ))) k a b L)
    (depth : 2 < k * (κ * (δ / (2*C)) ^ p)) :
    ¬ ∃ f : X → Y, LipschitzWith 1 f ∧ Controls f C := by
  obtain ⟨lo,hi,hf⟩ := retained_fraction k pos
  obtain ⟨w,hw,ref⟩ := Rounds.budget lo hi k h
  apply ref.obstruction hp hk mid c d
  have l := ref.positive
  have use : (k:ℝ)*(1/2)*L ≤ w :=
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hf (by positivity)) l.le).trans hw
  refine lt_of_lt_of_le ?_ (mul_le_mul_of_nonneg_right use (by positivity))
  linarith [mul_lt_mul_of_pos_left depth l]

theorem flat_quadratic {a b : X} {L δ C : ℝ} {k : ℕ}
    (mid : MidpointPower Y 2 1)
    (c : 0 < C) (d : 0 < δ) (pos : 0 < k)
    (h : Rounds δ C (1 - 1/(2*(k:ℝ))) k a b L)
    (depth : 8*C^2/δ^2 < k) :
    ¬ ∃ f : X → Y, LipschitzWith 1 f ∧ Controls f C := by
  apply flat_energy (by norm_num : (1:ℝ) ≤ 2) (by norm_num) mid c d pos h
  rw [Real.rpow_two, one_mul]
  rw [div_lt_iff₀ (by positivity)] at depth
  field_simp
  linarith

end Light
