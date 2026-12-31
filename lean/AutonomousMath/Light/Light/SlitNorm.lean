import Light.SlitGauge

namespace Light.Slit

theorem gauge_comparison (ρ x y : ℝ) :
    Real.sqrt (x^2 + y^2) / Real.sqrt (1 + ρ^2) ≤ gauge ρ x y ∧
      gauge ρ x y ≤ Real.sqrt (x^2 + y^2) := by
  refine ⟨le_max_right _ _,max_le ?_ ?_⟩
  · rw [Real.le_sqrt (abs_nonneg _) (by positivity),sq_abs]
    exact le_add_of_nonneg_right (sq_nonneg _)
  · exact div_le_self (by positivity) (Real.one_le_sqrt.mpr (by nlinarith [sq_nonneg ρ]))

theorem euclidean_triangle (x y a b : ℝ) :
    Real.sqrt ((x+a)^2 + (y+b)^2) ≤
      Real.sqrt (x^2 + y^2) + Real.sqrt (a^2+b^2) := by
  have cross : x*a + y*b ≤ Real.sqrt (x^2 + y^2) * Real.sqrt (a^2+b^2) := by
    rw [← Real.sqrt_mul (by positivity)]
    apply (le_abs_self _).trans
    rw [Real.le_sqrt (abs_nonneg _) (by positivity),sq_abs]
    nlinarith [sq_nonneg (x*b - y*a)]
  rw [Real.sqrt_le_iff, add_sq (Real.sqrt _) (Real.sqrt _), Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
  exact ⟨by positivity,by linarith⟩

theorem gauge_triangle (ρ x y a b : ℝ) :
    gauge ρ (x+a) (y+b) ≤ gauge ρ x y + gauge ρ a b := by
  apply max_le
  · exact (abs_add_le _ _).trans (add_le_add (le_max_left _ _) (le_max_left _ _))
  · refine (div_le_div_of_nonneg_right (euclidean_triangle _ _ _ _)
      (Real.sqrt_nonneg _)).trans ?_
    rw [add_div]
    exact add_le_add (le_max_right _ _) (le_max_right _ _)

theorem gauge_scale (ρ x y s : ℝ) (hs : 0 ≤ s) :
    gauge ρ (s*x) (s*y) = s * gauge ρ x y := by
  unfold gauge
  rw [abs_mul,abs_of_nonneg hs,mul_pow,mul_pow,← mul_add,
    Real.sqrt_mul (by positivity),Real.sqrt_sq hs,mul_div_assoc,
    mul_max_of_nonneg _ _ hs]

structure Diamond (ρ L : ℝ) where
  p : Point
  mem : inside ρ L p

namespace Diamond
variable {ρ L : ℝ}

noncomputable instance : MetricSpace (Diamond ρ L) where
  dist a b := gauge ρ (b.p.1 - a.p.1) (b.p.2 - a.p.2)
  dist_self _ := by simp [gauge]
  dist_comm a b := by
    simp only [gauge]
    rw [abs_sub_comm,sub_sq_comm b.p.1 a.p.1,sub_sq_comm b.p.2 a.p.2]
  dist_triangle a b c := by
    convert gauge_triangle ρ (b.p.1-a.p.1) (b.p.2-a.p.2) (c.p.1-b.p.1) (c.p.2-b.p.2)
      using 2
    all_goals ring
  eq_of_dist_eq_zero := by
    intro a b h
    have h1 := (gauge_comparison ρ (b.p.1-a.p.1) (b.p.2-a.p.2)).1.trans_eq h
    rw [div_le_iff₀ (by positivity), zero_mul] at h1
    have h3 := (Real.sqrt_le_iff.mp h1).2
    have he : a.p = b.p := by
      apply Prod.ext
      · exact (sub_eq_zero.mp (by nlinarith [sq_nonneg (b.p.2-a.p.2)] : b.p.1-a.p.1=0)).symm
      · exact (sub_eq_zero.mp (by nlinarith [sq_nonneg (b.p.1-a.p.1)] : b.p.2-a.p.2=0)).symm
    cases a; cases b; simp_all

end Diamond
end Light.Slit
