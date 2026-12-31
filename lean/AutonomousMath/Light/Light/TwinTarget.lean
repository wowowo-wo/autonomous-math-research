import Light.TwinCollapse

namespace Light.Twin
open Set
noncomputable section
variable {p : Plan} {x y z : V} {j : ℕ}

open Filter Charts Metric
variable {B Y H : Type*} [MetricSpace B] [MetricSpace Y] [NormedAddCommGroup H]

theorem hilbert_cn [InnerProductSpace ℝ H] : CN H := by
  intro a b
  let m := (2:ℝ)⁻¹ • (a+b)
  have A : a-m = (2:ℝ)⁻¹ • (a-b) := by unfold m; module
  have B : b-m = (2:ℝ)⁻¹ • (b-a) := by unfold m; module
  have half (x : H) : ‖(2:ℝ)⁻¹ • x‖ = ‖x‖/2 := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num)]
    ring
  refine ⟨m,by rw [dist_eq_norm,A,half,dist_eq_norm],
    by rw [dist_eq_norm,B,half,← dist_eq_norm,dist_comm],?_⟩
  intro z
  have eq := parallelogram_law_with_norm ℝ ((2:ℝ)⁻¹ • (a-b)) (m-z)
  rw [show (2:ℝ)⁻¹ • (a-b) + (m-z) = a-z by unfold m;module,
    show (2:ℝ)⁻¹ • (a-b) - (m-z) = z-b by unfold m;module,half] at eq
  rw [dist_comm z m]
  simp only [dist_eq_norm]
  linarith

/-- Uniformity in the moving center permits a supremum-of-slopes
argument. No differentiability of the metric target is needed. -/
theorem flat_obstruction (M : MeshSystem B) (cn : CN H)
    (flat : ∀ (x : ℕ → Y) (r : ℕ → ℝ), (∀ i, 0 < r i) →
      Tendsto r atTop (nhds 0) → PointedLimit H x r) :
    ¬ ∃ (f : B → Y) (L : NNReal) (C : ℝ), LipschitzWith L f ∧ 0 < C ∧ Controls f C := by
  rintro ⟨f,L,C,hf,hc,h⟩
  obtain ⟨K,hK,c,cp,t⟩ := small_lenses M hf hc h
  let δ := min (c/4) (c^2 / (128*(K+1)))
  have ep : 0 < δ := by unfold δ; positivity
  have small : 128*(K+1)*δ ≤ c^2 :=
    (le_div_iff₀' (by positivity)).mp (min_le_right _ _)
  choose r hr hs a b u v hg using fun n : ℕ =>
    show ∃ r, ∃ _ : 0 < r, ∃ _ : r < 1/((n:ℝ)+1), ∃ a b u v : Y, Lens K c δ r a b u v
    from by
      obtain ⟨r,hp,hl,hw⟩ := t δ ep (1/((n:ℝ)+1)) (by positivity)
      exact ⟨r,hp,hl,hw⟩
  have hz : Tendsto r atTop (nhds 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      tendsto_one_div_add_atTop_nhds_zero_nat (fun i => (hr i).le) (fun i => (hs i).le)
  obtain ⟨i,F,good⟩ := (flat a r hr hz (K+1) (by linarith) δ ep).exists
  exact exclude_lens (hg i) hK cp (min_le_left _ _) ep small (hr i) good cn

end
end Light.Twin
