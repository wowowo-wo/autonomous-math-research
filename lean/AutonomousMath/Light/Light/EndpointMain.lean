import Light.EndpointGeo

namespace Light.Sharp.Limit
open Real
open scoped ENNReal

theorem endpoint_upper {t : ℝ} (ht : 2 ≤ t) :
    coverRatio X t ≤ ENNReal.ofReal 52224 := by
  have hp : 0 < t := by linarith
  have hl : (1:ℝ)/2 ≤ log t := by
    have h := log_le_sub_one_of_pos (show (0:ℝ)<(2:ℝ)⁻¹ by norm_num)
    rw [log_inv] at h
    linarith [log_le_log (by norm_num) ht]
  apply iSup_le
  intro p
  apply iSup_le
  intro R
  apply iSup_le
  intro hR
  obtain ⟨n,hn,c,hc⟩ := endpoint_cover p (show 0 < R/t by positivity)
    (div_le_self hR.le (by linarith))
  refine iInf_le_of_le n (iInf_le_of_le ⟨c,hc⟩ ?_)
  rw [show R/(R/t) = t by field_simp] at hn
  apply ENNReal.ofReal_le_ofReal
  rw [div_le_iff₀ (mul_pos hp (by linarith : 0 < log t))]
  linarith [mul_le_mul_of_nonneg_left hl hp.le]

theorem endpoint_lower {t : ℝ} (ht : 2 ≤ t) :
    ENNReal.ofReal (1/262144) ≤ coverRatio X t := by
  by_cases h : 512 ≤ t
  · have hl : ENNReal.ofReal (1/1440) ≤ coverRatio X t :=
      le_of_not_gt fun hs => endpoint_obstruction (t/2)
        (radial_one_scale endpoint_geodesic.interpolates h hs origin)
    exact le_trans (ENNReal.ofReal_le_ofReal (by norm_num)) hl
  have hp : 0 < t := by linarith
  have hlog := log_pos (show 1 < t by linarith)
  refine le_iSup_of_le origin (le_iSup_of_le 1 (le_iSup_of_le zero_lt_one ?_))
  refine le_iInf fun n => le_iInf fun ⟨c,hc⟩ => ?_
  obtain ⟨i,_⟩ := hc origin (by simp)
  have hn : (1:ℝ) ≤ n := by exact_mod_cast (Nat.zero_lt_of_lt i.isLt)
  apply ENNReal.ofReal_le_ofReal
  rw [le_div_iff₀ (mul_pos hp hlog)]
  have hl : log t ≤ 512 := by linarith [log_le_sub_one_of_pos hp]
  linarith [mul_le_mul_of_nonneg_left hl hp.le]

end Light.Sharp.Limit

namespace Light
open Sharp.Limit

/-- Sharp covering threshold for radial lightness. The bounds apply to the
supremum over balls of N(B(p,R),R/t)/(t log t), at every real t ≥ 2. -/
theorem compact_radial_endpoint :
    ∃ (Y : Type) (_ : MetricSpace Y), Nontrivial Y ∧ CompactSpace Y ∧ Geodesic Y ∧
      (∀ t : ℝ, 2 ≤ t → ENNReal.ofReal (1/262144) ≤ coverRatio Y t ∧
        coverRatio Y t ≤ ENNReal.ofReal 52224) ∧
      ∃ o : Y, LipschitzWith 1 (dist o) ∧ ∀ C : ℝ, ¬ Controls (dist o) C := by
  have hb := base_radial 0 ⟨le_rfl,zero_le_one⟩
  refine ⟨X,inferInstance,⟨origin,(base 0 ⟨le_rfl,zero_le_one⟩:X),dist_pos.mp (by rw [hb];norm_num)⟩,compact,
    endpoint_geodesic,fun t ht => ⟨endpoint_lower ht,endpoint_upper ht⟩,
    origin,radial_lipschitz _,endpoint_obstruction⟩

end Light
