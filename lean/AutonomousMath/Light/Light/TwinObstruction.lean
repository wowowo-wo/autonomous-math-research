import Light.TwinSystem
import Light.TwinGeo
import Mathlib.Analysis.Calculus.Rademacher
namespace Light.Twin
open Set
noncomputable section
variable {p : Plan} {x y z : V} {j : ℕ}

open UniformSpace Real
abbrev Limit (M : ℕ → ℕ) := Completion (X (plan M))

theorem finite_rnp (Y : Type*) [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [FiniteDimensional ℝ Y] : CurveRNP Y := by
  rintro f ⟨K,h⟩
  exact h.ae_differentiableAt

variable (M : ℕ → ℕ)

theorem local_rnp {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (hY : CurveRNP Y) {U : Set (Limit M)} (ho : IsOpen U) (hne : U.Nonempty) :
    ¬ ∃ (f : U → Y) (K : NNReal) (C : ℝ), LipschitzWith K f ∧ 0 < C ∧ Controls f C :=
  (system M).completion_open_obstruction (dense M) hY ho hne

theorem local_infinite {U : Set (Limit M)} (ho : IsOpen U) (hne : U.Nonempty)
    (n : ℕ) : ¬ AdmitsLightMap U n := by
  rintro ⟨f,⟨K,hf⟩,C,hC⟩
  refine local_rnp M (finite_rnp _) ho hne ⟨f,K,max 1 C,hf,lt_of_lt_of_le zero_lt_one
    (le_max_left _ _),?_⟩
  intro r hr A ha u v h
  exact (hC r hr A ha u v h).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hr.le)

theorem no_real (o : Limit M) (C : ℝ) (hc : 0 < C) : ¬ Controls (dist o) C := by
  intro h
  have A := (system M).transported Completion.coe_isometry
  exact A.obstruction (finite_rnp ℝ) ⟨dist o,1,C,radial_lipschitz o,hc,h⟩

theorem lower (t : ℝ) (ht : 2 ≤ t) :
    ENNReal.ofReal (1/262144) ≤ coverRatio (Limit M) t := by
  let o : Limit M := ((system M).source : X (plan M))
  by_cases h : 512 ≤ t
  · have hl : ENNReal.ofReal (1/1440) ≤ coverRatio (Limit M) t :=
      le_of_not_gt fun hs => no_real M o (t/2) (by linarith)
        (radial_one_scale (geodesic _).interpolates h hs o)
    exact le_trans (ENNReal.ofReal_le_ofReal (by norm_num)) hl
  have hp : 0 < t := by linarith
  have hlog := log_pos (show 1 < t by linarith)
  refine le_iSup_of_le o (le_iSup_of_le 1 (le_iSup_of_le zero_lt_one ?_))
  refine le_iInf fun n => le_iInf fun ⟨c,hc⟩ => ?_
  obtain ⟨i,_⟩ := hc o (by simp)
  have hn : (1:ℝ) ≤ n := by exact_mod_cast (Nat.zero_lt_of_lt i.isLt)
  apply ENNReal.ofReal_le_ofReal
  rw [le_div_iff₀ (mul_pos hp hlog)]
  have hl : log t ≤ 512 := by linarith [log_le_sub_one_of_pos hp]
  linarith [mul_le_mul_of_nonneg_left hl hp.le]

end
end Light.Twin
