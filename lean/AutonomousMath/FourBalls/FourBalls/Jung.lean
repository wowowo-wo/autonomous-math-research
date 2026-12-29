import FourBalls.Ratios
import FourBalls.GridLarge

/-! # The two possible asymptotic Jung constants -/


namespace FourBalls
noncomputable section


open Filter Topology
open scoped ENNReal
variable {X : Type*} [PseudoMetricSpace X] {a b c d x : X}
  {p q r s h e L D : ℝ}


theorem half_limit (unb : Unbounded X) (fin : D₄ X ≠ ⊤) :
    Tendsto (jung X) atTop (𝓝 (1/2)) := by
  obtain ⟨e,he,f,_⟩ := threshold_near (P := Four X) fin (by norm_num : (0:ℝ) < 1)
  refine tendsto_order.mpr ⟨?_,jung_bound unb _ e ?_⟩
  · intro u hu
    filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
    exact hu.trans_le (half_le_jung unb ht)
  intro a b c d
  obtain ⟨x,m⟩ := f a b c d _ _ _ _ (bounds a b c d)
  have nn := dist_nonneg.trans (diam_le.mp (le_refl (diam a b c d))).1
  exact defect_le (x := x) (by linarith) (by
    constructor <;> linarith only [m.xa,m.xb,m.xc,m.xd])

theorem large_lower (fin : D₃ X ≠ ⊤) (inf : D₄ X = ⊤)
    {t : ℝ} (ht : 0 < t) : 3/4 ≤ jung X t := by
  let h := (D₃ X).toReal + 1
  have hh : (D₃ X).toReal < h := lt_add_of_pos_right _ zero_lt_one
  have hp : 0 < h := ENNReal.toReal_nonneg.trans_lt hh
  by_contra! bad
  let δ := 3/4 - jung X t
  have pos : 0 < δ := sub_pos.mpr bad
  let s := t + 4*h + 7*h/δ
  have gap : 0 < 7*h/δ := by positivity
  obtain ⟨a,b,c,d,small,lower,_⟩ := large_grids fin inf hh (by unfold s; positivity : 0 ≤ s)
  have lb := diameter_sum lower
  have high : t + 7*h/δ < diam a b c d := by
    unfold s at lb
    linarith [(radius_between a b c d).2]
  have tD : t < diam a b c d := by linarith
  have ub := (div_le_iff₀ (ht.trans tD)).mp (le_jung ht tD.le)
  have gt := (div_lt_iff₀ pos).mp (show 7*h/δ < diam a b c d by linarith)
  unfold δ at gt
  linarith [small.diameter]

theorem large_limit (unb : Unbounded X) (fin : D₃ X ≠ ⊤) (inf : D₄ X = ⊤) :
    Tendsto (jung X) atTop (𝓝 (3/4)) := by
  let h := (D₃ X).toReal + 1
  have hh : (D₃ X).toReal < h := lt_add_of_pos_right _ zero_lt_one
  have hp : 0 < h := ENNReal.toReal_nonneg.trans_lt hh
  refine tendsto_order.mpr ⟨?_,jung_bound unb _ (4*h) ?_⟩
  · intro u hu
    filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
    exact hu.trans_le (large_lower fin inf ht)
  intro a b c d
  obtain ⟨x,m⟩ := diameter_upper (triples fin hh) hp.le (bounds a b c d)
  have nn := dist_nonneg.trans (diam_le.mp (le_refl (diam a b c d))).1
  exact defect_le (x := x) (by linarith) (by
    constructor <;> linarith only [m.xa,m.xb,m.xc,m.xd])

theorem jung_limit (unb : Unbounded X) (fin : D₃ X ≠ ⊤) :
    Tendsto (jung X) atTop (𝓝 (if D₄ X = ⊤ then 3/4 else 1/2)) := by
  split
  · exact large_limit unb fin ‹_›
  · exact half_limit unb ‹_›

end
end FourBalls
