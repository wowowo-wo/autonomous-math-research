import Light.SharpLength
import Light.ProfileCount

namespace Light.Sharp
open Set MeasureTheory Metric
open scoped ENNReal
variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]

def crop (W : Set ℝ) (s R h : ℝ) : Set P :=
  {p | p.1 ∈ W ∧ s ≤ p.2 ∧ p.2 ≤ h+2*R ∧ h-2*R ≤ p.2}

theorem cropped_length (m : ℕ) (a : ℝ) {F : P → X} (h : Respects (tree m a) F)
    {W : Set ℝ} (hw : MeasurableSet W) (s R H : ℝ) :
    Measure.hausdorffMeasure 1 (F '' (tree m a ∩ crop W s R H)) ≤
      (((levels m s R H).card:ℝ≥0∞)+1) * volume (Icc (a-2^m) (a+2^m) ∩ W) := by
  have hsub : crop W s R H ⊆ Prod.fst ⁻¹' W := fun _ hx => hx.1
  induction m generalizing a with
  | zero =>
    rw [tree] at h ⊢
    apply le_trans (measure_mono (image_mono (inter_subset_inter Subset.rfl hsub)))
    simpa [levels] using strip_length W (h lip_flat Subset.rfl)
  | succ m ih =>
    rw [tree] at h ⊢
    have hl := ih (a-2^m) (h.mono (subset_union_right.trans subset_union_left))
    have hr := ih (a+2^m) (h.mono subset_union_right)
    let U := strip (a-2^m) (a+2^m) (tent a (2^m))
    have ht := strip_length W (h (lip_tent _ _) (subset_union_left.trans subset_union_left))
    have hn := pow_pos (show (0:ℝ)<2 by norm_num) m
    rw [show a-2^m-2^m = a-2^(m+1) by rw [pow_succ];ring,sub_add_cancel] at hl
    rw [show a+2^m+2^m = a+2^(m+1) by rw [pow_succ];ring,add_sub_cancel_right] at hr
    have htr : Measure.hausdorffMeasure 1 (F '' (U ∩ crop W s R H)) ≤
        volume (Icc (a-2^(m+1)) (a+2^(m+1)) ∩ W) :=
      (measure_mono (image_mono (inter_subset_inter Subset.rfl hsub))).trans
        (ht.trans (measure_mono (inter_subset_inter
          (Icc_subset_Icc (by rw [pow_succ];linarith) (by rw [pow_succ];linarith)) Subset.rfl)))
    rw [union_inter_distrib_right,union_inter_distrib_right,image_union,image_union]
    apply le_trans (measure_union_le _ _)
    apply le_trans (add_le_add (measure_union_le _ _) hr)
    rw [add_assoc]
    apply le_trans (add_le_add le_rfl (add_le_add hl le_rfl))
    rw [← mul_add,vol_split (by rw [pow_succ];linarith) (by rw [pow_succ];linarith) hw]
    by_cases hc : s ≤ 2*2^m ∧ 2^m ≤ H+2*R ∧ H-2*R ≤ 2*2^m
    · have he : (levels (m+1) s R H).card = (levels m s R H).card + 1 := by
        unfold levels; rw [Finset.range_add_one,Finset.filter_insert,ite_eq_left hc,Finset.card_insert_of_notMem (by simp)]
      rw [he,Nat.cast_succ,add_mul (((levels m s R H).card:ℝ≥0∞)+1) 1,one_mul,add_comm]
      exact add_le_add le_rfl htr
    · have he : levels (m+1) s R H = levels m s R H := by
        unfold levels; rw [Finset.range_add_one,Finset.filter_insert,ite_eq_right hc]
      have hu : U ∩ crop W s R H = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        rintro _ ⟨⟨x,hx,rfl⟩,_,hs,h1,h2⟩
        dsimp [tent] at hs h1 h2
        have hx' : |x-a| ≤ 2^m := abs_le.mpr ⟨by linarith [hx.1],by linarith [hx.2]⟩
        exact hc ⟨by linarith [abs_nonneg (x-a)],by linarith,by linarith [abs_nonneg (x-a)]⟩
      dsimp [U] at hu
      rw [he,hu,image_empty,measure_empty,zero_add]
end Light.Sharp
