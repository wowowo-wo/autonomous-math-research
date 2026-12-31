import Light.SharpTree
import Light.RadialLength

namespace Light.Sharp
open Set MeasureTheory Metric
open scoped ENNReal
variable {X : Type*} [MetricSpace X]

def Respects (S : Set P) (F : P → X) : Prop :=
  ∀ {a b : ℝ} {f : ℝ → ℝ}, LipschitzWith 1 f → strip a b f ⊆ S →
    LipschitzOnWith 1 (fun x => F (x,f x)) (Icc a b)

theorem Respects.mono {S T : Set P} {F : P → X} (h : Respects S F)
    (ht : T ⊆ S) : Respects T F := fun hf hs => h hf (hs.trans ht)

theorem compact_image (m : ℕ) (a : ℝ) {F : P → X} (h : Respects (tree m a) F) :
    IsCompact (F '' tree m a) := by
  induction m generalizing a with
  | zero =>
    rw [tree] at h ⊢
    rw [strip,image_image]
    exact isCompact_Icc.image_of_continuousOn (h lip_flat Subset.rfl).continuousOn
  | succ m ih =>
    rw [tree] at h ⊢
    rw [image_union,image_union]
    refine IsCompact.union (IsCompact.union ?_ (ih _ (h.mono
      (subset_union_right.trans subset_union_left)))) (ih _ (h.mono subset_union_right))
    rw [strip,image_image]
    exact isCompact_Icc.image_of_continuousOn
      (h (lip_tent _ _) (subset_union_left.trans subset_union_left)).continuousOn

theorem vol_split {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c)
    {W : Set ℝ} (hW : MeasurableSet W) :
    volume (Icc a b ∩ W) + volume (Icc b c ∩ W) = volume (Icc a c ∩ W) := by
  have he : volume ((Icc a b ∩ W) ∩ (Icc b c ∩ W)) = 0 := by
    apply measure_mono_null _ (measure_singleton b)
    intro x hx
    exact le_antisymm hx.1.1.2 hx.2.1.1
  rw [← measure_union_add_inter _ (measurableSet_Icc.inter hW),he,add_zero,
    ← union_inter_distrib_right,Icc_union_Icc_eq_Icc hab hbc]

variable [MeasurableSpace X] [BorelSpace X]

theorem strip_length {F : P → X} {a b : ℝ} {f : ℝ → ℝ} (W : Set ℝ)
    (h : LipschitzOnWith 1 (fun x => F (x,f x)) (Icc a b)) :
    Measure.hausdorffMeasure 1 (F '' (strip a b f ∩ Prod.fst ⁻¹' W)) ≤
      volume (Icc a b ∩ W) := by
  have hh := (h.mono (inter_subset_left (t := W))).hausdorffMeasure_image_le
    (show (0:ℝ) ≤ 1 by norm_num)
  rw [hausdorffMeasure_real] at hh
  refine le_trans (measure_mono ?_) (by simpa using hh :
    Measure.hausdorffMeasure 1 ((fun x => F (x,f x)) '' (Icc a b ∩ W)) ≤ _)
  rintro _ ⟨p,⟨⟨x,hx,rfl⟩,hw⟩,rfl⟩
  exact ⟨x,⟨hx,hw⟩,rfl⟩

theorem tree_length (m : ℕ) (a : ℝ) {F : P → X} (h : Respects (tree m a) F)
    {W : Set ℝ} (hw : MeasurableSet W) :
    Measure.hausdorffMeasure 1 (F '' (tree m a ∩ Prod.fst ⁻¹' W)) ≤
      ((m:ℝ≥0∞)+1) * volume (Icc (a-2^m) (a+2^m) ∩ W) := by
  induction m generalizing a with
  | zero =>
    rw [tree] at h ⊢
    simpa using strip_length W (h lip_flat Subset.rfl)
  | succ m ih =>
    rw [tree] at h ⊢
    have hl := ih (a-2^m) (h.mono (subset_union_right.trans subset_union_left))
    have hr := ih (a+2^m) (h.mono subset_union_right)
    have ht := strip_length W (h (lip_tent _ _) (subset_union_left.trans subset_union_left))
    have hn := pow_pos (show (0:ℝ)<2 by norm_num) m
    rw [show a-2^m-2^m = a-2^(m+1) by rw [pow_succ];ring,sub_add_cancel] at hl
    rw [show a+2^m+2^m = a+2^(m+1) by rw [pow_succ];ring,add_sub_cancel_right] at hr
    have htr : _ ≤ volume (Icc (a-2^(m+1)) (a+2^(m+1)) ∩ W) := ht.trans (measure_mono (inter_subset_inter
      (Icc_subset_Icc (by rw [pow_succ];linarith) (by rw [pow_succ];linarith)) (Subset.rfl : W ⊆ W)))
    rw [union_inter_distrib_right,union_inter_distrib_right,image_union,image_union]
    apply le_trans (measure_union_le _ _)
    apply le_trans (add_le_add (le_trans (measure_union_le _ _) (add_le_add htr hl)) hr)
    rw [add_assoc,← mul_add,vol_split (by rw [pow_succ];linarith) (by rw [pow_succ];linarith) hw,
      Nat.cast_succ,add_mul ((m:ℝ≥0∞)+1) 1,one_mul,add_comm]
end Light.Sharp
