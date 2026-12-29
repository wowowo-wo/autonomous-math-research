import MeanTree.Linear
import MeanTree.SharpMetric
import Mathlib.Algebra.BigOperators.Fin

/-! # Sharp coefficients for the two linear estimates -/
namespace MeanTree.Examples
open Finset
open scoped Classical
noncomputable section

def triple (i j : Fin 3) : ℝ := if i = j then 0 else
  if i + j = 1 then 2 else 1

theorem triple_metric : BoundedMetric triple 2 := by
  have nn (i j) : 0 ≤ triple i j := by unfold triple; split_ifs <;> norm_num
  have hi (i j) : triple i j ≤ 2 := by unfold triple; split_ifs <;> norm_num
  have low (i j) (h : i ≠ j) : 1 ≤ triple i j := by
    unfold triple
    rw [ite_eq_right h]
    split <;> norm_num
  have sy (i j) : triple i j = triple j i := by
    by_cases h : i = j
    · rw [h]
    simp only [triple,h,Ne.symm h,↓reduceIte, add_comm]
  refine ⟨⟨sy,nn,hi⟩,fun i => by simp [triple],
    fun {i j} h => zero_lt_one.trans_le (low i j h),?_⟩
  · intro i j z
    by_cases a : i = z
    · subst z
      rw [sy j i]
      exact le_add_of_nonneg_left (nn _ _)
    by_cases a' : j = z
    · subst z
      exact le_add_of_nonneg_right (nn _ _)
    linarith [low i z a, low j z a', hi i j]

theorem triple_gap : U (fun _ => 1) triple = 6 := by
  norm_num [U, triMean, Fin.sum_univ_succ, triangleGap, gap, triple, max_def]

theorem triple_lower {e : Kernel (Fin 3)} (sy : ∀ i j, e i j = e j i) (ul : IsUltrametric e) :
    U (fun _ => 1) triple ≤ 3 * loss (fun _ => 1) triple e := by
  rw [triple_gap]
  have h := ul 0 1 2
  have h1 := le_abs_self (2 - e 0 1)
  have h2 := neg_le_abs (1 - e 0 2)
  have h3 := neg_le_abs (1 - e 1 2)
  have h4 := abs_nonneg (1 - e 0 2)
  have h5 := abs_nonneg (1 - e 1 2)
  have h6 := abs_nonneg (e 0 0)
  have h7 := abs_nonneg (e 1 1)
  have h8 := abs_nonneg (e 2 2)
  norm_num [loss, Fin.sum_univ_succ, triple, sy 1 0, sy 2 0, sy 2 1]
  rcases le_max_iff.mp h with h|h <;> linarith

theorem fixed_root_sharp :
    ∃ r : Cycles 1, 0 < triMean (uniform _) (quartetGap (cycle 1) r) ∧
      ∀ e : Kernel (Cycles 1), TreePseudo e →
        2 * 4 * triMean (uniform _) (quartetGap (cycle 1) r) ≤
          3 * loss (uniform _) (cycle 1) e := by
  let w := uniform (Cycles 1)
  let d : Kernel (Cycles 1) := cycle 1
  have hd : BoundedMetric d 2 := by simpa [d] using cycle_metric (m := 1) (b := 1) one_pos
  have hw : Prob w := uniform_prob (by rw [card_cycles]; norm_num)
  obtain ⟨r,hr⟩ := best_root hw hd.symm
  have eq : triMean w (quartetGap d r) = 3 * Hyp w (productAt d r) := by
    rw [← cyclic_defect]
    congr 1
    funext x y z
    simp only [prod_defect d hd.symm, quartetGap, gap, add_div]
  have aa : A w d = 3/32 := by
    unfold w d
    rw [cycle_A one_pos one_pos]
    norm_num
  have low (e : Kernel (Cycles 1)) (he : TreePseudo e) : 1/4 ≤ loss w d e := by
    simpa [w,d] using cycle_lower (b := 1) one_pos one_pos he.symm he.four
  have mw (x) : 1 ≤ 4 * w x := by norm_num [w,uniform,card_cycles]
  obtain ⟨e,he,_,fit⟩ := linear_tree hd hw.nn (by norm_num : (0:ℝ) ≤ 4) mw r
  refine ⟨r,?_,?_⟩
  · change 0 < triMean w (quartetGap d r)
    linarith only [fit,low e he]
  · intro t ht
    change 2 * 4 * triMean w (quartetGap d r) ≤ 3 * loss w d t
    linarith only [eq,hr,aa,low t ht]

end
end MeanTree.Examples
