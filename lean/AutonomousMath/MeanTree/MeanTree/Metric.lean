import MeanTree.MetricCore

/-! # Two distance estimates from a similarity fit

An ultrametric fit can be separated off the diagonal at no extra cost.
For the tree estimate we return a pseudometric with the four-point
property and a root at one of the original labels.
-/

namespace MeanTree
open Finset
open scoped Classical
noncomputable section

variable {X : Type} {s t d : Kernel X} {D : ℝ}

def complement (D : ℝ) (d : Kernel X) : Kernel X := fun x y => D - d x y

theorem BoundedMetric.complement_similar (hd : BoundedMetric d D) :
    Similar (complement D d) D where
  symm x y := by rw [complement, complement, hd.symm]
  nn x y := sub_nonneg.mpr (hd.le x y)
  le x y := sub_le_self _ (hd.nn x y)

theorem BoundedMetric.product_similar (hd : BoundedMetric d D) (r : X) :
    Similar (productAt d r) D where
  symm x y := by unfold productAt; rw [add_comm, hd.symm x y]
  nn x y := div_nonneg (sub_nonneg.mpr (hd.tri x y r)) (by norm_num)
  le x y := by unfold productAt; linarith [hd.le x r, hd.le y r, hd.nn x y]

theorem BoundedMetric.product_dom (hd : BoundedMetric d D) (r : X) :
    Dominated (productAt d r) := by
  intro x y
  unfold productAt
  rw [hd.diag x]
  linarith [hd.tri y r x, hd.symm y x, hd.symm r x]

/-- A tree distance with possible identifications of labels. -/
structure TreePseudo (d : Kernel X) : Prop where
  symm : ∀ x y, d x y = d y x
  diag : ∀ x, d x x = 0
  nn : ∀ x y, 0 ≤ d x y
  tri : ∀ x y z, d x y ≤ d x z + d y z
  four : FourPoint d

def attachment (s : Kernel X) : Kernel X := fun x y => s x x + s y y - 2 * s x y

theorem tree_attachment (hs : Similar s D) (ul : Ultra s) (dom : Dominated s) :
    TreePseudo (attachment s) where
  symm x y := by unfold attachment; rw [add_comm, hs.symm x y]
  diag x := by unfold attachment; ring
  nn x y := by unfold attachment; linarith [dom x y, dom y x, hs.symm x y]
  tri x y z := by
    unfold attachment
    have m := ul x y z
    rcases le_total (s x z) (s y z) with h | h
    · rw [min_eq_left h] at m
      linarith [dom z y, hs.symm y z]
    rw [min_eq_right h] at m
    linarith [dom z x, hs.symm x z]
  four := by
    have u : IsUltrametric (fun x y => -s x y) := fun x y z => by
      rw [max_neg_neg]
      exact neg_le_neg (ul x y z)
    intro x y z r
    have m := u.four (fun a b => congrArg Neg.neg (hs.symm a b)) x y z r
    unfold attachment
    rcases le_max_iff.mp m with h|h
    · exact le_max_of_le_left (by linarith)
    exact le_max_of_le_right (by linarith)

variable [Fintype X] {w : X → ℝ}

private theorem separation (hd : BoundedMetric d D) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ x y, x ≠ y → ε ≤ d x y := by
  let T := univ.filter (fun p : X × X => p.1 ≠ p.2)
  by_cases ne : T.Nonempty
  · obtain ⟨⟨x,y⟩, h, best⟩ := T.exists_min_image (fun p => d p.1 p.2) ne
    exact ⟨d x y, hd.pos (mem_filter.mp h).2, fun a b ab =>
      best (a,b) (mem_filter.mpr ⟨mem_univ _, ab⟩)⟩
  exact ⟨1, one_pos, fun a b ab => (ne ⟨(a,b), mem_filter.mpr ⟨mem_univ _,ab⟩⟩).elim⟩

theorem make_positive (hd : BoundedMetric d D) (hw : ∀ x, 0 ≤ w x)
    (ht : Similar t D) (ul : Ultra t) :
    ∃ e, BoundedMetric e D ∧ IsUltrametric e ∧
      loss w d e ≤ loss w (complement D d) t := by
  obtain ⟨ε, ep, low⟩ := separation hd
  let e : Kernel X := fun x y => if x = y then 0 else max ε (D - t x y)
  have diag (x) : e x x = 0 := by simp [e]
  have nn (x y) : 0 ≤ e x y := by
    unfold e
    split
    · exact le_rfl
    exact ep.le.trans (le_max_left _ _)
  have symm (x y) : e x y = e y x := by
    by_cases h : x = y
    · rw [h]
    simp only [e, ite_eq_right h, ite_eq_right (Ne.symm h), ht.symm x y]
  have ultra : IsUltrametric e := by
    intro x y z
    by_cases h : x = y
    · subst y
      rw [diag, max_self]
      exact nn _ _
    by_cases a : x = z
    · subst z
      rw [symm y x]
      exact le_max_right _ _
    by_cases b : y = z
    · subst z
      exact le_max_left _ _
    simp only [e, ite_eq_right h, ite_eq_right a, ite_eq_right b]
    apply max_le
    · exact (le_max_left _ _).trans (le_max_left _ _)
    have q := sub_le_sub_left (ul x y z) D
    rw [← max_sub_sub_left] at q
    exact q.trans (max_le_max (le_max_right _ _) (le_max_right _ _))
  refine ⟨e, ⟨⟨symm, nn, ?_⟩, diag, ?_, ?_⟩, ultra, ?_⟩
  · intro x y
    by_cases h : x = y
    · subst y
      rw [diag, ← hd.diag x]
      exact hd.le _ _
    rw [show e x y = max ε (D - t x y) from ite_eq_right h]
    exact max_le ((low x y h).trans (hd.le _ _)) (sub_le_self _ (ht.nn _ _))
  · intro x y h
    rw [show e x y = max ε (D - t x y) from ite_eq_right h]
    exact ep.trans_le (le_max_left _ _)
  · intro x y z
    exact (ultra x y z).trans (max_le (le_add_of_nonneg_right (nn _ _))
      (le_add_of_nonneg_left (nn _ _)))
  refine sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (sum_le_sum fun y _ =>
    mul_le_mul_of_nonneg_left ?_ (hw y)) (hw x)
  by_cases h : x = y
  · subst y
    rw [diag, hd.diag, sub_self, abs_zero]
    exact abs_nonneg _
  rw [show e x y = max ε (D - t x y) from ite_eq_right h,
    show complement D d x y - t x y = - (d x y - (D - t x y)) by unfold complement; ring,
    abs_neg]
  rcases le_total ε (D - t x y) with l|l
  · rw [max_eq_right l]
  rw [max_eq_left l, abs_of_nonneg (sub_nonneg.mpr (low x y h)),
    abs_of_nonneg (sub_nonneg.mpr (l.trans (low x y h)))]
  linarith

/-- No error term is needed to turn the pseudoultrametric into an ultrametric,
including when the defect vanishes or some labels have mass zero. -/
theorem ultrametric_fit (hw : Prob w) (hd : BoundedMetric d D)
    (fit : ∃ t, Similar t D ∧ Ultra t ∧ loss w (complement D d) t ≤
      198 * Real.sqrt (D * Hyp w (complement D d))) :
    ∃ e, BoundedMetric e D ∧ IsUltrametric e ∧
      loss w d e ≤ 198 * Real.sqrt (D * (U w d / 3)) := by
  obtain ⟨t, ht, ul, b⟩ := fit
  obtain ⟨e, he, ue, good⟩ := make_positive hd hw.nn ht ul
  refine ⟨e, he, ue, good.trans ?_⟩
  rw [triangle_average hd.symm w D, mul_div_cancel_left₀ _ (by norm_num : (3:ℝ) ≠ 0)]
  exact b

theorem restore_root (w : X → ℝ) (hd : BoundedMetric d D) (r : X) {u : Kernel X}
    (hu : Similar u D) (ul : Ultra u) (dom : Dominated u)
    (diag : ∀ x, u x x = productAt d r x x) :
    ∃ e, TreePseudo e ∧ (∀ x, e x r = d x r) ∧
      Similar (productAt e r) D ∧ Ultra (productAt e r) ∧
      loss w d e = 2 * loss w (productAt d r) u := by
  have height (x) : u x x = d x r := by rw [diag, productAt, hd.diag]; ring
  have fixed (x) : attachment u x r = d x r := by
    have zr : u r r = 0 := (height r).trans (hd.diag _)
    have eq : u x r = 0 := le_antisymm
      (((hu.symm x r).le.trans (dom r x)).trans_eq zr) (hu.nn _ _)
    rw [attachment, height x, zr, eq]
    ring
  have back : productAt (attachment u) r = u := by
    funext x y
    rw [productAt, fixed, fixed, attachment, height, height]
    ring
  refine ⟨attachment u, tree_attachment hu ul dom, fixed, back.symm ▸ hu, back.symm ▸ ul, ?_⟩
  have eq : loss w d (attachment u) = 2 * loss w (productAt d r) u := by
    have err (x y) : |d x y - attachment u x y| = 2 * |productAt d r x y - u x y| := by
      rw [show d x y - attachment u x y = - (2 * (productAt d r x y - u x y)) by
        rw [attachment, height, height, productAt]; ring, abs_neg, abs_mul,
        abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
    simp only [loss, err, mul_sum]
    refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
    ring
  exact eq

theorem tree_fit_at (hw : Prob w) (hd : BoundedMetric d D) (r : X)
    (fit : ∃ t, Similar t D ∧ Ultra t ∧ loss w (productAt d r) t ≤
      198 * Real.sqrt (D * Hyp w (productAt d r))) :
    ∃ e, TreePseudo e ∧ (∀ x, e x r = d x r) ∧
      Similar (productAt e r) D ∧ Ultra (productAt e r) ∧
      loss w d e ≤ 396 * Real.sqrt (D * Hyp w (productAt d r)) := by
  obtain ⟨u, hu, ul, dom, diag, b⟩ := fit_heights hw (hd.product_similar r) (hd.product_dom r) fit
  obtain ⟨e,he,fix,sim,ult,eq⟩ := restore_root w hd r hu ul dom diag
  refine ⟨e,he,fix,sim,ult,?_⟩
  linarith only [eq,b]

theorem tree_fit (hw : Prob w) (hd : BoundedMetric d D)
    (fit : ∀ r, ∃ t, Similar t D ∧ Ultra t ∧ loss w (productAt d r) t ≤
      198 * Real.sqrt (D * Hyp w (productAt d r))) :
    ∃ r e, TreePseudo e ∧ (∀ x, e x r = d x r) ∧
      Similar (productAt e r) D ∧ Ultra (productAt e r) ∧
      loss w d e ≤ 396 * Real.sqrt (D * (A w d / 3)) := by
  obtain ⟨r, best⟩ := best_root hw hd.symm
  obtain ⟨e, he, fx, hs, u, b⟩ := tree_fit_at hw hd r (fit r)
  have dp := (hd.nn r r).trans (hd.le _ _)
  exact ⟨r, e, he, fx, hs, u, b.trans (mul_le_mul_of_nonneg_left
    (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left best dp)) (by norm_num))⟩

end
end MeanTree
