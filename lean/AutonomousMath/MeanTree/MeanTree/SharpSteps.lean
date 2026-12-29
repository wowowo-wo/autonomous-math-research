import MeanTree.Hierarchy
import MeanTree.SharpLevels

/-! # Step hierarchy for the zero-defect example -/

namespace MeanTree.Examples

open Finset
open scoped Classical
noncomputable section

variable {m : ℕ} {b : ℝ}

theorem few_of_hierarchy {X I : Type} (f : X → I) {t : Kernel I}
    {V : Finset (Set I × ℝ)} (rep : Represents t V) (size : V.card ≤ m) :
    FewValues (fun x y => t (f x) (f y)) m := by
  intro x
  refine ⟨V.image Prod.snd, card_image_le.trans size, ?_⟩
  intro y _
  obtain ⟨p,h,_,_,e,_⟩ := rep.pair (f x) (f y)
  exact mem_image.mpr ⟨p,h,e⟩

private theorem chain_size {h : Fin m → ℝ} {t : Kernel (Fin m)}
    (sim : Similar t b) (ul : Ultra t) (formula : ∀ i j, t i j = min (h i) (h j)) :
    (nodes t univ).card ≤ m := by
  have subset : nodes t univ ⊆ univ.image (fun i => node t i i) := by
    intro p hp
    obtain ⟨⟨i,j⟩,_,rfl⟩ := mem_image.mp hp
    rcases le_total (h i) (h j) with a | a
    · have e : t i i = t i j := by rw [formula, formula, min_self, min_eq_left a]
      exact mem_image.mpr ⟨i,mem_univ i,node_eq sim ul e (node_self ul i i) (node_self ul i j)⟩
    · have e : t j j = t i j := by rw [formula, formula, min_self, min_eq_right a]
      exact mem_image.mpr ⟨j,mem_univ j,node_eq sim ul e (node_self ul j j) (node_other t i j)⟩
  exact (card_le_card subset).trans (card_image_le.trans (by simp))

/-- Round two consecutive low grid heights to their upper endpoint,
and keep all top heights fixed. -/
theorem stairs_upper (hm : 0 < m) (hb : 0 ≤ b) {w : Paired (2*m) → ℝ} (hw : Prob w) :
    ∃ f : Paired (2*m) → Fin m, ∃ t : Kernel (Fin m), ∃ V : Finset (Set (Fin m) × ℝ),
      Similar t b ∧ Ultra t ∧ Represents t V ∧ V.card ≤ m ∧
      loss w (stairs b) (fun x y => t (f x) (f y)) ≤ b/(2*m) := by
  let d : ℝ := b/(2*m)
  have nn : 0 ≤ d := by unfold d; positivity
  have top : 2*(m:ℝ)*d = b := by unfold d; field_simp
  let f : Paired (2*m) → Fin m :=
    fun x => if x.2 then ⟨m-1,by omega⟩ else ⟨x.1.val / 2,by omega⟩
  let h (i : Fin m) := 2*((i.val:ℝ)+1)*d
  let t : Kernel (Fin m) := fun i j => min (h i) (h j)
  have sim : Similar t b := by
    have hp (i : Fin m) : 0 ≤ h i := by unfold h; positivity
    refine ⟨fun _ _ => min_comm _ _, fun i j => le_min (hp i) (hp j), ?_⟩
    intro i j
    have hi : (i.val:ℝ)+1 ≤ m := by exact_mod_cast i.isLt
    exact (min_le_left (h i) (h j)).trans ((mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hi (by norm_num : (0:ℝ) ≤ 2)) nn).trans_eq top)
  have ul : Ultra t := fun i j k =>
    le_min ((min_le_left _ _).trans (min_le_left _ _))
      ((min_le_right _ _).trans (min_le_left _ _))
  refine ⟨f,t,nodes t univ,sim,ul,represented sim ul,chain_size (h := h) sim ul (fun _ _ => rfl),?_⟩
  have bounds (x : Paired (2*m)) : height b x ≤ h (f x) ∧ h (f x) ≤ height b x + d := by
    rcases x with ⟨i,c⟩
    cases c
    · have low : (i.val:ℝ)+1 ≤ 2*((↑(i.val/2):ℝ)+1) := by
        exact_mod_cast (show i.val+1 ≤ 2*(i.val/2+1) by omega)
      have high : 2*((↑(i.val/2):ℝ)+1) ≤ (i.val:ℝ)+1+1 := by
        exact_mod_cast (show 2*(i.val/2+1) ≤ i.val+1+1 by omega)
      refine ⟨mul_le_mul_of_nonneg_right low nn, ?_⟩
      exact (mul_le_mul_of_nonneg_right high nn).trans_eq (by rw [add_mul _ 1,one_mul]; rfl)
    have k : (↑(m-1):ℝ)+1 = m := by exact_mod_cast (show m-1+1 = m by omega)
    simp only [height, h, f, ite_true, k, top]
    exact ⟨le_rfl, le_add_of_nonneg_right nn⟩
  have err (x y : Paired (2*m)) : |stairs b x y - t (f x) (f y)| ≤ d := by
    have h₁ : stairs b x y ≤ t (f x) (f y) := min_le_min (bounds x).1 (bounds y).1
    have h₂ := min_le_min (bounds x).2 (bounds y).2
    rw [min_add_add_right] at h₂
    rw [abs_of_nonpos (sub_nonpos.mpr h₁)]
    change t (f x) (f y) ≤ stairs b x y + d at h₂
    linarith only [h₂]
  calc
    _ ≤ ∑ x, w x * ∑ y, w y * d :=
      sum_le_sum fun x _ => mul_le_mul_of_nonneg_left
        (sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (err x y) (hw.nn y)) (hw.nn x)
    _ = _ := by rw [← sum_mul, hw.total, one_mul, ← sum_mul, hw.total, one_mul]

theorem stairs_sharp (m : ℕ) (hm : 0 < m) (hb : 0 ≤ b) :
    Prob (uniform (Paired (2*m))) ∧ Similar (stairs (m := m) b) b ∧
    Ultra (stairs (m := m) b) ∧ Hyp (uniform (Paired (2*m))) (stairs b) = 0 ∧
    (∀ t : Kernel (Paired (2*m)), FewValues t m → (∀ x y, t x y = t y x) →
      b/(16*m) ≤ loss (uniform _) (stairs b) t) ∧
    ∃ f : Paired (2*m) → Fin m, ∃ t : Kernel (Fin m), ∃ V : Finset (Set (Fin m) × ℝ),
      Similar t b ∧ Ultra t ∧ Represents t V ∧ V.card ≤ m ∧
      loss (uniform _) (stairs b) (fun x y => t (f x) (f y)) ≤ b/(2*m) := by
  have hw : Prob (uniform (Paired (2*m))) := uniform_prob (by simp [Paired, hm])
  exact ⟨hw, stairs_similar hb, stairs_ultra, stairs_hyp _ _, fun _ => stairs_lower_symm hm hb,
    stairs_upper hm hb hw⟩

end
end MeanTree.Examples
