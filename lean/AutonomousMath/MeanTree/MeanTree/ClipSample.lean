import MeanTree.Draw

/-! # Sampled similarities and the average triple defect

Each index receives an independent representative. Setting the diagonal
to b makes every defect with repeated indices zero. At three distinct
indices the samples have the full product distribution.
-/

namespace MeanTree
open Finset
open scoped Classical
noncomputable section

variable {X I : Type} [DecidableEq I] {s : Kernel X} {b : ℝ}

def sampled (s : Kernel X) (b : ℝ) (R : I → X) : Kernel I :=
  fun i j => if i = j then b else s (R i) (R j)

def table (s : Kernel X) (R T : I → X) : Kernel I :=
  fun i j => if i = j then s (R i) (T i) else s (R i) (R j)

def over (s : Kernel X) (R T : I → X) (i j : I) : ℝ :=
  if i = j then 0 else max (s (R i) (R j) - s (R i) (T i)) 0

theorem sampled_diag (s : Kernel X) (b : ℝ) (R : I → X) (i : I) :
    sampled s b R i i = b := by simp [sampled]

theorem sampled_similar (hs : Similar s b) (R : I → X) : Similar (sampled s b R) b where
  symm i j := by
    by_cases h : i = j
    · subst j
      rfl
    simp [sampled, h, Ne.symm h, hs.symm (R i) (R j)]
  nn i j := by
    unfold sampled
    split
    · exact (hs.nn (R i) (R j)).trans (hs.le _ _)
    · exact hs.nn _ _
  le i j := by
    unfold sampled
    split
    · exact le_rfl
    · exact hs.le _ _

theorem table_similar (hs : Similar s b) (R T : I → X) : Similar (table s R T) b where
  symm i j := by
    by_cases h : i = j
    · subst j
      rfl
    simp [table, h, Ne.symm h, hs.symm (R i) (R j)]
  nn i j := by unfold table; split <;> exact hs.nn _ _
  le i j := by unfold table; split <;> exact hs.le _ _

omit [DecidableEq I] in
theorem zero_repeated {t : Kernel I} (ht : Similar t b) (hd : ∀ i, t i i = b)
    {i j l : I} (h : i = j ∨ i = l ∨ j = l) : defect t i j l = 0 := by
  rw [defect, max_eq_right]
  apply sub_nonpos.mpr
  rcases h with rfl | rfl | rfl
  · rw [hd]
    exact (min_le_left _ _).trans (ht.le _ _)
  · exact (min_le_right _ _).trans_eq (ht.symm _ _)
  · exact min_le_left _ _

variable [Fintype X] [Fintype I] {m : I → ℝ} {w : X → ℝ} {q : I → X → ℝ}

private theorem sample_triple (hs : Similar s b) (hq : ∀ i, Prob (q i))
    (i j l : I) :
    (∑ R, law q R * defect (sampled s b R) i j l) ≤
      ∑ x, q i x * ∑ y, q j y * ∑ z, q l z * defect s x y z := by
  by_cases rep : i = j ∨ i = l ∨ j = l
  · have zero (R : I → X) : defect (sampled s b R) i j l = 0 :=
      zero_repeated (sampled_similar hs R) (sampled_diag s b R) rep
    simp only [zero, mul_zero, sum_const_zero]
    exact sum_nonneg fun x _ => mul_nonneg ((hq _).nn _)
      (sum_nonneg fun y _ => mul_nonneg ((hq _).nn _)
        (sum_nonneg fun z _ => mul_nonneg ((hq _).nn _) (defect_nn _ _ _ _)))
  obtain ⟨ij,il,jl⟩ := show i ≠ j ∧ i ≠ l ∧ j ≠ l by simpa only [not_or] using rep
  have eq (R : I → X) : defect (sampled s b R) i j l = defect s (R i) (R j) (R l) := by
    simp [defect, sampled, ij, il, jl]
  simp_rw [eq]
  exact (marginal_three hq ij il jl (defect s)).le

private theorem exchange {U V : Type} [Fintype U] [Fintype V] (a : U → ℝ) (b : V → ℝ)
    (g : U → V → ℝ) :
    (∑ i, a i * ∑ j, b j * g i j) = ∑ j, b j * ∑ i, a i * g i j := by
  simp only [mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm _ _ _

omit [DecidableEq I] in
private theorem mixture_three
    (mix : ∀ g : X → ℝ, (∑ i, m i * ∑ x, q i x * g x) = ∑ x, w x * g x)
    (g : X → X → X → ℝ) :
    (∑ i, m i * ∑ j, m j * ∑ l, m l *
      ∑ x, q i x * ∑ y, q j y * ∑ z, q l z * g x y z) =
      ∑ x, w x * ∑ y, w y * ∑ z, w z * g x y z := by
  have inner (i j : I) :
      (∑ l, m l * ∑ x, q i x * ∑ y, q j y * ∑ z, q l z * g x y z) =
        ∑ x, q i x * ∑ y, q j y * ∑ z, w z * g x y z := by
    rw [exchange m (q i)]
    refine sum_congr rfl fun x _ => congrArg (q i x * ·) ?_
    rw [exchange m (q j)]
    exact sum_congr rfl fun y _ => congrArg (q j y * ·) (mix (g x y))
  have middle (i : I) :
      (∑ j, m j * ∑ x, q i x * ∑ y, q j y * ∑ z, w z * g x y z) =
        ∑ x, q i x * ∑ y, w y * ∑ z, w z * g x y z := by
    rw [exchange m (q i)]
    exact sum_congr rfl fun x _ =>
      congrArg (q i x * ·) (mix (fun y => ∑ z, w z * g x y z))
  simp_rw [inner, middle]
  exact mix (fun x => ∑ y, w y * ∑ z, w z * g x y z)

/-- Averaging over all representative choices cannot increase the
ordered triple defect. -/
theorem sampled_hyp (hm : Prob m) (hs : Similar s b) (hq : ∀ i, Prob (q i))
    (mix : ∀ g : X → ℝ, (∑ i, m i * ∑ x, q i x * g x) = ∑ x, w x * g x) :
    (∑ R, law q R * Hyp m (sampled s b R)) ≤ Hyp w s := by
  unfold Hyp
  rw [← mixture_three mix (defect s), exchange (law q) m]
  refine sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (hm.nn i)
  rw [exchange (law q) m]
  refine sum_le_sum fun j _ => mul_le_mul_of_nonneg_left ?_ (hm.nn j)
  rw [exchange (law q) m]
  exact sum_le_sum fun l _ =>
    mul_le_mul_of_nonneg_left (sample_triple hs hq i j l) (hm.nn l)

end
end MeanTree
