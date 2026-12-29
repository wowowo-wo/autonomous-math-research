import MeanTree.Match

/-! # A bound on row radii for an arbitrary list of sample occurrences -/

namespace MeanTree.Greedy
open Finset
open scoped Classical
noncomputable section

variable {X I : Type} {A T : Finset I} {i j : I}

/-- Sum over ordered, distinct occurrence labels. The sampled values may coincide. -/
def pairs [DecidableEq I] (A : Finset I) (g : I → I → ℝ) : ℝ :=
  ∑ i ∈ A, ∑ j ∈ A.erase i, g i j

private theorem remove [DecidableEq I] (hi : i ∈ A) (g : I → I → ℝ) :
    pairs A g = (∑ k ∈ A.erase i, (g i k + g k i)) + pairs (A.erase i) g := by
  have split (k) (hk : k ∈ A.erase i) :
      ∑ l ∈ A.erase k, g k l = g k i + ∑ l ∈ (A.erase i).erase k, g k l := by
    rw [erase_right_comm (a := i) (b := k)]
    exact (add_sum_erase _ _ (mem_erase.mpr ⟨(mem_erase.mp hk).1.symm,hi⟩)).symm
  unfold pairs
  rw [← add_sum_erase _ _ hi, sum_congr rfl split, sum_add_distrib, sum_add_distrib, add_assoc]

private theorem remove_two [DecidableEq I] (hi : i ∈ A) (hj : j ∈ A.erase i) (g : I → I → ℝ) :
    pairs A g = g i j + g j i +
      (∑ k ∈ (A.erase i).erase j, ((g i k + g k i) + (g j k + g k j))) +
      pairs ((A.erase i).erase j) g := by
  rw [remove hi, ← add_sum_erase _ _ hj, remove hj,
    sum_add_distrib (f := fun k => g i k + g k i) (g := fun k => g j k + g k j)]
  exact (add_assoc _ _ _).symm.trans (congrArg (· + _) (add_assoc _ _ _))

variable [Fintype X] {w R : X → ℝ} {s : Kernel X} {a : I → X} {b : ℝ}

/-- A sampled neighbor in the open ball may prevent the pairing from paying
the radius itself. Its extra charge is the radius of the first endpoint. -/
def bonus (w : X → ℝ) (s : Kernel X) (R : X → ℝ) (x y : X) : ℝ :=
  if Q w s x y < R x then R x else 0

def cost (w : X → ℝ) (s : Kernel X) (R : X → ℝ) (x y : X) : ℝ :=
  (∑ z, w z * charge s x y z) + bonus w s R x y

private def top (w : X → ℝ) (s : Kernel X) (a : I → X) (A : Finset I) :=
  ∑ z, w z * peak s a A z

private theorem local_step (hw : Prob w) (hs : Similar s b) (sub : T ⊆ A)
    (hi : i ∈ A) (hj : j ∈ A)
    (bi : ∀ k ∈ T, s (a i) (a k) ≤ s (a i) (a j))
    (bj : ∀ k ∈ T, s (a j) (a k) ≤ s (a j) (a i)) :
    2 * (Q w s (a i) (a j) + top w s a T) ≤
      2 * top w s a A + (∑ z, w z * charge s (a i) (a j) z) +
        (∑ z, w z * charge s (a j) (a i) z) +
      ∑ k ∈ T, (((∑ z, w z * charge s (a i) (a k) z) +
        (∑ z, w z * charge s (a k) (a i) z)) +
        ((∑ z, w z * charge s (a j) (a k) z) + (∑ z, w z * charge s (a k) (a j) z))) := by
  have h := sum_le_sum (s := univ) fun z _ =>
    mul_le_mul_of_nonneg_left (pair_bound hs sub hi hj bi bj z) (hw.nn z)
  unfold Q top
  rw [← sum_add_distrib, mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
  simp only [← sum_add_distrib]
  rw [sum_comm (s := T), ← sum_add_distrib]
  simpa only [mul_add, mul_left_comm _ (2 : ℝ), mul_sum] using h

private theorem cover (hw : Prob w) (s : Kernel X) (R : X → ℝ) (x y : X) :
    R x ≤ Q w s x y + bonus w s R x y := by
  unfold bonus
  split
  · exact le_add_of_nonneg_left (sum_nonneg fun z _ => mul_nonneg (hw.nn z) (abs_nonneg _))
  · next e => simpa using le_of_not_gt e

private theorem step (hw : Prob w) (hs : Similar s b) (hr : ∀ x, 0 ≤ R x)
    (sub : T ⊆ A) (hi : i ∈ A) (hj : j ∈ A)
    (bi : ∀ k ∈ T, s (a i) (a k) ≤ s (a i) (a j))
    (bj : ∀ k ∈ T, s (a j) (a k) ≤ s (a j) (a i)) :
    R (a i) + R (a j) + 2 * top w s a T ≤
      2 * top w s a A + cost w s R (a i) (a j) + cost w s R (a j) (a i) +
      ∑ k ∈ T, ((cost w s R (a i) (a k) + cost w s R (a k) (a i)) +
        (cost w s R (a j) (a k) + cost w s R (a k) (a j))) := by
  have upper (x y : X) : ∑ z, w z * charge s x y z ≤ cost w s R x y := by
    apply le_add_of_nonneg_right
    unfold bonus
    split
    · exact hr _
    · exact le_rfl
  have all := sum_le_sum (s := T) fun k _ => add_le_add
    (add_le_add (upper (a i) (a k)) (upper (a k) (a i)))
    (add_le_add (upper (a j) (a k)) (upper (a k) (a j)))
  have rev : Q w s (a j) (a i) = Q w s (a i) (a j) :=
    sum_congr rfl fun z _ => congrArg (w z * ·) (abs_sub_comm _ _)
  have h := local_step hw hs sub hi hj bi bj
  have cover' := cover hw s R (a j) (a i)
  rw [rev] at cover'
  unfold cost at *
  linarith only [all, h, cover', cover hw s R (a i) (a j)]

omit [Fintype X] in
private theorem best_pair [DecidableEq I] (s : Kernel X) (a : I → X) (ha : 1 < A.card) :
    ∃ i ∈ A, ∃ j ∈ A.erase i,
      ∀ u ∈ A, ∀ v ∈ A, u ≠ v → s (a u) (a v) ≤ s (a i) (a j) := by
  let E := (A ×ˢ A).filter fun t => t.1 ≠ t.2
  have ne : E.Nonempty := by
    obtain ⟨i,hi,j,hj,ij⟩ := one_lt_card.mp ha
    exact ⟨(i,j), mem_filter.mpr ⟨mem_product.mpr ⟨hi,hj⟩,ij⟩⟩
  obtain ⟨⟨i,j⟩,mem,best⟩ := E.exists_max_image (fun t => s (a t.1) (a t.2)) ne
  obtain ⟨mi,ij⟩ := mem_filter.mp mem
  obtain ⟨hi,hj⟩ := mem_product.mp mi
  exact ⟨i,hi,j,mem_erase.mpr ⟨ij.symm,hj⟩,fun u hu v hv diff =>
    best (u,v) (mem_filter.mpr ⟨mem_product.mpr ⟨hu,hv⟩,diff⟩)⟩

private theorem pairing [DecidableEq I] (hw : Prob w) (hs : Similar s b) (hb : 0 ≤ b)
    (hr : ∀ x, 0 ≤ R x) (rb : ∀ x, R x ≤ b) (a : I → X) (A : Finset I) :
    ∑ i ∈ A, R (a i) ≤ 2 * top w s a A + b + pairs A (fun i j => cost w s R (a i) (a j)) := by
  induction A using Finset.strongInductionOn with
  | _ A ih =>
    by_cases tiny : A.card ≤ 1
    · have bound : ∑ i ∈ A, R (a i) ≤ b := by
        apply (sum_le_card_nsmul A (fun i => R (a i)) b (fun i _ => rb _)).trans
        rw [nsmul_eq_mul]
        exact mul_le_of_le_one_left hb (by exact_mod_cast tiny)
      have ht : 0 ≤ top w s a A :=
        sum_nonneg fun z _ => mul_nonneg (hw.nn z) (peak_nn _ _ _ _)
      have hc (x y : X) : 0 ≤ cost w s R x y := by
        refine add_nonneg (sum_nonneg fun z _ => mul_nonneg (hw.nn z) (charge_nn _ _ _ _)) ?_
        unfold bonus
        split
        · exact hr _
        · exact le_rfl
      exact le_add_of_le_of_nonneg (le_add_of_nonneg_of_le (by positivity) bound)
        (sum_nonneg fun _ _ => sum_nonneg fun _ _ => hc _ _)
    obtain ⟨i,hi,j,hj,best⟩ := best_pair s a (lt_of_not_ge tiny)
    let T := (A.erase i).erase j
    have sub : T ⊆ A := (erase_subset _ _).trans (erase_subset _ _)
    have hj' : j ∈ A := (mem_erase.mp hj).2
    have bi (k) (hk : k ∈ T) : s (a i) (a k) ≤ s (a i) (a j) :=
      best i hi k (sub hk) (mem_erase.mp (mem_erase.mp hk).2).1.symm
    have bj (k) (hk : k ∈ T) : s (a j) (a k) ≤ s (a j) (a i) := by
      rw [hs.symm (a j) (a i)]
      exact best j hj' k (sub hk) (mem_erase.mp hk).1.symm
    have tail := ih T (Finset.ssubset_of_subset_of_ssubset (erase_subset _ _) (erase_ssubset hi))
    have localBound := step hw hs hr sub hi hj' bi bj
    rw [← add_sum_erase _ _ hi, ← add_sum_erase _ _ hj, remove_two hi hj]
    unfold T at *
    linarith only [localBound,tail]

/-- The sum of radii at sample occurrences is controlled by a constant
term and charges indexed by ordered pairs of different occurrences. -/
theorem radii_bound [DecidableEq I] (hw : Prob w) (hs : Similar s b) (hb : 0 ≤ b)
    (hr : ∀ x, 0 ≤ R x) (rb : ∀ x, R x ≤ b) (a : I → X) (A : Finset I) :
    ∑ i ∈ A, R (a i) ≤ 3 * b + pairs A (fun i j => cost w s R (a i) (a j)) := by
  have t : top w s a A ≤ b := by
    have h := sum_le_sum (s := univ) fun z _ =>
      mul_le_mul_of_nonneg_left (peak_le hs a A z) (hw.nn z)
    rwa [← sum_mul, hw.total, one_mul] at h
  linarith only [pairing hw hs hb hr rb a A, t]

end
end MeanTree.Greedy
