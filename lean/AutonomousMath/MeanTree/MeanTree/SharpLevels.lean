import MeanTree.Sharp

/-! # A finite lower bound on the number of levels

The approximation may choose a different collection of levels for each row.
The diagonal is unrestricted.
-/

namespace MeanTree.Examples

open Finset
open scoped Classical
noncomputable section

variable {m : ℕ} {b : ℝ} {X : Type}

def FewValues (t : Kernel X) (m : ℕ) : Prop :=
  ∀ x, ∃ B : Finset ℝ, B.card ≤ m ∧ ∀ y, y ≠ x → t x y ∈ B

theorem few_of_cells {I : Type} [Fintype I] (f : X → I) (g : Kernel I)
    (size : Fintype.card I ≤ m) : FewValues (fun x y => g (f x) (f y)) m := by
  intro x
  refine ⟨univ.image (g (f x)), card_image_le.trans (by simpa using size), ?_⟩
  exact fun y _ => mem_image_of_mem _ (mem_univ (f y))

def grid (b : ℝ) (i : Fin (2*m)) : ℝ := ((i.val : ℝ) + 1) * (b / (2*m))

def height (b : ℝ) (x : Paired (2*m)) : ℝ := if x.2 then b else grid b x.1

def stairs (b : ℝ) : Kernel (Paired (2*m)) := fun x y => min (height b x) (height b y)

private theorem grid_le (hb : 0 ≤ b) (i : Fin (2*m)) : grid b i ≤ b := by
  have h : (i.val:ℝ) + 1 ≤ 2*m := by exact_mod_cast i.isLt
  have hm : 0 < (m:ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) i.val]
  unfold grid
  exact (mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ b / (2*m))).trans_eq (by field_simp)

theorem stairs_similar (hb : 0 ≤ b) : Similar (stairs (m := m) b) b where
  symm x y := min_comm _ _
  nn x y := by
    have pos (z : Paired (2*m)) : 0 ≤ height b z := by
      unfold height grid
      split <;> positivity
    exact le_min (pos x) (pos y)
  le x y := by
    apply (min_le_left _ _).trans
    unfold height
    split
    · exact le_rfl
    exact grid_le hb _

theorem stairs_ultra : Ultra (stairs (m := m) b) := by
  intro x y z
  exact le_min ((min_le_left _ _).trans (min_le_left _ _))
    ((min_le_right _ _).trans (min_le_left _ _))

theorem stairs_hyp (b : ℝ) (w : Paired (2*m) → ℝ) : Hyp w (stairs b) = 0 := by
  have h (x y z : Paired (2*m)) : defect (stairs b) x y z = 0 :=
    max_eq_right (sub_nonpos.mpr (stairs_ultra x y z))
  simp [Hyp, h]

private theorem quantize (hm : 0 < m) (hb : 0 ≤ b) (g : Fin (2*m) → ℝ)
    (B : Finset ℝ) (size : B.card ≤ m) (range : ∀ i, g i ∈ B) :
    b/4 ≤ ∑ j, |grid b j - g j| := by
  let γ : ℝ := b / (2*m) / 2
  have γ0 : 0 ≤ γ := by unfold γ; positivity
  let G := univ.filter fun j => |grid b j - g j| < γ
  have lt (i j : Fin (2*m)) (hi : i ∈ G) (hj : j ∈ G) (ij : i < j) : g i ≠ g j := by
    have left := (abs_lt.mp (mem_filter.mp hi).2).1
    have right := (abs_lt.mp (mem_filter.mp hj).2).2
    have sep : (i.val:ℝ) + 1 ≤ j.val := by exact_mod_cast (show i.val + 1 ≤ j.val from ij)
    have e := mul_le_mul_of_nonneg_right sep (by positivity : 0 ≤ b/(2*m))
    intro eq
    unfold grid γ at left right
    rw [eq] at left
    linarith only [e, left, right]
  have small : G.card ≤ m := by
    refine (card_le_card_of_injOn g (fun i _ => range i) ?_).trans size
    intro i hi j hj eq
    rcases lt_trichotomy i j with l|r|l
    · exact (lt i j hi hj l eq).elim
    · exact r
    · exact (lt j i hj hi l eq.symm).elim
  have large : m ≤ (univ \ G).card := by
    have c := card_sdiff_add_card_eq_card (subset_univ G)
    rw [card_univ, Fintype.card_fin] at c
    omega
  calc
    b/4 = (m:ℝ) * γ := by unfold γ; field_simp; ring
    _ ≤ ∑ _j ∈ univ \ G, γ := by
      rw [sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast large) γ0
    _ ≤ ∑ j ∈ univ \ G, |grid b j - g j| := by
      refine sum_le_sum fun j hj => le_of_not_gt fun h => ?_
      exact (mem_sdiff.mp hj).2 (mem_filter.mpr ⟨mem_univ _, h⟩)
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => abs_nonneg _)

private theorem high_low (hm : 0 < m) (hb : 0 ≤ b) {t : Kernel (Paired (2*m))}
    (ht : FewValues t m) :
    (m:ℝ)*b/2 ≤ ∑ i, ∑ j, |stairs b (i,true) (j,false) - t (i,true) (j,false)| := by
  have h (i : Fin (2*m)) : b/4 ≤ ∑ j, |stairs b (i,true) (j,false) - t (i,true) (j,false)| := by
    obtain ⟨B, size, range⟩ := ht (i,true)
    have he (j : Fin (2*m)) : stairs b (i,true) (j,false) = grid b j :=
      min_eq_right (grid_le hb j)
    simp only [he]
    exact quantize hm hb _ B size (fun j => range (j,false) (by simp))
  apply le_trans _ (sum_le_sum (fun i _ => h i))
  simp only [sum_const, card_univ, Fintype.card_fin, Nat.cast_mul, Nat.cast_ofNat, nsmul_eq_mul]
  exact le_of_eq (by ring)

private theorem block_loss {t : Kernel (Paired (2*m))} :
    (∑ i, ∑ j, |stairs b (i,true) (j,false) - t (i,true) (j,false)|) +
    (∑ i, ∑ j, |stairs b (i,false) (j,true) - t (i,false) (j,true)|) ≤
    ∑ x, ∑ y, |stairs b x y - t x y| := by
  rw [← sum_add_distrib, Fintype.sum_prod_type]
  refine sum_le_sum fun i _ => ?_
  simp only [Fintype.sum_bool, Fintype.sum_prod_type]
  exact add_le_add (sum_le_sum fun j _ => le_add_of_nonneg_left (abs_nonneg _))
    (sum_le_sum fun j _ => le_add_of_nonneg_right (abs_nonneg _))

theorem stairs_lower (hm : 0 < m) (hb : 0 ≤ b) {t : Kernel (Paired (2*m))}
    (ht : FewValues t m) : b/(32*m) ≤ loss (uniform _) (stairs b) t := by
  rw [uniform_loss]
  have h := le_trans (le_add_of_le_of_nonneg (high_low hm hb ht)
    (sum_nonneg fun _ _ => sum_nonneg fun _ _ => abs_nonneg _)) block_loss
  apply le_trans _ (div_le_div_of_nonneg_right h (sq_nonneg _))
  simp only [Paired, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool,
    Nat.cast_mul, Nat.cast_ofNat]
  exact le_of_eq (by field_simp; ring)

theorem stairs_lower_symm (hm : 0 < m) (hb : 0 ≤ b) {t : Kernel (Paired (2*m))}
    (ht : FewValues t m) (sym : ∀ x y, t x y = t y x) :
    b/(16*m) ≤ loss (uniform _) (stairs b) t := by
  rw [uniform_loss]
  have l := high_low hm hb ht
  have r : (m:ℝ)*b/2 ≤ ∑ i, ∑ j, |stairs b (i,false) (j,true) - t (i,false) (j,true)| := by
    rw [sum_comm]
    simpa only [(stairs_similar (m := m) hb).symm (_, false) (_, true),
      sym (_, false) (_, true)] using l
  have h := (add_le_add l r).trans block_loss
  apply le_trans _ (div_le_div_of_nonneg_right h (sq_nonneg _))
  simp only [Paired, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool,
    Nat.cast_mul, Nat.cast_ofNat]
  exact le_of_eq (by field_simp; ring)

end
end MeanTree.Examples
