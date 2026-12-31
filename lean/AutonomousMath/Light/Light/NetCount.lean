import Light.TwinEdges
import Mathlib.Data.Set.Card.Arithmetic

namespace Light.Twin
open Set

theorem count_union {α β : Type*} {S : Set α} (hf : S.Finite) (f : α → Set β)
    (m : ℕ) (h : ∀ i ∈ S, (f i).ncard ≤ m) : (⋃ i ∈ S, f i).ncard ≤ S.ncard * m := by
  classical
  have hc : (⋃ i ∈ S, f i).ncard ≤ ∑ i ∈ hf.toFinset, (f i).ncard := by
    simpa using hf.toFinset.set_ncard_biUnion_le f
  refine hc.trans ?_
  calc
    _ ≤ ∑ _i ∈ hf.toFinset, m :=
      Finset.sum_le_sum fun i hi => h i (by simpa using hi)
    _ = _ := by rw [Finset.sum_const,smul_eq_mul,ncard_eq_toFinset_card S hf]

theorem count_Iio (n : ℕ) : (Iio n).ncard = n := by
  have he : Iio n = (Finset.range n : Set ℕ) := by ext i; simp
  rw [he,ncard_coe_finset,Finset.card_range]

theorem pieces_count (n : ℕ) (f : ℕ → V) : (pieces n f).ncard ≤ n :=
  (ncard_image_le (finite_Iio n)).trans_eq (count_Iio n)

variable (p : Plan) (j : ℕ)

/-- Count all branches separately, even on shared parts of the tree. -/
theorem fan_count (x y : V) :
    (fan p j x y).ncard ≤ ((p j).w + 2) * (2 * (p j).n) := by
  have h := count_union (finite_Iic (p j).w)
    (fun i => pieces (2*(p j).n) (branch p j x y i)) (2*(p j).n)
    (fun _ _ => pieces_count _ _)
  have e : Iic (p j).w = Iio ((p j).w+1) := by ext i; simp
  have eq : (Iic (p j).w).ncard = (p j).w + 1 := by rw [e,count_Iio]
  rw [eq] at h
  unfold fan
  refine (ncard_union_le _ _).trans ?_
  have hc := pieces_count (2*(p j).w) (cross p j x y)
  have hl := add_le_add h hc
  refine hl.trans ?_
  nlinarith [(p j).small]

theorem edge_count :
    (edges p (j+1)).ncard ≤ (edges p j).ncard * (((p j).w+2) * (2*(p j).n)) := by
  rw [edges]
  exact count_union (edge_finite p j) (fun e => fan p j e.1 e.2) _ (fun _ _ => fan_count p j _ _)

theorem length_step :
    ((edges p (j+1)).ncard : ℝ) * d p (j+1) ≤
      ((edges p j).ncard : ℝ) * d p j * ((p j).w + (2:ℝ)) := by
  have h : ((edges p (j+1)).ncard : ℝ) ≤
      ((edges p j).ncard : ℝ) * (((p j).w + (2:ℝ)) * (2 * (p j).n)) := by
    exact_mod_cast edge_count p j
  apply (mul_le_mul_of_nonneg_right h (dp p (j+1)).le).trans
  rw [mul_assoc, mul_assoc ((_ : ℝ) + 2), ratio]
  exact le_of_eq (by ring)
end Light.Twin
