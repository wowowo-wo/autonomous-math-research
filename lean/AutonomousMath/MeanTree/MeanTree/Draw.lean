import MeanTree.Basic

/-! # Independent finite draws and their marginals -/

namespace MeanTree
open Finset
open scoped Classical
noncomputable section

variable {I X : Type} [Fintype I]

def law (q : I → X → ℝ) (a : I → X) : ℝ := ∏ i, q i (a i)

variable [DecidableEq I] [Fintype X] {q : I → X → ℝ}

theorem law_prob (hq : ∀ i, Prob (q i)) : Prob (law q) where
  nn _ := prod_nonneg fun i _ => (hq i).nn _
  total := by
    unfold law
    rw [← Fintype.prod_sum q]
    simp [fun i => (hq i).total]

/-- Exchange the draw at i with an independent draw from the same law. -/
private theorem redraw (hq : ∀ i, Prob (q i)) (i : I) (g : (I → X) → ℝ) :
    (∑ a, law q a * g a) =
      ∑ x, q i x * ∑ a, law q a * g (Function.update a i x) := by
  let swap (p : X × (I → X)) := (p.2 i, Function.update p.2 i p.1)
  have invol : Function.Involutive swap := by
    rintro ⟨x,a⟩
    simp [swap]
  have exchange (x : X) (a : I → X) :
      q i (a i) * law q (Function.update a i x) = q i x * law q a := by
    have other :
        (∏ j ∈ univ.erase i, q j (Function.update a i x j)) =
          ∏ j ∈ univ.erase i, q j (a j) := by
      refine prod_congr rfl fun j hj => ?_
      rw [Function.update_of_ne (mem_erase.mp hj).1]
    unfold law
    rw [← mul_prod_erase _ _ (mem_univ i), ← mul_prod_erase _ (fun j => q j (a j))
      (mem_univ i), Function.update_self, other, mul_left_comm]
  let W (p : X × (I → X)) := q i p.1 * law q p.2 * g p.2
  calc
    _ = ∑ p, W p := by
      rw [Fintype.sum_prod_type]
      simp only [W, mul_assoc, ← mul_sum, ← sum_mul, (hq i).total, one_mul]
    _ = ∑ p, W (swap p) := (Equiv.sum_comp (invol.toPerm swap) W).symm
    _ = _ := by
      rw [Fintype.sum_prod_type]
      simp only [W, swap, exchange, ← mul_assoc, mul_sum]

theorem marginal_one (hq : ∀ i, Prob (q i)) (i : I) (g : X → ℝ) :
    (∑ a, law q a * g (a i)) = ∑ x, q i x * g x := by
  rw [redraw hq i (fun a => g (a i))]
  simp only [Function.update_self, ← sum_mul, (law_prob hq).total, one_mul]

theorem marginal_two (hq : ∀ i, Prob (q i)) {i j : I} (hij : i ≠ j)
    (g : X → X → ℝ) :
    (∑ a, law q a * g (a i) (a j)) = ∑ x, q i x * ∑ y, q j y * g x y := by
  rw [redraw hq i (fun a => g (a i) (a j))]
  simp only [Function.update_self, Function.update_of_ne hij.symm]
  exact sum_congr rfl fun x _ => congrArg (q i x * ·) (marginal_one hq j (g x))

theorem marginal_three (hq : ∀ i, Prob (q i)) {i j k : I}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (g : X → X → X → ℝ) :
    (∑ a, law q a * g (a i) (a j) (a k)) =
      ∑ x, q i x * ∑ y, q j y * ∑ z, q k z * g x y z := by
  rw [redraw hq i (fun a => g (a i) (a j) (a k))]
  simp only [Function.update_self, Function.update_of_ne hij.symm, Function.update_of_ne hik.symm]
  exact sum_congr rfl fun x _ => congrArg (q i x * ·) (marginal_two hq hjk (g x))

end
end MeanTree
