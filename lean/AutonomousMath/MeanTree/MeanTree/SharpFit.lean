import MeanTree.SharpCycle

/-! # Exact optimal error on the cycles

The lower bound needs only the four-point condition and symmetry.
The upper bound is attained by an ultrametric with clusters of size two.
-/

namespace MeanTree.Examples

open Finset
open scoped Classical
noncomputable section

variable {m : ℕ} {b : ℝ}

private theorem twin_err (hb : 0 < b) (x y : Cycles m) :
    |cycle b x y - twin b x y| =
      if y = (x.1, !x.2.1, !x.2.2) then b else 0 := by
  rcases x with ⟨i,p,q⟩
  rcases y with ⟨j,r,s⟩
  by_cases h : j = i
  · subst j
    cases p <;> cases q <;> cases r <;> cases s <;>
      simp [cycle, twin, Adj, show b - 2*b = -b by ring, abs_of_pos hb]
  simp [cycle, twin, Adj, h, Ne.symm h]

theorem twin_loss (hm : 0 < m) (hb : 0 < b) :
    loss (uniform (Cycles m)) (cycle b) (twin b) = b/(4*m) := by
  rw [uniform_loss]
  simp only [twin_err hb, sum_ite_eq', mem_univ, ite_true, sum_const, card_univ,
    nsmul_eq_mul, card_cycles, Nat.cast_mul, Nat.cast_ofNat]
  field_simp

private theorem one_cycle {t : Kernel (Cycles m)} (symm : ∀ x y, t x y = t y x)
    (four : FourPoint t) (hb : 0 < b) (i : Fin m) :
    4*b ≤ ∑ u : Bool × Bool, ∑ v : Bool × Bool, |cycle b (i,u) (i,v) - t (i,u) (i,v)| := by
  let e (u v : Bool × Bool) := |cycle b (i,u) (i,v) - t (i,u) (i,v)|
  let x := (true, true)
  let y := (true, false)
  let z := (false, true)
  let r := (false, false)
  have nonneg (u v) : 0 ≤ e u v := abs_nonneg _
  have sym (u v) : e u v = e v u := by
    unfold e
    rw [symm, (cycle_metric hb).symm]
  have low : 2*b ≤ e x y + e z r + e x z + e y r + e x r + e y z := by
    have lower (u v) : cycle b (i,u) (i,v) - t (i,u) (i,v) ≤ e u v := le_abs_self _
    have upper (u v) : -(cycle b (i,u) (i,v) - t (i,u) (i,v)) ≤ e u v := neg_le_abs _
    have one := lower x y
    have two := lower z r
    have three := upper x z
    have four' := upper y r
    have five := upper x r
    have six := upper y z
    simp only [x, y, z, r, cycle, Adj, Prod.mk.injEq, ne_eq, not_true_eq_false,
      not_false_eq_true, and_true, and_false, and_self, Bool.true_eq_false, Bool.false_eq_true,
      ite_false, ite_true] at one two three four' five six
    rcases le_max_iff.mp (four (i,x) (i,y) (i,z) (i,r)) with h|h
    · linarith only [one, two, three, four', h, nonneg x r, nonneg y z]
    linarith only [one, two, five, six, h, nonneg x z, nonneg y r]
  change 4*b ≤ ∑ u, ∑ v, e u v
  simp only [Fintype.sum_prod_type, Fintype.sum_bool]
  linarith only [low, sym x y, sym x z, sym x r, sym y z, sym y r, sym z r,
    nonneg x x, nonneg y y, nonneg z z, nonneg r r]

theorem cycle_lower (hm : 0 < m) (hb : 0 < b)
    {t : Kernel (Cycles m)} (symm : ∀ x y, t x y = t y x) (four : FourPoint t) :
    b/(4*m) ≤ loss (uniform (Cycles m)) (cycle b) t := by
  rw [uniform_loss]
  have h : (∑ _i : Fin m, 4*b) ≤ ∑ x, ∑ y, |cycle b x y - t x y| := by
    rw [Fintype.sum_prod_type]
    refine sum_le_sum fun i _ => (one_cycle symm four hb i).trans (sum_le_sum fun u _ => ?_)
    conv_rhs => rw [Fintype.sum_prod_type]
    exact single_le_sum (f := fun j => ∑ v, |cycle b (i,u) (j,v) - t (i,u) (j,v)|)
      (fun _ _ => sum_nonneg fun _ _ => abs_nonneg _) (mem_univ i)
  apply le_trans _ (div_le_div_of_nonneg_right h (sq_nonneg _))
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, card_cycles, Nat.cast_mul,
    Nat.cast_ofNat]
  exact le_of_eq (by field_simp)

end
end MeanTree.Examples
