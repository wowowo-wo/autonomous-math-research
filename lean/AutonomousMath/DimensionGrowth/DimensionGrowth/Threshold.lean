import DimensionGrowth.Upper
import DimensionGrowth.Balls
import Mathlib.SetTheory.Cardinal.Order
import Mathlib.Data.Fintype.EquivFin

namespace DimensionGrowth

universe u v
variable {X : Type u} [MetricSpace X] {I : Type v}

private theorem list_bound (fallback : I) {N : ℕ} {s : Set I}
    (h : s.Finite ∧ s.ncard ≤ N) :
    ∃ g : Fin N → I, s ⊆ Set.range g := by
  classical
  let : Fintype s := h.1.fintype
  have le : Fintype.card s ≤ N := by
    rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
    exact h.2
  let e := Fintype.equivFin s
  let g : Fin N → I := fun j =>
    if hj : j.val < Fintype.card s then
      (e.symm ⟨j.val,hj⟩).val
    else fallback
  refine ⟨g,?_⟩
  intro a ha
  let x : s := ⟨a,ha⟩
  refine ⟨Fin.castLE le (e x),?_⟩
  change (if hj : (e x).val < Fintype.card s then
      (e.symm ⟨(e x).val,hj⟩).val else fallback) = a
  rw [dite_eq_left (e x).isLt]
  exact congrArg Subtype.val (e.symm_apply_apply x)

/-- The upper implication retains the diameter bound of the original cover. -/
theorem sharp_upper {r D : ℝ} {N : ℕ} {C : I → Set X} (hr : 0 < r)
    (h : BallCover C ((↑((N+1)/2 : ℕ) : ℝ) * r) D N) :
    ∃ c : X → Fin N, BoundedColoring r D c := by
  classical
  let R : ℝ := ↑((N+1)/2 : ℕ) * r
  have hR : 0 ≤ R := mul_nonneg (Nat.cast_nonneg _) hr.le
  obtain ⟨cover,mesh,mult⟩ := h
  choose f sub using cover
  have self (x : X) : x ∈ C (f x) := sub x (Metric.mem_closedBall_self hR)
  let : LinearOrder I := linearOrderOfSTO WellOrderingRel
  apply upper (f := f) hr.le
  · intro a
    obtain ⟨g,hg⟩ := list_bound (f a) (mult a)
    exact ⟨g,fun b hab => hg (sub b (show a ∈ Metric.closedBall b R from hab))⟩
  · intro x y he
    exact mesh (f x) x (self x) y (by rw [he]; exact self y)

end DimensionGrowth
