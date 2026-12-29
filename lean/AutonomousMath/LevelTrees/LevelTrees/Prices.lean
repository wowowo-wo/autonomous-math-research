import LevelTrees.Device
import LevelTrees.ClosureCuts
import LevelTrees.UpperBasic

/-! # From network certificates to the Steiner forest optimum

For the augmented metric we buy the recorded list and the remaining
active edges. For the tree metric each marked cut must be crossed by
a purchase, and one purchase pays for every cut it crosses.
-/

namespace LevelTrees.Net
open Finset
open scoped Classical
noncomputable section
variable {V E : Type} [Fintype E] (N : Net V E)

private theorem cheap_metric_upper : Upper.Metric N.cheap :=
  ⟨N.cheap_nn, N.cheap_symm, N.cheap_diag, fun x y z => N.cheap_tri x z y⟩

private def purchases (s : List (V × V × ℝ)) : Upper.Edges V :=
  (s.map fun p => (p.1, p.2.1)).toFinset

private theorem purchases_le (s : List (V × V × ℝ))
    (valid : ∀ p ∈ s, N.cheap p.1 p.2.1 ≤ p.2.2) :
    Upper.length N.cheap (purchases s) ≤ bill s := by
  induction s with
  | nil => simp [bill, purchases, Upper.length]
  | cons p s ih =>
    have paid := valid p List.mem_cons_self
    have tail := ih (fun u hu => valid u (List.mem_cons_of_mem _ hu))
    rw [show purchases (p :: s) = insert (p.1, p.2.1) (purchases s) from
      List.toFinset_cons]
    refine (Upper.length_insert N.cheap_metric_upper _ _ _).trans ?_
    rw [show bill (p :: s) = p.2.2 + bill s by simp only [bill, List.map_cons, List.sum_cons],
      add_comm p.2.2]
    exact add_le_add tail paid

private theorem active_length (a : Finset E) :
    Upper.length N.cheap (a.image fun e => (N.l e, N.r e)) = ∑ e ∈ a, N.w e := by
  have inj : Function.Injective (fun e => (N.l e, N.r e)) := by
    intro e j hj
    obtain ⟨l, r⟩ := Prod.mk.inj hj
    apply (N.basis e j).mp
    rw [← l, ← r]
    exact N.basis_ne e
  rw [Upper.length, sum_image inj.injOn]
  exact sum_congr rfl fun i _ => N.cheap_edge i

variable [Fintype V] (m : V → V)

/-- A set of active edges and a list that together connect every demand
give an upper bound, even if some purchases are repeated. -/
theorem price_upper (a : Finset E) (s : List (V × V × ℝ))
    (valid : ∀ p ∈ s, N.cheap p.1 p.2.1 ≤ p.2.2)
    (covers : ∀ g, Flat N a s g → ∀ x, g x = g (m x)) :
    Upper.opt N.cheap (univ.image fun x => (x, m x)) ≤ bill s + ∑ e ∈ a, N.w e := by
  let A := a.image fun e => (N.l e, N.r e)
  have serves : Upper.Serves (purchases s ∪ A) (univ.image fun x => (x, m x)) := by
    intro p hp
    obtain ⟨x, _, rfl⟩ := mem_image.mp hp
    intro P stable
    have h : Flat N a s (fun z => decide (P z)) := by
      constructor
      · intro e he
        exact decide_eq_decide.mpr (stable (N.l e, N.r e)
          (mem_union_right _ (mem_image_of_mem _ he)))
      · intro u hu
        exact decide_eq_decide.mpr (stable (u.1, u.2.1)
          (mem_union_left _ (List.mem_toFinset.mpr (List.mem_map_of_mem hu))))
    exact decide_eq_decide.mp (covers _ h x)
  refine ((Upper.opt_best _ _).2 _ serves).trans ?_
  exact (Upper.length_union N.cheap_metric_upper _ _).trans
    (add_le_add (N.purchases_le s valid) (N.active_length a).le)

/-- Distinct marked tree cuts can all charge the same purchase because
the full distance is the sum of the costs of the separating cuts. -/
theorem price_lower (S : Finset E)
    (mark : ∀ e ∈ S, ∃ x, N.c e x ≠ N.c e (m x)) :
    ∑ e ∈ S, N.w e ≤ Upper.opt N.full (univ.image fun x => (x, m x)) := by
  obtain ⟨F, serves, best⟩ := (Upper.opt_best N.full
    (univ.image fun x => (x, m x))).1
  let cost := fun (e : E) (p : V × V) => if N.c e p.1 = N.c e p.2 then 0 else N.w e
  have nn (e : E) (p : V × V) : 0 ≤ cost e p := by
    unfold cost
    split <;> first | exact le_rfl | exact (N.pos e).le
  have paid (e : E) (he : e ∈ S) : N.w e ≤ ∑ p ∈ F, cost e p := by
    obtain ⟨x, hx⟩ := mark _ he
    have h : Upper.Joined F x (m x) :=
      serves (x, m x) (mem_image_of_mem _ (mem_univ x))
    have cross : ∃ p ∈ F, N.c e p.1 ≠ N.c e p.2 := by
      by_contra! stable
      exact hx (h.agree stable)
    obtain ⟨p, hp, sep⟩ := cross
    exact (show N.w e = cost e p from (ite_eq_right sep).symm).trans_le
      (single_le_sum (fun y _ => nn e y) hp)
  rw [← best, Upper.length]
  refine (sum_le_sum paid).trans ?_
  rw [sum_comm]
  exact sum_le_sum fun p _ => sum_le_sum_of_subset_of_nonneg (subset_univ S)
    (fun e _ _ => nn e p)

end
end LevelTrees.Net
