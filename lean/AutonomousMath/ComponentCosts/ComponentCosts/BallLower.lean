import ComponentCosts.Costs
import ComponentCosts.EdgeRank

namespace ComponentCosts.Observations

open Gadget ExactCost
open scoped Classical

private theorem full_rank (X : Type) [Fintype X] :
    Fintype.card X - 1 ≤ edgeRank (Set.univ : Set (X × X)) := by
  let Q := Quotient (Relation.EqvGen.setoid (fun x y : X => (x,y) ∈ (Set.univ : Set (X × X))))
  have h : Subsingleton Q := by
    constructor
    intro u v
    induction u using Quotient.inductionOn with
    | _ x =>
      induction v using Quotient.inductionOn with
      | _ y => exact Quotient.sound (Relation.EqvGen.rel x y trivial)
  have hq : Nat.card Q ≤ 1 := by
    let := Fintype.ofFinite Q
    rw [Nat.card_eq_fintype_card]
    exact Fintype.card_le_one_iff_subsingleton.mpr h
  exact Nat.sub_le_sub_left hq _

theorem full_lower {μ : ℝ} (P : Input 1) (hμ : 1 ≤ μ) (K : Type) [Field K] (d : ℕ)
    (full : ∃ i, P.R i = Set.univ) : (P.m - 1) * d ≤ P.cost hμ K d := by
  let := P.metric
  let e := P.loc.trans (Equiv.prodUnique P.X (Fin 1))
  let := Fintype.ofEquiv (Fin P.m) e
  have card : Fintype.card P.X = P.m := by
    rw [← Fintype.card_congr e, Fintype.card_fin]
  obtain ⟨i, hi⟩ := full
  obtain ⟨L, fin, j, s, v, cost, _, _, cover⟩ :=
    (P.budget_iff_test hμ K d _).mp ((P.cost_le hμ K d _).mp le_rfl)
  have le : space K d (Set.univ : Set (P.X × P.X)) ≤ Submodule.span K (Set.range v) := by
    apply (space_le_iff _ _ _ _).mpr
    rintro ⟨x,y⟩ _ w
    apply cover i x (by rw [hi]; trivial) y (by rw [hi]; trivial) w
    exact fun l _ _ => Submodule.subset_span ⟨l,rfl⟩
  have bound := (Submodule.finrank_mono le).trans ((finrank_range_le_card (R := K) v).trans cost)
  rw [space_rank] at bound
  have h := full_rank P.X
  rw [card] at h
  exact (Nat.mul_le_mul_right d h).trans bound

end ComponentCosts.Observations
