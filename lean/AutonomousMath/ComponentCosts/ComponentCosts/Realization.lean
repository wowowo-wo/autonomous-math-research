import ComponentCosts.Input
import ComponentCosts.StarMetric
import ComponentCosts.Reindex
import ComponentCosts.Upper
import ComponentCosts.Lower

/-! Every directed instance is a metric component problem. -/
namespace ComponentCosts.Gadget

open Observations Vertex
open scoped Classical

variable {ι : Type} [Fintype ι] [DecidableEq ι] (U : ι → Set ι)
  {c : ℝ}

omit [Fintype ι] [DecidableEq ι] in
theorem ranges_nonempty (i : Query ι) : (obs U i).Nonempty := by
  cases i with
  | single x => exact ⟨x,rfl⟩
  | paid p => exact ⟨fst p,Or.inl rfl⟩
  | base => exact ⟨hub,Or.inl rfl⟩
  | ask _ => exact ⟨hub,Or.inl (Or.inl rfl)⟩
  | sides _ => exact ⟨hub,Or.inl (Or.inl rfl)⟩
  | full => exact ⟨hub,Set.mem_univ _⟩

omit [Fintype ι] [DecidableEq ι] in
theorem squared (hc : 1 < c) : 1 < c*c :=
  hc.trans_le (le_mul_of_one_le_right (zero_le_one.trans hc.le) hc.le)

noncomputable def model (hc : 1 < c) : Input 1 where
  X := Vertex ι
  metric := starMetric (squared hc)
  I := Query ι
  fin := inferInstance
  R := obs U
  nonempty := ranges_nonempty U
  point := .single
  singleton := fun _ => rfl
  m := Fintype.card (Vertex ι)
  loc := (Fintype.equivFin (Vertex ι)).symm.trans (Equiv.prodUnique (Vertex ι) (Fin 1)).symm

omit [DecidableEq ι] in
theorem three (hc : 1 < c) : (model U hc).ThreeDistances :=
  ⟨1,min (c*c) 2,c*c*min (c*c) 2,fun _ _ ne => spectrum_three _ _ ne⟩

/-- Three positive distance values suffice, independently of the number
of messages. The offset is the same over all fields. -/
theorem exact_cost (hc : 1 < c) (hu : ∀ i, i ∉ U i)
    (K : Type) [Field K] (d r : ℕ) :
    (model U hc).Budget hc.le K d r ↔
    ∃ s, (6 * Fintype.card ι + 1)*d + s ≤ r ∧ LinearBroadcast K U d s := by
  let : MetricSpace (Vertex ι) := starMetric (squared hc)
  let loc := (Fintype.equivFin (Vertex ι)).symm.trans
    (Equiv.prodUnique (Vertex ι) (Fin 1)).symm
  change QuotientBudget (obs U) (components (obs U) loc K d) hc.le r ↔ _
  rw [component_budget (obs U) loc K d Query.single (fun _ => rfl) hc.le r,
    ← test_iff_timed (obs U) loc K d r (squared hc).le, ← (gadget_sizes ι).2]
  simp only [broadcast_iff hu]
  exact ⟨lower U hu (squared hc) K d r,upper U hu (squared hc) K d r⟩

/-- One metric per alphabet size and distortion. Only the ranges change
with side information. -/
theorem from_code (hc : 1 < c) (hu : ∀ i, i ∉ U i) :
    ∃ P : Input 1, P.ThreeDistances ∧ P.m = 3 * Fintype.card ι + 2 ∧
      (∃ i, P.R i = Set.univ) ∧
      ∀ (K : Type) [Field K] (d r : ℕ), P.Budget hc.le K d r ↔
        ∃ s, (6 * Fintype.card ι + 1)*d+s ≤ r ∧ LinearBroadcast K U d s :=
  ⟨model U hc,three U hc,(gadget_sizes ι).1,⟨Query.full,rfl⟩,exact_cost U hc hu⟩

end ComponentCosts.Gadget
