import PlaneFit.Trail

/-! Difference constraints on the complete directed graph, with arbitrary real edge costs. -/

namespace PlaneFit

/-- Nonnegative cost on every closed walk gives a feasible potential, even
on an infinite vertex set. The direct return edge bounds the costs below.
Taking an infimum avoids any assumption that shortest walks exist. -/
theorem potentials {V : Type*} (f : V → V → ℝ)
    (hclosed : ∀ (x : V) (l : Edges V), Goes x x l → 0 ≤ total f l) :
    ∃ Y : V → ℝ, ∀ i j, Y j - Y i ≤ f i j := by
  rcases isEmpty_or_nonempty V with h | h
  · exact ⟨fun _ => 0, fun i => isEmptyElim i⟩
  obtain ⟨o⟩ := h
  let costs (i : V) := {a : ℝ | ∃ l : Edges V, Goes o i l ∧ total f l = a}
  have edge (i j : V) : Goes i j [(i, j)] := .next (.stop j)
  have ne (i : V) : (costs i).Nonempty := ⟨_, _, edge o i, rfl⟩
  have lb (i : V) : BddBelow (costs i) := by
    refine ⟨-f i o, ?_⟩
    rintro _ ⟨l, hl, rfl⟩
    have h := hclosed o _ (hl.append (edge i o))
    rw [total_append, total_cons, total_nil, add_zero] at h
    linarith only [h]
  refine ⟨fun i => sInf (costs i), fun i j => sub_le_comm.mpr (le_csInf (ne i) ?_)⟩
  rintro _ ⟨l, hl, rfl⟩
  apply sub_le_iff_le_add.mpr
  apply csInf_le (lb j)
  exact ⟨_, hl.append (edge i j), by simp⟩

end PlaneFit
