import ComponentCosts.Circuit
import ComponentCosts.Shift
import ComponentCosts.Exact
import Mathlib.Tactic.FinCases

namespace ComponentCosts

variable {α β K E : Type} [Field K] [AddCommGroup E] [Module K E]

private def liftTerm : Term α → Term (α ⊕ Fin 6)
  | .var i => .var (.inl i)
  | .one => .one
  | .add l r => .add (liftTerm l) (liftTerm r)
  | .mul l r => .mul (liftTerm l) (liftTerm r)

private theorem eval_liftTerm (t : Term α) (v : α ⊕ Fin 6 → Module.End K E) :
    (liftTerm t).eval v = t.eval (fun i => v (.inl i)) := by
  induction t <;> simp_all [liftTerm, Term.eval]

private theorem exact_iff_eval [FiniteDimensional K E] (L R : β → Term α)
    (v : α → Module.End K E) :
    Realizes L R 0 v ↔ ∀ i, (L i).eval v = (R i).eval v := by
  simp only [Realizes, Nat.le_zero, Submodule.finrank_eq_zero, LinearMap.range_eq_bot,
    sub_eq_zero]

/-- Six extra variables and four extra equations guarantee defect at most one
in every positive dimension while preserving exact solvability at each size. -/
theorem amplify {α β : Type} [Finite α] [Finite β] (L R : β → Term α) :
    ∃ (α' β' : Type) (_ : Finite α') (_ : Finite β') (L' R' : β' → Term α'),
      ∀ (K : Type) [Field K] (d : ℕ) [NeZero d],
      (∃ v : α' → Module.End K (Fin d → K), Realizes L' R' 1 v) ∧
      ((∃ v : α' → Module.End K (Fin d → K), Realizes L' R' 0 v) ↔
       ∃ v : α → Module.End K (Fin d → K), Realizes L R 0 v) := by
  let x (i : Fin 6) : Term (α ⊕ Fin 6) := .var (.inr i)
  -- The variables in order are A, A', B, C, D and q.
  let sq := (x 2).mul (x 2)
  let L' : β ⊕ Fin 4 → Term (α ⊕ Fin 6) := Sum.elim
    (fun i => .add (liftTerm (L i)) (.mul (liftTerm (R i)) (x 5)))
    ![.mul (x 1) (x 0), .mul (x 0) sq, .mul (x 3) sq, .mul (x 4) (.mul (x 3) (x 2))]
  let R' : β ⊕ Fin 4 → Term (α ⊕ Fin 6) := Sum.elim
    (fun i => .add (liftTerm (R i)) (.mul (liftTerm (L i)) (x 5)))
    ![.one, .mul (x 2) (x 0), .mul sq (x 3), .add (x 5) (.mul (x 4) (.mul (x 2) (x 3)))]
  refine ⟨α ⊕ Fin 6, β ⊕ Fin 4, inferInstance, inferInstance, L', R', ?_⟩
  intro K _ d _
  constructor
  · obtain ⟨A, A', B, C, D, ha, hb, hc, hd⟩ := shiftWitness K d
    have ok {X Y : Module.End K (Fin d → K)} (h : X = Y) :
        Module.finrank K (LinearMap.range (X - Y)) ≤ 1 := by
      rw [h, sub_self, LinearMap.range_zero, Submodule.finrank_eq_zero.mpr rfl]
      exact Nat.zero_le _
    refine ⟨Sum.elim (fun _ => 0) ![A, A', B, C, D, 1], ?_⟩
    rintro (i | j)
    · apply ok
      simp [L', R', Term.eval, x, eval_liftTerm, add_comm]
    · fin_cases j
      · exact ok ha
      · exact hb
      · exact ok hc
      · exact hd
  constructor
  · rintro ⟨v, hv⟩
    have h := (exact_iff_eval L' R' v).mp hv
    let w (i : Fin 6) := v (.inr i)
    have hc : w 3 * w 2 = w 2 * w 3 :=
      commuteOfSquareConjugate (w 0) (w 1) (w 2) (w 3)
        (h (.inr 0)) (h (.inr 1)) (h (.inr 2))
    have hd : w 4 * (w 3 * w 2) = w 5 + w 4 * (w 2 * w 3) := h (.inr 3)
    rw [hc] at hd
    have hq : v (.inr 5) = 0 := add_right_cancel (hd.symm.trans (zero_add _).symm)
    refine ⟨fun i => v (.inl i), (exact_iff_eval _ _ _).mpr fun i => ?_⟩
    simpa [L', R', x, Term.eval, eval_liftTerm, hq] using h (.inl i)
  · rintro ⟨v, hv⟩
    have h := (exact_iff_eval L R v).mp hv
    refine ⟨Sum.elim v ![1, 1, 0, 0, 0, 0], (exact_iff_eval _ _ _).mpr ?_⟩
    rintro (i | j)
    · simpa [L', R', x, Term.eval, eval_liftTerm] using h i
    · fin_cases j <;> simp [L', R', x, sq, Term.eval]

end ComponentCosts
