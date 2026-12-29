import ComponentCosts.Exact

namespace ComponentCosts.Observations

/-- The trace obstruction is sufficient as well as necessary. Use the
derivative and multiplication by the variable on truncated polynomials. -/
theorem commutator_iff (K : Type) [Field K] (d : ℕ) :
    (∃ A B : Module.End K (Fin d → K), A * B = B * A + 1) ↔ (d : K) = 0 := by
  constructor
  · rintro ⟨A, B, eq⟩
    rw [add_comm] at eq
    simpa using traceObstruction A B eq
  · intro hd
    cases d with
    | zero => exact ⟨0, 0, Subsingleton.elim _ _⟩
    | succ n =>
      let b := Pi.basisFun K (Fin (n + 1))
      let A : Module.End K (Fin (n+1) → K) :=
        b.constr K fun i => (i.val : K) • b (i - 1)
      let B : Module.End K (Fin (n+1) → K) :=
        b.constr K fun i => if i = Fin.last n then 0 else b (i + 1)
      refine ⟨A, B, ?_⟩
      apply b.ext
      intro i
      have back : B (A (b i)) = (i.val : K) • b i := by
        simp only [A, B, Module.Basis.constr_basis, map_smul]
        split
        · rename_i h
          have z : i = 0 := by
            rw [← sub_add_cancel i 1, h]
            simp
          simp [z]
        · rw [sub_add_cancel]
      change A (B (b i)) = B (A (b i)) + b i
      rw [back]
      simp only [B, Module.Basis.constr_basis]
      split
      · rename_i h
        subst i
        rw [map_zero, Fin.val_last]
        simpa only [Nat.cast_succ, add_smul, one_smul, zero_smul] using
          (congrArg (fun t : K => t • b (Fin.last n)) hd).symm
      · rename_i h
        simp [A, Fin.val_add_one, h, add_smul]

end ComponentCosts.Observations
