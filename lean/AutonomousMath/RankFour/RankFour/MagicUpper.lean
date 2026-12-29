import RankFour.MagicBasis

namespace RankFour.Magic

variable {K E V : Type} [Field K] [AddCommGroup E] [Module K E]
  [AddCommGroup V] [Module K V]

private theorem cancel (T : (Module.End K E)ˣ) :
    T.val.comp T⁻¹.val = LinearMap.id := T.val_inv

private theorem cancel' (T : (Module.End K E)ˣ) :
    T⁻¹.val.comp T.val = LinearMap.id := T.inv_val

/-- Realize any invertible slope, retaining all four supplied pairs of
axis maps. No assumption that the axes exhaust V is needed. -/
theorem upper (two : (2 : K) ≠ 0)
    (X : Outcome → E →ₗ[K] V) (Y : Outcome → V →ₗ[K] E)
    (axis : ∀ i j, (Y i).comp (X j) = if i = j then LinearMap.id else 0)
    (T : (Module.End K E)ˣ) :
    ∃ (P : Vertex → E →ₗ[K] V) (Q : Vertex → V →ₗ[K] E),
      (∀ i, (Q i).comp (P i) = LinearMap.id) ∧
      (∀ i j, j ∈ neighbors i → (Q i).comp (P j) = 0) ∧
      (∀ i, P ((false,0),i) = X i) ∧
      (∀ i, Q ((false,0),i) = Y i) ∧
      (∀ x, P (output false) x = X (false,false) x - X (true,false) (T.val x)) ∧
      (∀ y, Q (output false) y = (2:K)⁻¹ • (Y (false,false) y - T⁻¹.val (Y (true,false) y))) ∧
      (∀ x, P (output true) x = X (false,false) x + X (true,false) (T.val x)) ∧
      (∀ y, Q (output true) y = (2:K)⁻¹ • (Y (false,false) y + T⁻¹.val (Y (true,false) y))) := by
  let R (i : Outcome) : (Module.End K E)ˣ := if i = (true,false) then -T else 1
  let A (i : Outcome) := (X i).comp (R i).val
  let B (i : Outcome) := (R i)⁻¹.val.comp (Y i)
  have bi (i j : Outcome) : (B i).comp (A j) = if i = j then LinearMap.id else 0 := by
    unfold A B
    rw [LinearMap.comp_assoc, ← LinearMap.comp_assoc _ _ (Y i), axis]
    split
    · next h => subst j; rw [LinearMap.id_comp, cancel']
    · rw [LinearMap.zero_comp, LinearMap.comp_zero]
  let U (a : Vertex) : (Module.End K E)ˣ := if a.1 = (false,0) then R a.2 else 1
  let P (a : Vertex) := (combine A a).comp (U a)⁻¹.val
  let Q (a : Vertex) := (norm a : K)⁻¹ • (U a).val.comp (combine B a)
  refine ⟨P,Q,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro i
    unfold P Q
    rw [LinearMap.smul_comp, LinearMap.comp_assoc, ← LinearMap.comp_assoc _ _ (combine B i),
      combine_comp A B bi, norm_dot, LinearMap.smul_comp, LinearMap.id_comp,
      LinearMap.comp_smul, cancel, inv_smul_smul₀ (norm_ne two i)]
  · intro i j adj
    unfold P Q
    rw [LinearMap.smul_comp, LinearMap.comp_assoc, ← LinearMap.comp_assoc _ _ (combine B i),
      combine_comp A B bi, zero_dot i j adj, Int.cast_zero, zero_smul,
      LinearMap.zero_comp, LinearMap.comp_zero, smul_zero]
  · intro i
    unfold P
    rw [combine_eq]
    change ((X i).comp (R i).val).comp (R i)⁻¹.val = _
    rw [LinearMap.comp_assoc, cancel, LinearMap.comp_id]
  · intro i
    unfold Q
    rw [combine_eq]
    change ((1 : ℤ) : K)⁻¹ • (R i).val.comp ((R i)⁻¹.val.comp (Y i)) = _
    rw [Int.cast_one, inv_one, one_smul, ← LinearMap.comp_assoc, cancel, LinearMap.id_comp]
  · intro x
    unfold P
    rw [(combine_output A).1]
    simp [A, U, R, output, sub_eq_add_neg]
  · intro y
    unfold Q
    rw [(combine_output B).1]
    simp [B, U, R, output, norm, sub_eq_add_neg]
  · intro x
    unfold P
    rw [(combine_output A).2]
    simp [A, U, R, output]
  · intro y
    unfold Q
    rw [(combine_output B).2]
    simp [B, U, R, output, norm]

end RankFour.Magic
