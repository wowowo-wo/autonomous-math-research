import RankFour.SimultaneousRank

/-! Block sums of signed representations, including the unitary case. -/

namespace RankFour.Signed

open Module
noncomputable section

variable {α β : Type} {W : β → FreeGroup α} {neg : β → Bool} {m n : ℕ}

section Field
variable {K : Type} [Field K]

private def splitCoords (K : Type) [Field K] (m n : ℕ) :
    (Fin (m+n) → K) ≃ₗ[K] (Fin m → K) × (Fin n → K) where
  toFun x := (x ∘ Fin.castAdd n, x ∘ Fin.natAdd m)
  invFun x := Fin.append x.1 x.2
  left_inv x := by
    funext i
    refine Fin.addCases ?_ ?_ i <;> intro j <;> simp
  right_inv x := by ext <;> simp
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def blockEnd (K : Type) [Field K] (m n : ℕ) :
    End K (Fin m → K) × End K (Fin n → K) →* End K (Fin (m+n) → K) where
  toFun A := (splitCoords K m n).symm.conj (A.1.prodMap A.2)
  map_one' := by
    apply LinearMap.ext
    intro x
    rw [LinearEquiv.conj_apply_apply]
    exact (splitCoords K m n).symm_apply_apply x
  map_mul' A B := by
    apply LinearMap.ext
    intro x
    simp only [mul_apply_eq_comp, LinearEquiv.conj_apply_apply, LinearEquiv.symm_symm,
      LinearEquiv.apply_symm_apply]
    rfl

private def blockUnits (K : Type) [Field K] (m n : ℕ) :
    (End K (Fin m → K))ˣ × (End K (Fin n → K))ˣ →* (End K (Fin (m+n) → K))ˣ :=
  (Units.map (blockEnd K m n)).comp MulEquiv.prodUnits.symm.toMonoidHom

private theorem block_eq {v : α → (End K (Fin m → K))ˣ}
    {w : α → (End K (Fin n → K))ˣ}
    (hv : ∀ b, (FreeGroup.lift v (W b)).val = if neg b then -1 else 1)
    (hw : ∀ b, (FreeGroup.lift w (W b)).val = if neg b then -1 else 1) (b : β) :
    (FreeGroup.lift (fun a => blockUnits K m n (v a, w a)) (W b)).val =
      if neg b then -1 else 1 := by
  rw [← FreeGroup.lift_unique ((blockUnits K m n).comp
    ((FreeGroup.lift v).prod (FreeGroup.lift w))) (by intro a; simp)]
  change blockEnd K m n ((FreeGroup.lift v (W b)).val, (FreeGroup.lift w (W b)).val) = _
  rw [hv, hw]
  split
  · apply LinearMap.ext
    intro x
    change (splitCoords K m n).symm (-((splitCoords K m n) x)) = -x
    rw [map_neg, LinearEquiv.symm_apply_apply]
  · exact map_one _

theorem Solvable.zero : Solvable W neg K 0 :=
  ⟨fun _ => 1, fun _ => Subsingleton.elim _ _⟩

theorem Solvable.add (h : Solvable W neg K m) (g : Solvable W neg K n) :
    Solvable W neg K (m+n) := by
  obtain ⟨v, hv⟩ := h
  obtain ⟨w, hw⟩ := g
  exact ⟨_, block_eq hv hw⟩

end Field

variable {K : Type} [RCLike K]

theorem UnitarySolvable.zero : UnitarySolvable W neg K 0 :=
  ⟨fun _ => 1, fun _ => Subgroup.one_mem _, fun _ => Subsingleton.elim _ _⟩

theorem UnitarySolvable.add (h : UnitarySolvable W neg K m)
    (g : UnitarySolvable W neg K n) : UnitarySolvable W neg K (m+n) := by
  obtain ⟨v, hvm, hv⟩ := h
  obtain ⟨w, hwm, hw⟩ := g
  refine ⟨_, ?_, block_eq hv hw⟩
  intro a
  rw [unitary_iff]
  intro x y
  rw [Fin.sum_univ_add, Fin.sum_univ_add (fun i => inner K (x i) (y i))]
  have act (z : Fin (m+n) → K) :
      (blockUnits K m n (v a, w a)).val z =
        Fin.append ((v a).val (z ∘ Fin.castAdd n)) ((w a).val (z ∘ Fin.natAdd m)) := rfl
  simp only [act, Fin.append_left, Fin.append_right]
  exact congrArg₂ (· + ·)
    ((unitary_iff K _).mp (hvm a) (x ∘ Fin.castAdd n) (y ∘ Fin.castAdd n))
    ((unitary_iff K _).mp (hwm a) (x ∘ Fin.natAdd m) (y ∘ Fin.natAdd m))

end
end RankFour.Signed
