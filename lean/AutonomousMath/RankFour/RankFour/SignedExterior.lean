import RankFour.SimultaneousRank
import Mathlib.LinearAlgebra.ExteriorPower.Basis

/-! Odd exterior powers preserve signed relations. The coordinates are minors,
so the construction also preserves the unitary subgroup over either scalar field. -/

namespace RankFour.Signed

open Module exteriorPower Set
noncomputable section

private def subsets (d k : ℕ) : powersetCard (Fin d) k ≃ Fin (d.choose k) :=
  Fintype.equivFinOfCardEq (by
    rw [← Nat.card_eq_fintype_card, powersetCard.card, Nat.card_fin])

variable {d k : ℕ}

section Field
variable {K : Type} [Field K]

private def wedgeBasis (K : Type) [Field K] (d k : ℕ) :=
  ((Pi.basisFun K (Fin d)).exteriorPower k).reindex (subsets d k)

private def wedgeEnd (K : Type) [Field K] (d k : ℕ) :
    End K (Fin d → K) →* End K (Fin (d.choose k) → K) where
  toFun T := (wedgeBasis K d k).equivFun.conj (exteriorPower.map k T)
  map_one' := by
    change (wedgeBasis K d k).equivFun.conj (exteriorPower.map k LinearMap.id) = _
    rw [exteriorPower.map_id]
    ext x i
    simp
  map_mul' T S := by
    change (wedgeBasis K d k).equivFun.conj (exteriorPower.map k (T.comp S)) = _
    rw [exteriorPower.map_comp]
    ext x i
    simp [LinearEquiv.conj_apply_apply]

private theorem wedge_neg (hk : Odd k) :
    wedgeEnd K d k (-1) = -1 := by
  have h : exteriorPower.map k (-1 : End K (Fin d → K)) = -LinearMap.id := by
    apply exteriorPower.linearMap_ext
    apply AlternatingMap.ext
    intro m
    change exteriorPower.map k _ (ιMulti K k m) = -ιMulti K k m
    rw [map_apply_ιMulti]
    simpa [Function.comp_def, hk.neg_one_pow] using
      (ιMulti K k).map_smul_univ (fun _ => (-1 : K)) m
  change (wedgeBasis K d k).equivFun.conj (exteriorPower.map k (-1)) = _
  rw [h]
  apply LinearMap.ext
  intro x
  rw [LinearEquiv.conj_apply_apply]
  simp only [LinearMap.neg_apply, LinearMap.id_apply, map_neg,
    LinearEquiv.apply_symm_apply, one_apply_eq_self]

variable {α β : Type} {W : β → FreeGroup α} {neg : β → Bool}

private theorem wedge_relations (hk : Odd k) {v : α → (End K (Fin d → K))ˣ}
    (hv : ∀ b, (FreeGroup.lift v (W b)).val = if neg b then -1 else 1) (b : β) :
    (FreeGroup.lift (Units.map (wedgeEnd K d k) ∘ v) (W b)).val =
      if neg b then -1 else 1 := by
  rw [← FreeGroup.lift_unique ((Units.map (wedgeEnd K d k)).comp (FreeGroup.lift v))
    (fun a => by simp)]
  change wedgeEnd K d k (FreeGroup.lift v (W b)).val = _
  rw [hv]
  split
  · exact wedge_neg hk
  · exact map_one _

theorem Solvable.choose (h : Solvable W neg K d) (hk : Odd k) :
    Solvable W neg K (d.choose k) := by
  obtain ⟨v,hv⟩ := h
  exact ⟨_, wedge_relations hk hv⟩

end Field

section Unitary
variable {K : Type} [RCLike K]

private theorem unitary_entries (T : (End K (Fin d → K))ˣ) :
    T ∈ unitary K d ↔ ∀ i j,
      T⁻¹.val (Pi.single i 1) j = star (T.val (Pi.single j 1) i) := by
  rw [unitary_iff]
  constructor
  · intro h i j
    have e := h (Pi.single j 1) (T⁻¹.val (Pi.single i 1))
    rw [← mul_apply_eq_comp, Units.mul_inv, one_apply_eq_self] at e
    simpa [RCLike.inner_apply, Pi.single_apply] using e.symm
  · intro h x y
    have expand (S : End K (Fin d → K)) (z : Fin d → K) (i : Fin d) :
        S z i = ∑ j, z j * S (Pi.single j 1) i := by
      conv_lhs => rw [← (Pi.basisFun K (Fin d)).sum_repr z]
      simp [map_sum]
    have adj (z : Fin d → K) :
        ∑ i, inner K (T.val x i) (z i) = ∑ j, inner K (x j) (T⁻¹.val z j) := by
      simp only [RCLike.inner_apply, expand T.val x, expand T⁻¹.val z, h,
        map_sum, map_mul, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by
        simp only [starRingEnd_apply]
        ring
    rw [adj, ← mul_apply_eq_comp, Units.inv_mul, one_apply_eq_self]

private def indices (d k : ℕ) (i : Fin (d.choose k)) :=
  powersetCard.ofFinEmbEquiv.symm ((subsets d k).symm i)

private theorem wedge_entry (T : End K (Fin d → K)) (i j : Fin (d.choose k)) :
    wedgeEnd K d k T (Pi.single i 1) j =
      (Matrix.of fun a b => T (Pi.single (indices d k i a) 1) (indices d k j b)).det := by
  change (wedgeBasis K d k).equivFun.conj (exteriorPower.map k T) _ _ = _
  rw [LinearEquiv.conj_apply_apply, Basis.equivFun_symm_single, Basis.equivFun_apply]
  unfold wedgeBasis
  rw [Basis.reindex_apply, Basis.repr_reindex_apply, basis_repr_apply, basis_apply,
    map_apply_ιMulti_family, ιMulti_family, ιMultiDual_apply_ιMulti]
  simp [indices]

private theorem wedge_unitary (T : (End K (Fin d → K))ˣ) (h : T ∈ unitary K d) :
    Units.map (wedgeEnd K d k) T ∈ unitary K (d.choose k) := by
  rw [unitary_entries] at h ⊢
  intro i j
  change wedgeEnd K d k T⁻¹.val _ _ = star (wedgeEnd K d k T.val _ _)
  rw [wedge_entry, wedge_entry, ← Matrix.det_conjTranspose]
  congr 1
  ext a b
  exact h _ _

theorem UnitarySolvable.choose {α β : Type} {W : β → FreeGroup α} {neg : β → Bool}
    (h : UnitarySolvable W neg K d) (hk : Odd k) :
    UnitarySolvable W neg K (d.choose k) := by
  obtain ⟨v,hu,hv⟩ := h
  exact ⟨_, fun a => wedge_unitary _ (hu a), wedge_relations hk hv⟩

end Unitary
end
end RankFour.Signed
